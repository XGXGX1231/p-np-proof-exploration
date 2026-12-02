"""One-sided weighted detection on a Rado core, with verified SAT witnesses.

This is NOT a general polynomial SAT algorithm. Numerical evaluation costs
2**k times a polynomial, where k is the maximum rank deficiency. An all-zero
random experiment reports UNKNOWN, never UNSAT. A separately named exact
wrapper can use the earlier exponential solver when detection is inconclusive.

The algebraic route is audited against the November 23, 2026 preprint
'Solving affine-clause satisfiability by maximum rank deficiency'. This code
is an independent implementation; no claim about that paper's Lean artifacts
or priority follows from the finite tests here.
"""

from random import Random, SystemRandom

from affine_sat import _prepare
from boolean_sum import GF2Extension, boolean_sum
from rado_sat import (extend_core_model, maximum_independent_representatives,
                      reduce_to_rado_core, solve_rado)
from sat_lab import eval_cnf
from xor_blocks import solve_xor


def _coordinates(reduction):
    _, cnf, equations, variables, index, space = _prepare(
        reduction["core_clauses"], reduction["equations"])
    if space is None:
        raise AssertionError("A positive Rado core must have a consistent affine domain")
    rows = {}
    basis_masks = []
    for clause in cnf:
        for literal in clause:
            mask, _ = space.reduce(1 << index[abs(literal)], int(literal < 0))
            for pivot in sorted(rows, reverse=True):
                if mask & (1 << pivot):
                    mask ^= rows[pivot][0]
            if mask:
                coordinate = len(basis_masks)
                basis_masks.append(mask)
                rows[mask.bit_length() - 1] = (mask, coordinate)

    def express(mask):
        result = 0
        for pivot in sorted(rows, reverse=True):
            if mask & (1 << pivot):
                row, coordinate = rows[pivot]
                mask ^= row
                result ^= 1 << coordinate
        if mask:
            raise AssertionError("Core literal is outside its coordinate span")
        return result

    forms = []
    for clause in cnf:
        group = []
        for literal in clause:
            mask, constant = space.reduce(1 << index[abs(literal)], int(literal < 0))
            group.append((literal, express(mask), constant))
        forms.append(tuple(group))
    rank = len(basis_masks)
    matched = maximum_independent_representatives(
        tuple(mask for _, mask, _ in group) for group in forms)
    # Rank alone does NOT suffice for the weighted witness criterion. There
    # must be rank many distinct matched clauses with independent normals.
    if matched["size"] != rank:
        raise AssertionError("Weighted criterion lacks a full-rank matched subfamily")
    if rank != reduction["stats"]["core_rank"]:
        raise AssertionError("Rado and coordinate ranks disagree")
    if len(forms) - rank != reduction["stats"]["deficiency"]:
        raise AssertionError("Coordinate change altered the deficiency parameter")
    return {"clauses": cnf, "equations": equations, "variables": variables,
            "basis_masks": tuple(basis_masks), "forms": tuple(forms),
            "rank": rank, "deficiency": len(forms) - rank}


def _literal_row(mask, constant, dimension):
    return (constant,) + tuple(int(bool(mask & (1 << i))) for i in range(dimension))


def _sample_rows(compiled, field, rng):
    result = []
    rank = compiled["rank"]
    for group in compiled["forms"]:
        row = [0] * (rank + 1)
        for _, mask, constant in group:
            weight = rng.randrange(field.q)
            if constant:
                row[0] ^= weight
            while mask:
                bit = mask & -mask
                row[bit.bit_length()] ^= weight
                mask ^= bit
        result.append(tuple(row))
    return result


def _recover(compiled, numerical_rows, nonzero, field, stats):
    rank = compiled["rank"]
    rows = list(numerical_rows)
    selected = []
    current = nonzero
    for i, group in enumerate(compiled["forms"]):
        for literal, mask, constant in group:
            rows[i] = _literal_row(mask, constant, rank)
            value = boolean_sum(tuple(rows), rank, field, stats)
            if value:
                selected.append((literal, mask, constant))
                current = value
                break
        else:
            raise AssertionError("Linearity failed during original-literal recovery")
    if current != 1:
        raise AssertionError("Selected Boolean equations must have odd parity exactly one")
    coordinate_equations = []
    for _, mask, constant in selected:
        support = tuple(i + 1 for i in range(rank) if mask & (1 << i))
        coordinate_equations.append((support, constant ^ 1))
    values = solve_xor(coordinate_equations)
    if values is None or set(values) != set(range(1, rank + 1)):
        raise AssertionError("A nonzero selected sum must give a unique coordinate model")
    actual_equations = list(compiled["equations"])
    for i, mask in enumerate(compiled["basis_masks"]):
        support = tuple(v for j, v in enumerate(compiled["variables"]) if mask & (1 << j))
        actual_equations.append((support, int(values[i + 1])))
    model = solve_xor(actual_equations)
    if model is None:
        raise AssertionError("Independent core coordinates cannot fail to extend")
    complete = {variable: False for variable in compiled["variables"]}
    complete.update(model)
    if not eval_cnf(compiled["clauses"], complete):
        raise AssertionError("Recovered coordinate witness violates a core clause")
    return complete, tuple(literal for literal, _, _ in selected)


def solve_weighted(clauses, equations=(), trials=4, seed=None, max_deficiency=None):
    """Detect SAT with a checked model, or report structural UNSAT / UNKNOWN.

    Default randomness uses SystemRandom. An explicit seed is for reproducible
    experiments; a fixed/adversarial seed carries no probabilistic guarantee.
    trials=0 disables sampling. max_deficiency is an optional explicit resource
    guard; exceeding it reports UNKNOWN without starting an exponential sum.
    """
    if type(trials) is not int or trials < 0:
        raise ValueError("trials must be a nonnegative integer")
    if max_deficiency is not None and (type(max_deficiency) is not int or max_deficiency < 0):
        raise ValueError("max_deficiency must be None or a nonnegative integer")
    raw = tuple(tuple(clause) for clause in clauses)
    equations = tuple((tuple(support), rhs) for support, rhs in equations)
    reduction = reduce_to_rado_core(raw, equations)
    stats = {"reduction": reduction["stats"], "trials_requested": trials,
             "trials_used": 0, "random_source": "system" if seed is None else "seeded",
             "field_size": None, "field_bits": None, "numeric": {},
             "core_rank": reduction["stats"]["core_rank"],
             "deficiency": reduction["stats"]["deficiency"],
             "miss_probability_bound": None}
    if reduction["status"] in ("sat", "unsat"):
        return {"status": reduction["status"], "model": reduction["model"],
                "stats": stats, "reason": reduction["reason"]}
    deficiency = reduction["stats"]["deficiency"]
    if max_deficiency is not None and deficiency > max_deficiency:
        return {"status": "unknown", "model": None, "stats": stats,
                "reason": "explicit_deficiency_budget"}
    if not trials:
        return {"status": "unknown", "model": None, "stats": stats,
                "reason": "no_trials_requested"}
    compiled = _coordinates(reduction)
    rank = compiled["rank"]
    m = len(compiled["forms"])
    bits = (4 * (m + 1) - 1).bit_length()
    field = GF2Extension(bits)
    stats.update(field_size=field.q, field_bits=field.bits)
    rng = SystemRandom() if seed is None else Random(seed)
    for attempt in range(1, trials + 1):
        rows = _sample_rows(compiled, field, rng)
        value = boolean_sum(rows, rank, field, stats["numeric"])
        stats["trials_used"] = attempt
        if not value:
            continue
        core_model, selected = _recover(compiled, rows, value, field, stats["numeric"])
        model = extend_core_model(raw, equations, reduction, core_model)
        if not eval_cnf(raw, model):
            raise AssertionError("Lifted weighted witness violates the original formula")
        stats["selected_original_literals"] = selected
        return {"status": "sat", "model": model, "stats": stats,
                "reason": "nonzero_weighted_sum_and_verified_original_model"}
    if seed is None:
        # Exact rational bound under independent uniform field samples. A zero
        # outcome still is not an UNSAT certificate and is labelled UNKNOWN.
        stats["miss_probability_bound"] = {"numerator": m ** trials,
                                             "denominator": field.q ** trials}
    return {"status": "unknown", "model": None, "stats": stats,
            "reason": "all_weighted_trials_zero"}


def solve_weighted_exact(clauses, equations=(), trials=4, seed=None, max_deficiency=None):
    """Complete exact interface; inconclusive trials use exponential fallback.

    Its worst-case time is NOT claimed to be 2**deficiency times a polynomial:
    the deterministic fallback retains the earlier core-rank exponential bound.
    """
    raw = tuple(tuple(clause) for clause in clauses)
    equations = tuple((tuple(support), rhs) for support, rhs in equations)
    detected = solve_weighted(raw, equations, trials, seed, max_deficiency)
    if detected["status"] != "unknown":
        return {"sat": detected["status"] == "sat", "model": detected["model"],
                "stats": {"weighted": detected["stats"], "fallback": None},
                "method": detected["reason"]}
    result = solve_rado(raw, equations)
    return {"sat": result["sat"], "model": result["model"],
            "stats": {"weighted": detected["stats"], "fallback": result["stats"]},
            "method": "deterministic_exponential_fallback"}
