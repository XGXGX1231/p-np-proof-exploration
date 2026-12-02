"""Decision/measurement closure: affine rank-one saturation and Rado cores.

This module does NOT implement a new complete SAT solver or model lifting.
Every step is equisatisfiable, but a current core model need not satisfy earlier
discarded clauses.  Callers must not treat returned clauses/equations as a
pointwise-equivalent replacement on all original variables.  The explicit
model_reconstruction=False flag applies even when status is 'sat'.

Complementary-pair merging is a separate ordinary-CNF helper.  It is NOT part
of close_affine: adding it would change the closure refuted by the experiment.
"""

from affine_sat import decompose_clause
from rado_sat import reduce_to_rado_core
from sat_lab import normalize


def leaf_path_contradiction(depth=3):
    """Full binary-tree path CNF, with exactly 2**depth leaves/clauses.

    Heap labels 1..2**depth-1 name the internal-node variables.  Each Boolean
    assignment falsifies exactly one leaf clause, so the formula is UNSAT.
    Explicit hard bound 1 <= depth <= 6 prevents accidental exponential jobs.
    """
    if type(depth) is not int or not 1 <= depth <= 6:
        raise ValueError("depth must be an integer in [1, 6]")
    clauses = []
    for leaf in range(1 << depth):
        node, clause = 1, []
        for shift in reversed(range(depth)):
            bit = (leaf >> shift) & 1
            clause.append(-node if bit else node)
            node = 2 * node + bit
        clauses.append(tuple(clause))
    return tuple(clauses)


def _inspect(clauses, equations):
    clauses = normalize(clauses)
    probe = decompose_clause((), equations)
    if probe["status"] == "inconsistent":
        return {"status": "unsat", "reason": "inconsistent_affine_system",
                "clauses": clauses, "delta": None, "rho": None,
                "rank1": None, "ranks": (), "true_removed": 0}
    active, ranks, rank1 = [], [], None
    true_removed = 0
    for clause in clauses:
        decomposition = decompose_clause(clause, equations)
        if decomposition["status"] == "false":
            return {"status": "unsat", "reason": "affine_false_clause",
                    "clauses": clauses, "delta": None, "rho": None,
                    "rank1": None, "ranks": (), "true_removed": true_removed}
        if decomposition["status"] == "true":
            true_removed += 1
            continue
        active.append(clause)
        ranks.append(decomposition["rank"])
        if decomposition["rank"] == 1 and rank1 is None:
            branches = decomposition["branches"]
            if len(branches) != 1 or len(branches[0]) != 1:
                raise AssertionError("Rank-one clause has no single exact truth equation")
            rank1 = (clause, branches[0][0], decomposition["dimension"])
    active = tuple(active)
    reduction = reduce_to_rado_core(active, equations)
    if reduction["status"] == "unsat":
        raise AssertionError("Affine clause classification and Rado inspection disagree")
    return {"status": reduction["status"], "clauses": active,
            "delta": reduction["stats"]["deficiency"],
            "rho": reduction["stats"]["rho"], "rank1": rank1,
            "ranks": tuple(ranks), "true_removed": true_removed,
            "reduction": reduction}


def close_affine(clauses, equations=()):
    """Saturate rank-one clauses, apply Rado cores, repeat to a fixed point.

    Returns status in {'sat','unsat','reduced'}, current core clauses, current
    equations, stages, and statistics.  No original-variable model is returned.
    This is only a decision/measurement interface.  In particular, do not send
    an arbitrary returned-core model directly to a user as an original witness.

    Each enforced row is independent.  Each nonterminal Rado step strictly
    removes clauses.  Thus at most n + m nonterminal steps occur; each uses
    polynomial work in the explicit input size.
    """
    raw = tuple(tuple(clause) for clause in clauses)
    equations = tuple((tuple(support), rhs) for support, rhs in equations)
    normalized = normalize(raw)
    mentioned = {abs(literal) for clause in raw for literal in clause}
    mentioned.update(variable for support, _ in equations for variable in support)
    stats = {"input_variables": len(mentioned), "input_clauses": len(normalized),
             "iterations": 0, "rank1_enforcements": 0,
             "rado_core_reductions": 0, "affine_true_clauses_removed": 0,
             "final_delta": None, "final_rho": None,
             "final_max_clause_rank": 0, "final_clause_count": 0}
    stages = []
    state = _inspect(normalized, equations)

    def finish(status, current):
        current_clauses = () if status == "sat" else current["clauses"]
        stats.update(final_delta=current["delta"], final_rho=current["rho"],
                     final_max_clause_rank=max(current["ranks"], default=0),
                     final_clause_count=len(current_clauses))
        return {"status": status, "clauses": current_clauses,
                "equations": equations, "stages": tuple(stages), "stats": stats,
                "interface": "decision_and_measurement_only", "model": None,
                "model_reconstruction": False}

    while True:
        stats["iterations"] += 1
        if stats["iterations"] > len(mentioned) + len(normalized) + 1:
            raise AssertionError("Closure exceeded its dimension/clause-count progress bound")
        stats["affine_true_clauses_removed"] += state["true_removed"]
        if state["status"] == "unsat":
            stages.append({"kind": "reject", "reason": state["reason"]})
            return finish("unsat", state)

        if state["rank1"] is not None:
            clause, equation, before_dimension = state["rank1"]
            new_equations = equations + (equation,)
            check = decompose_clause(clause, new_equations)
            if (check["status"] != "true"
                    or check["dimension"] != before_dimension - 1):
                raise AssertionError("Rank-one enforcement was not an independent truth equation")
            following = _inspect(state["clauses"], new_equations)
            if following["delta"] is not None and following["delta"] > state["delta"]:
                raise AssertionError("Rank-one saturation increased Rado deficiency")
            stages.append({"kind": "rank1", "clause": clause, "equation": equation,
                           "input_delta": state["delta"],
                           "output_delta": following["delta"],
                           "input_clauses": len(state["clauses"]),
                           "output_clauses": len(following["clauses"])})
            equations = new_equations
            stats["rank1_enforcements"] += 1
            state = following
            continue

        reduction = state["reduction"]
        if reduction["status"] == "sat":
            stages.append({"kind": "rado_sat_certificate", "input_delta": 0,
                           "output_delta": 0,
                           "removed_clauses": len(state["clauses"]),
                           "outside_literals": reduction["outside_literals"]})
            return finish("sat", state)
        core = reduction["core_clauses"]
        if len(core) == len(state["clauses"]):
            stages.append({"kind": "fixed_point", "delta": state["delta"],
                           "clauses": len(core), "clause_ranks": state["ranks"]})
            return finish("reduced", state)
        following = _inspect(core, equations)
        if following["delta"] != state["delta"]:
            raise AssertionError("Rado core failed to preserve exact deficiency")
        stages.append({"kind": "rado_core", "input_delta": state["delta"],
                       "output_delta": following["delta"],
                       "removed_clauses": len(state["clauses"]) - len(core),
                       "outside_literals": reduction["outside_literals"],
                       "core_variable_ids": reduction["core_variable_ids"]})
        stats["rado_core_reductions"] += 1
        state = following


def merge_complementary_pairs(clauses):
    """Ordinary canonical CNF only: saturate (C v f)&(C v not-f) == C.

    This helper is deliberately separate from close_affine.  It preserves the
    full Boolean function, not just satisfiability, and strictly decreases the
    normalized clause count at every successful pair replacement.
    """
    current = normalize(tuple(tuple(clause) for clause in clauses))
    while True:
        replacement = None
        for i, left in enumerate(current):
            for j in range(i + 1, len(current)):
                right = current[j]
                if len(left) != len(right):
                    continue
                only_left = set(left) - set(right)
                only_right = set(right) - set(left)
                if (len(only_left) == len(only_right) == 1
                        and next(iter(only_left)) == -next(iter(only_right))):
                    replacement = i, j, tuple(set(left) & set(right))
                    break
            if replacement is not None:
                break
        if replacement is None:
            return current
        i, j, common = replacement
        current = normalize([clause for index, clause in enumerate(current)
                             if index not in (i, j)] + [common])
