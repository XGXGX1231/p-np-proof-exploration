"""Polynomial independent-representative search and exact affine SAT cores.

Rado--Hall certification is sufficient for SAT, not necessary. On failure,
exchange-graph reachability yields an equisatisfiable core with Gaussian model
extension. The fallback search on that core is still exponential in general.
"""

from collections import deque

from affine_sat import _clause_basis, _prepare, _relevant_rank, solve_affine
from sat_lab import eval_cnf
from xor_blocks import solve_xor


def _rank(vectors):
    basis = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = vector
                break
            vector ^= basis[pivot]
    return len(basis)


def maximum_independent_representatives(groups):
    """Maximize distinct-group representatives with GF(2)-independent vectors.

    Equal vectors in different groups remain DISTINCT ground elements. Integer
    bitmasks describe coefficient vectors only: affine constants are not an
    extra coordinate. A multi-source BFS finds a shortest augmenting path.
    Empty groups and zero vectors are allowed and correctly cause deficiency.
    """
    groups = tuple(tuple(group) for group in groups)
    if any(type(mask) is not int or mask < 0 for group in groups for mask in group):
        raise ValueError("Each coefficient vector must be a nonnegative integer bitmask")
    ground = [(group, element, vector) for group, vectors in enumerate(groups)
              for element, vector in enumerate(vectors)]
    members = [[] for _ in groups]
    for identifier, (group, _, _) in enumerate(ground):
        members[group].append(identifier)
    selected = set()
    stats = {"augmentations": 0, "independence_oracle_calls": 0,
             "max_path_length": 0, "ground_elements": len(ground),
             "exchange_graph_searches": 0}

    def independent(identifiers):
        stats["independence_oracle_calls"] += 1
        identifiers = tuple(identifiers)
        return _rank(ground[i][2] for i in identifiers) == len(identifiers)

    while True:
        stats["exchange_graph_searches"] += 1
        ordered = sorted(selected)
        represented = {ground[i][0] for i in ordered}
        sources = [i for i, (group, _, _) in enumerate(ground)
                   if group not in represented]
        parents = {identifier: None for identifier in sources}
        queue = deque(sources)
        sink = None
        while queue:
            element = queue.popleft()
            if element not in selected:
                if independent(ordered + [element]):
                    sink = element
                    break
                # Outside -> inside: preserve the LINEAR matroid on exchange.
                for old in ordered:
                    if old not in parents and independent(
                            [i for i in ordered if i != old] + [element]):
                        parents[old] = element
                        queue.append(old)
            else:
                # Inside -> outside: preserve the PARTITION matroid. Edges to
                # unused groups are unnecessary: those vertices are sources at
                # distance zero already. Every other useful edge has same group.
                for new in members[ground[element][0]]:
                    if new not in selected and new not in parents:
                        parents[new] = element
                        queue.append(new)
        if sink is None:
            reachable = set(parents)
            break
        path = []
        element = sink
        while element is not None:
            path.append(element)
            element = parents[element]
        previous_size = len(selected)
        selected.symmetric_difference_update(path)
        if len(selected) != previous_size + 1 or not independent(sorted(selected)):
            raise AssertionError("Shortest-path augmentation lost linear independence")
        if len({ground[i][0] for i in selected}) != len(selected):
            raise AssertionError("Shortest-path augmentation repeated a group")
        stats["augmentations"] += 1
        stats["max_path_length"] = max(stats["max_path_length"], len(path))

    represented = {ground[i][0] for i in selected}
    core = set(range(len(groups))) - represented
    core.update(ground[i][0] for i in selected & reachable)
    core_vectors = [vector for group in sorted(core) for vector in groups[group]]
    core_rank = _rank(core_vectors)
    outside = [ground[i][2] for i in sorted(selected) if ground[i][0] not in core]
    deficiency = len(groups) - len(selected)
    if len(core) - core_rank != deficiency:
        raise AssertionError("Reachable core failed the exact deficiency identity")
    if _rank(core_vectors + outside) != core_rank + len(outside):
        raise AssertionError("Outside representatives are not independent modulo the core")
    return {"selected": tuple((ground[i][0], ground[i][1]) for i in sorted(selected)),
            "size": len(selected), "deficiency": deficiency,
            "core_groups": tuple(sorted(core)), "core_rank": core_rank,
            "stats": stats}


def _original_model(variables, equations, chosen_literals, fixed=()):
    extra = [((variable,), int(value)) for variable, value in fixed]
    extra.extend(((abs(literal),), int(literal > 0)) for literal in chosen_literals)
    solution = solve_xor(tuple(equations) + tuple(extra))
    if solution is None:
        raise AssertionError("Proved independent extension constraints became inconsistent")
    model = {variable: False for variable in variables}
    model.update(solution)
    return model


def reduce_to_rado_core(clauses, equations=()):
    """Find a direct SAT certificate or a model-extendible residual core.

    UNSAT is returned here only for an inconsistent original affine system or
    a clause identically false on it. Missing full representatives means
    'reduced', never UNSAT. Original clause semantics, signs, and variables are
    preserved; no independent existential renaming is performed.
    """
    raw, cnf, equations, variables, index, space = _prepare(clauses, equations)
    stats = {"input_variables": len(variables), "input_clauses": len(cnf),
             "active_clauses": 0, "affine_true_clauses": 0,
             "representative_count": 0, "deficiency": 0,
             "core_rank": 0, "core_clauses": 0,
             "rho": 0 if space is None else _relevant_rank(space, cnf, index)}
    base = {"model": None, "equations": equations, "core_clauses": (),
            "outside_literals": (), "core_variable_ids": (), "stats": stats}
    if space is None:
        return dict(base, status="unsat", reason="inconsistent_affine_system")
    active, candidates = [], []
    for clause in cnf:
        status, _ = _clause_basis(space, clause, index)
        if status == "true":
            stats["affine_true_clauses"] += 1
            continue
        if status == "false":
            return dict(base, status="unsat", reason="affine_false_clause",
                        core_clauses=(clause,))
        group = []
        for literal in clause:
            mask, _ = space.reduce(1 << index[abs(literal)], int(literal < 0))
            if mask:
                group.append((literal, mask))
        active.append(clause)
        candidates.append(group)
    result = maximum_independent_representatives(
        tuple(mask for _, mask in group) for group in candidates)
    core_indices = set(result["core_groups"])
    core_clauses = tuple(clause for i, clause in enumerate(active) if i in core_indices)
    outside_literals = tuple(candidates[group][element][0]
                             for group, element in result["selected"] if group not in core_indices)
    stats.update(active_clauses=len(active), representative_count=result["size"],
                 deficiency=result["deficiency"], core_rank=result["core_rank"],
                 core_clauses=len(core_clauses), matroid=result["stats"])
    base.update(core_clauses=core_clauses, outside_literals=outside_literals,
                core_variable_ids=tuple(sorted({abs(l) for c in core_clauses for l in c})),
                selected=tuple((group, candidates[group][element][0])
                               for group, element in result["selected"]))
    if result["deficiency"] == 0:
        model = _original_model(variables, equations, outside_literals)
        if not eval_cnf(raw, model):
            raise AssertionError("Independent representatives did not yield an original model")
        return dict(base, status="sat", model=model, reason="full_independent_representatives")
    return dict(base, status="reduced", reason="positive_rado_deficiency")


def extend_core_model(clauses, equations, reduction, core_model):
    """Extend a genuine core model while keeping every core variable fixed.

    reduction must be the output for this original input. Core variables and
    every variable mentioned in original equations must have Boolean values.
    Missing unrelated outer variables are filled after Gaussian reconstruction.
    """
    raw, _, equations, variables, _, _ = _prepare(clauses, equations)
    if reduction["status"] == "unsat":
        raise ValueError("An UNSAT reduction has no model to extend")
    required = set(reduction["core_variable_ids"])
    required.update(v for support, _ in equations for v in support)
    if any(v not in core_model or type(core_model[v]) is not bool for v in required):
        raise ValueError("Supply Boolean values for all core and equation variables")
    if not eval_cnf(reduction["core_clauses"], core_model):
        raise ValueError("Given model does not satisfy the core CNF")
    if not all((sum(core_model[v] for v in support) & 1) == rhs
               for support, rhs in equations):
        raise ValueError("Given model does not satisfy the original equations")
    fixed = tuple((v, core_model[v]) for v in reduction["core_variable_ids"])
    model = _original_model(variables, equations, reduction["outside_literals"], fixed)
    if not eval_cnf(raw, model):
        raise AssertionError("Core extension violates the original CNF")
    return model


def solve_rado(clauses, equations=()):
    """Complete exact solver: polynomial Rado reduction, then affine search.

    The fallback remains O(alpha_w**core_rank * poly(N)), not polynomial for
    arbitrary input. A small deficiency alone has not been proved sufficient
    for that time bound to become polynomial in this implementation.
    """
    raw = tuple(tuple(clause) for clause in clauses)
    equations = tuple((tuple(support), rhs) for support, rhs in equations)
    reduction = reduce_to_rado_core(raw, equations)
    stats = {"reduction": reduction["stats"], "core_search": None}
    if reduction["status"] != "reduced":
        return {"sat": reduction["status"] == "sat",
                "model": reduction["model"], "stats": stats}
    result = solve_affine(reduction["core_clauses"], equations)
    stats["core_search"] = result["stats"]
    model = (extend_core_model(raw, equations, reduction, result["model"])
             if result["sat"] else None)
    return {"sat": result["sat"], "model": model, "stats": stats}
