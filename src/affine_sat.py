"""Exact clause branching on a shared GF(2) affine space.

The proved bound is O(alpha_w**rho * poly(N)), still exponential in general.
No clause expansion and no independently renamed existential witnesses are
used. Every returned model is checked against both parts of the original input.
"""

from collections import Counter
from dataclasses import dataclass

from sat_lab import eval_cnf, normalize


@dataclass(frozen=True)
class _Space:
    # Descending pivot order. Every row is (pivot, coefficient_bitset, rhs).
    rows: tuple = ()

    def reduce(self, mask, constant):
        """Reduce the affine form mask*x XOR constant modulo this space."""
        for pivot, row, rhs in self.rows:
            if mask & (1 << pivot):
                mask ^= row
                constant ^= rhs
        return mask, constant

    def add(self, mask, rhs):
        mask, rhs = self.reduce(mask, rhs)
        if not mask:
            return None if rhs else self
        row = (mask.bit_length() - 1, mask, rhs)
        return _Space(tuple(sorted(self.rows + (row,), reverse=True)))

    def model(self, variables):
        bits = 0
        for pivot, mask, rhs in reversed(self.rows):
            value = rhs ^ ((mask & bits).bit_count() & 1)
            if value:
                bits |= 1 << pivot
        return {variable: bool(bits & (1 << index))
                for index, variable in enumerate(variables)}


def _linear_rank(masks):
    basis = {}
    for mask in masks:
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = mask
                break
            mask ^= basis[pivot]
    return len(basis)


def _prepare(clauses, equations):
    raw = tuple(tuple(clause) for clause in clauses)
    cnf = normalize(raw)  # Also validates every literal.
    equations = tuple((tuple(support), rhs) for support, rhs in equations)
    mentioned = {abs(literal) for clause in raw for literal in clause}
    for support, rhs in equations:
        if any(type(variable) is not int or variable <= 0 for variable in support):
            raise ValueError("Equation variables must be positive integers")
        if type(rhs) is not int or rhs not in (0, 1):
            raise ValueError("Equation rhs must be 0 or 1")
        mentioned.update(support)
    variables = tuple(sorted(mentioned))
    index = {variable: i for i, variable in enumerate(variables)}
    space = _Space()
    for support, rhs in equations:
        mask = 0
        for variable in support:
            mask ^= 1 << index[variable]
        space = space.add(mask, rhs)
        if space is None:
            break
    return raw, cnf, equations, variables, index, space


def _clause_basis(space, clause, index):
    """Classify the simultaneous falsity equations, retaining affine constants.

    Returned independent pairs (mask, rhs) mean truth functions mask*x XOR rhs.
    Row operations preserve their common zero set. Inconsistent zero equations
    make the clause identically true, even when coefficient rank is nonzero.
    """
    local = _Space()
    independent = []
    for literal in clause:
        mask, rhs = space.reduce(1 << index[abs(literal)], int(literal < 0))
        mask, rhs = local.reduce(mask, rhs)
        if not mask:
            if rhs:
                return "true", ()
            continue
        independent.append((mask, rhs))
        local = local.add(mask, rhs)
    if not independent:
        return "false", ()
    return "split", tuple(independent)


def _relevant_rank(space, cnf, index):
    mentioned = sorted({abs(literal) for clause in cnf for literal in clause})
    return _linear_rank(space.reduce(1 << index[v], 0)[0] for v in mentioned)


def decompose_clause(clause, equations=()):
    """Expose an exact disjoint partition for checking the branching lemma.

    Branches contain NEW equations only; each must be conjoined with the input
    equations. Original input variables are never independently renamed.
    Status is 'inconsistent', 'true', 'false', or 'split'. Tautological clauses
    are deliberately classified by affine reasoning, before CNF normalization.
    """
    clause = tuple(clause)
    _, _, _, variables, index, space = _prepare((clause,), equations)
    if space is None:
        return {"status": "inconsistent", "rank": 0, "dimension": -1,
                "variables": variables, "branches": ()}
    status, forms = _clause_basis(space, clause, index)
    branches = []
    prefix = []
    for mask, rhs in forms:
        support = tuple(v for i, v in enumerate(variables) if mask & (1 << i))
        branches.append(tuple(prefix + [(support, rhs ^ 1)]))
        prefix.append((support, rhs))
    if status == "true":
        branches = [()]
    return {"status": status, "rank": len(forms),
            "dimension": len(variables) - len(space.rows),
            "variables": variables, "branches": tuple(branches)}


def solve_affine(clauses, equations=()):
    """Solve CNF AND XOR exactly, returning a complete original-variable model.

    The stack is depth first and iterative, so Python's recursion limit does
    not limit the number of affine rank-one propagation steps. The relevant
    rank is computed after syntactic CNF normalization. An inconsistent input
    affine system has dimension -1, conventionally relevant rank zero.
    """
    raw, cnf, equations, variables, index, space = _prepare(clauses, equations)
    stats = {
        "nodes": 0, "max_depth": 0, "max_clause_rank": 0,
        "initial_dimension": -1 if space is None else len(variables) - len(space.rows),
        "initial_relevant_rank": 0 if space is None else _relevant_rank(space, cnf, index),
        "branches_by_rank": {}, "generated_branches": 0,
        "rank_drop_checks": 0, "rank_drop_violations": 0,
        "affine_true_clauses": 0, "affine_false_clauses": 0,
        "max_frontier": 1,
    }
    if space is None:
        stats["nodes"] = 1
        return {"sat": False, "model": None, "stats": stats}
    frontier = [(space, cnf, 0)]
    branching = Counter()
    while frontier:
        space, active, depth = frontier.pop()
        stats["nodes"] += 1
        stats["max_depth"] = max(stats["max_depth"], depth)
        pending = []
        selected = None
        rejected = False
        for clause in active:
            status, forms = _clause_basis(space, clause, index)
            if status == "false":
                stats["affine_false_clauses"] += 1
                rejected = True
                break
            if status == "true":
                stats["affine_true_clauses"] += 1
                continue
            rank = len(forms)
            stats["max_clause_rank"] = max(stats["max_clause_rank"], rank)
            pending.append(clause)
            score = (rank, len(clause), clause)
            if selected is None or score < selected[0]:
                selected = (score, clause, forms)
        if rejected:
            continue
        if not pending:
            model = space.model(variables)
            if not eval_cnf(raw, model):
                raise AssertionError("Affine witness violates the original CNF")
            if not all((sum(model[v] for v in support) & 1) == rhs
                       for support, rhs in equations):
                raise AssertionError("Affine witness violates an original XOR")
            stats["branches_by_rank"] = dict(sorted(branching.items()))
            return {"sat": True, "model": model, "stats": stats}
        _, clause, forms = selected
        relevant_rank = _relevant_rank(space, pending, index)
        next_cnf = tuple(c for c in pending if c != clause)
        branching[len(forms)] += 1
        children = []
        prefix = space
        for j, (mask, rhs) in enumerate(forms, 1):
            child = prefix.add(mask, rhs ^ 1)
            prefix = prefix.add(mask, rhs)
            if child is None or prefix is None:
                raise AssertionError("Independent affine forms produced an empty branch")
            if len(child.rows) - len(space.rows) != j:
                raise AssertionError("Branch affine codimension is incorrect")
            new_rank = _relevant_rank(child, next_cnf, index)
            stats["rank_drop_checks"] += 1
            if new_rank > relevant_rank - j:
                stats["rank_drop_violations"] += 1
                raise AssertionError("Global relevant rank failed to drop")
            children.append((child, next_cnf, depth + 1))
            stats["generated_branches"] += 1
        frontier.extend(reversed(children))
        stats["max_frontier"] = max(stats["max_frontier"], len(frontier))
    stats["branches_by_rank"] = dict(sorted(branching.items()))
    return {"sat": False, "model": None, "stats": stats}
