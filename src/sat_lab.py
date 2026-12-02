"""Deterministic exact SAT experiments; no claim that P = NP.

Rules: unit/pure assignments, blocked clause deletion, and clause-count
nonincreasing Davis--Putnam elimination. Fallback is exhaustive binary branching.
All SAT answers carry an original-formula witness, reconstructed in reverse.
Only the Python standard library is used.
"""

from collections import Counter
from dataclasses import asdict, dataclass
from itertools import product


def lit_key(literal):
    return abs(literal), literal < 0


def normalize(clauses):
    unique = set()
    for raw in clauses:
        raw = tuple(raw)
        if any(type(lit) is not int or lit == 0 for lit in raw):
            raise ValueError("Literals must be nonzero integers")
        clause = frozenset(raw)
        if not clause:
            return ((),)
        if any(-lit in clause for lit in clause):
            continue
        unique.add(clause)
    ordered = sorted(unique, key=lambda c: (len(c), tuple(sorted(c, key=lit_key))))
    kept = []
    for clause in ordered:
        if not any(old <= clause for old in kept):
            kept.append(clause)
    return tuple(tuple(sorted(c, key=lit_key)) for c in kept)


def eval_cnf(cnf, model):
    return all(any(bool(model.get(abs(lit), False)) == (lit > 0)
                   for lit in clause) for clause in cnf)


def restrict(cnf, variable, value):
    literal = variable if value else -variable
    return normalize(tuple(l for l in c if l != -literal)
                     for c in cnf if literal not in c)


def eliminate(cnf, variable):
    positive = [tuple(l for l in c if l != variable) for c in cnf if variable in c]
    negative = [tuple(l for l in c if l != -variable) for c in cnf if -variable in c]
    rest = [c for c in cnf if variable not in c and -variable not in c]
    return normalize(rest + [a + b for a in positive for b in negative])


def is_blocked(cnf, clause, pivot):
    if pivot not in clause:
        return False
    left = set(clause) - {pivot}
    for other in cnf:
        if -pivot not in other:
            continue
        resolvent = left | (set(other) - {-pivot})
        if not any(-lit in resolvent for lit in resolvent):
            return False
    return True


def variables(cnf):
    return sorted({abs(lit) for clause in cnf for lit in clause})


@dataclass
class Stats:
    nodes: int = 0
    decisions: int = 0
    units: int = 0
    pure: int = 0
    blocked: int = 0
    eliminated: int = 0
    rejected_candidates: int = 0
    peak_clauses: int = 0
    peak_literals: int = 0
    max_depth: int = 0


def reduce_formula(cnf, stats=None):
    """Return a reduced formula and an immutable-data reconstruction trace.

    This interface existentially quantifies every active variable. It must not
    be used unchanged for projection with protected free variables/assumptions.
    """
    if stats is None:
        stats = Stats()
    cnf = normalize(cnf)
    trace = []
    while True:
        stats.peak_clauses = max(stats.peak_clauses, len(cnf))
        stats.peak_literals = max(stats.peak_literals, sum(map(len, cnf)))
        if not cnf or cnf == ((),):
            return cnf, trace
        unit = next((c[0] for c in cnf if len(c) == 1), None)
        if unit is not None:
            trace.append(("assign", abs(unit), unit > 0))
            stats.units += 1
            cnf = restrict(cnf, abs(unit), unit > 0)
            continue
        occurrences = Counter(lit for clause in cnf for lit in clause)
        pure = next((lit for lit in sorted(occurrences, key=lit_key)
                     if -lit not in occurrences), None)
        if pure is not None:
            trace.append(("assign", abs(pure), pure > 0))
            stats.pure += 1
            cnf = restrict(cnf, abs(pure), pure > 0)
            continue
        blocker = next(((clause, pivot) for clause in cnf for pivot in clause
                        if is_blocked(cnf, clause, pivot)), None)
        if blocker is not None:
            clause, pivot = blocker
            trace.append(("blocked", clause, pivot))
            stats.blocked += 1
            cnf = tuple(c for c in cnf if c != clause)
            continue
        accepted = False
        order = sorted(variables(cnf), key=lambda v: (occurrences[v] * occurrences[-v], v))
        for variable in order:
            candidate = eliminate(cnf, variable)
            if len(candidate) <= len(cnf):
                positive = tuple(tuple(l for l in c if l != variable)
                                 for c in cnf if variable in c)
                negative = tuple(tuple(l for l in c if l != -variable)
                                 for c in cnf if -variable in c)
                trace.append(("eliminate", variable, positive, negative))
                stats.eliminated += 1
                cnf = candidate
                accepted = True
                break
            stats.rejected_candidates += 1
        if not accepted:
            return cnf, trace


def restore(model, trace):
    for event in reversed(trace):
        if event[0] == "assign":
            _, variable, value = event
            model[variable] = value
        elif event[0] == "blocked":
            _, clause, pivot = event
            if not eval_cnf((clause,), model):
                model[abs(pivot)] = pivot > 0
        elif event[0] == "eliminate":
            _, variable, positive, negative = event
            need_true = not eval_cnf(positive, model)
            need_false = not eval_cnf(negative, model)
            if need_true and need_false:
                raise AssertionError("Inconsistent reconstruction buckets")
            model[variable] = need_true
        else:
            raise AssertionError("Unknown trace event")
    return model


def solve(clauses):
    raw = tuple(tuple(c) for c in clauses)
    original = normalize(raw)
    original_variables = variables(raw)
    stats = Stats()

    def search(cnf, depth):
        stats.nodes += 1
        stats.max_depth = max(stats.max_depth, depth)
        cnf, trace = reduce_formula(cnf, stats)
        if cnf == ((),):
            return None
        if not cnf:
            return restore({v: False for v in original_variables}, trace)
        counts = Counter(abs(lit) for c in cnf for lit in c)
        variable = min(counts, key=lambda v: (-counts[v], v))
        stats.decisions += 1
        for value in (False, True):
            model = search(restrict(cnf, variable, value), depth + 1)
            if model is not None:
                model[variable] = value
                return restore(model, trace)
        return None

    model = search(original, 0)
    if model is not None and not eval_cnf(raw, model):
        raise AssertionError("Reconstructed witness does not satisfy the input")
    return {"sat": model is not None, "model": model, "stats": asdict(stats)}


def brute_force(clauses):
    raw = tuple(tuple(c) for c in clauses)
    vs = variables(raw)
    for values in product((False, True), repeat=len(vs)):
        model = dict(zip(vs, values))
        if eval_cnf(raw, model):
            return model
    return None


def cycle4_tseitin(vertex_count, odd=False):
    """Cayley cycle edges +/-1,+/-2; a connected simple 4-regular graph."""
    if vertex_count < 5:
        raise ValueError("At least five vertices are required")
    edges = sorted({tuple(sorted((u, (u + delta) % vertex_count)))
                    for u in range(vertex_count) for delta in (1, 2)})
    incident = [[] for _ in range(vertex_count)]
    for variable, (u, v) in enumerate(edges, 1):
        incident[u].append(variable)
        incident[v].append(variable)
    charges = [int(odd)] + [0] * (vertex_count - 1)
    clauses = []
    for u, support in enumerate(incident):
        if len(support) != 4:
            raise AssertionError("Graph is not 4-regular")
        for bits in product((0, 1), repeat=4):
            if sum(bits) % 2 != charges[u]:
                clauses.append(tuple(-v if bit else v for v, bit in zip(support, bits)))
    return normalize(clauses), edges, charges


def graph_xor_model(edges, charges):
    """Linear graph traversal/leaf reconstruction; None iff odd charge sum."""
    n = len(charges)
    if sum(charges) % 2:
        return None
    adjacency = [[] for _ in range(n)]
    for variable, (u, v) in enumerate(edges, 1):
        adjacency[u].append((v, variable))
        adjacency[v].append((u, variable))
    parent = {0: (-1, 0)}
    order = [0]
    for u in order:
        for v, variable in adjacency[u]:
            if v not in parent:
                parent[v] = (u, variable)
                order.append(v)
    if len(order) != n:
        raise ValueError("Connected graph required")
    remaining = list(charges)
    model = {variable: False for variable in range(1, len(edges) + 1)}
    for u in reversed(order[1:]):
        v, variable = parent[u]
        model[variable] = bool(remaining[u])
        remaining[v] ^= remaining[u]
    if remaining[0]:
        raise AssertionError("Unexpected residual root charge")
    return model
