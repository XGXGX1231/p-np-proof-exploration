"""Exact extraction of explicitly complete parity blocks from a CNF.

This is a polynomial-time recognizer for one syntactic structure, not a
general-purpose SAT algorithm.  Only the standard library is used.

For a fixed support of k variables there are 2**(k-1) falsifying patterns of
each parity.  A clause fixes exactly one such pattern.  Distinct clauses of
one parity therefore form the complete parity class iff their count has that
value.  We test the count by its bit length and never enumerate the missing
patterns.  An incomplete class remains in the residual CNF.

The conjunction of residual_cnf and equations is pointwise equivalent to the
input.  solve_xor decides equations only: if residual_cnf is nonempty, failure
of its one returned affine model to satisfy the residual does NOT imply UNSAT.
"""

from collections import defaultdict


def _positive_variable(variable):
    if type(variable) is not int or variable <= 0:
        raise ValueError("Variable identifiers must be positive integers")
    return variable


def extract_xor(clauses):
    """Return (residual_cnf, equations), using immutable deterministic tuples.

    Literals are nonzero integers.  Duplicate clauses/literals are removed;
    tautologies are discarded.  Empty clauses remain explicit.  Each equation
    is (support_tuple_of_positive_variable_ids, rhs_0_or_1).  Both incompatible
    equations are emitted when both parity classes on a support are complete.
    No subsumption or semantic inference is required for extraction.
    """
    groups = defaultdict(lambda: [set(), set()])
    has_empty = False
    for raw in clauses:
        raw = tuple(raw)
        if any(type(literal) is not int or literal == 0 for literal in raw):
            raise ValueError("Literals must be nonzero integers")
        unique = frozenset(raw)
        if not unique:
            has_empty = True
            continue
        if any(-literal in unique for literal in unique):
            continue
        clause = tuple(sorted(unique, key=abs))
        support = tuple(abs(literal) for literal in clause)
        forbidden_parity = sum(literal < 0 for literal in clause) % 2
        groups[support][forbidden_parity].add(clause)

    residual = [()] if has_empty else []
    equations = []
    for support, parity_groups in sorted(groups.items()):
        for forbidden_parity, patterns in enumerate(parity_groups):
            count = len(patterns)
            # count == 2**(len(support)-1), without constructing that number.
            complete = (count > 0 and (count & (count - 1)) == 0
                        and count.bit_length() == len(support))
            if complete:
                equations.append((support, 1 - forbidden_parity))
            else:
                residual.extend(patterns)
    residual.sort(key=lambda clause: (len(clause), clause))
    equations.sort()
    return tuple(residual), tuple(equations)


def solve_xor(equations):
    """Solve a GF(2) system; return a complete model, or None if inconsistent.

    Every variable mentioned in the input receives a bool value, including a
    variable that cancels by repetition in an equation.  Repeated variables
    are interpreted with ordinary XOR cancellation.  Free variables are set
    to False.  Empty-support equations have the expected constant semantics.
    This function makes no assertion about any accompanying residual CNF.

    Gaussian rows are Python integer bitsets.  Each inserted row undergoes at
    most n eliminations on n-bit data, so the arithmetic cost is polynomial
    in the explicit input size, including variable identifier bit lengths.
    """
    rows = []
    mentioned = set()
    for support, rhs in equations:
        support = tuple(_positive_variable(variable) for variable in support)
        if type(rhs) is not int or rhs not in (0, 1):
            raise ValueError("Right-hand sides must be 0 or 1 integers")
        mentioned.update(support)
        rows.append((support, rhs))
    variables = sorted(mentioned)
    index = {variable: position for position, variable in enumerate(variables)}
    basis = {}
    for support, rhs in rows:
        mask = 0
        for variable in support:
            mask ^= 1 << index[variable]
        while mask:
            pivot = mask.bit_length() - 1
            old = basis.get(pivot)
            if old is None:
                basis[pivot] = (mask, rhs)
                break
            mask ^= old[0]
            rhs ^= old[1]
        else:
            if rhs:
                return None

    solution = 0
    for pivot, (mask, rhs) in sorted(basis.items()):
        # The pivot is the highest bit; all lower pivots are already known.
        value = rhs ^ ((mask & solution).bit_count() & 1)
        if value:
            solution |= 1 << pivot
    return {variable: bool((solution >> position) & 1)
            for position, variable in enumerate(variables)}
