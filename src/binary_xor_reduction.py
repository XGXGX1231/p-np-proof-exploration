"""A projection-preserving reduction from 3-CNF to 2-CNF plus ternary XOR.

This is a deterministic polynomial-time, linear-symbol-count reduction, not
a SAT algorithm.  It records why a bound of two on each clause's local affine
rank does not make the entire mixed satisfiability problem polynomial-time.
No novelty is claimed for this established satisfiability classification.

Equations use the same convention as xor_blocks.py:
    (tuple_of_positive_variable_identifiers, rhs_integer_0_or_1)

Variable identifiers may be sparse arbitrary positive integers.  Fresh IDs
start above every ID in the raw input, including discarded tautologies.
"""


def _prepare(clauses):
    """Normalize literals/tautologies/duplicates, without subsumption."""
    mentioned = set()
    normalized = set()
    try:
        iterator = iter(clauses)
    except TypeError as error:
        raise ValueError("The formula must be an iterable of clauses") from error
    for raw in iterator:
        try:
            raw = tuple(raw)
        except TypeError as error:
            raise ValueError("Each clause must be an iterable of literals") from error
        if any(type(literal) is not int or literal == 0 for literal in raw):
            raise ValueError("Literals must be nonzero integers; bool is not a literal")
        mentioned.update(abs(literal) for literal in raw)
        unique = frozenset(raw)
        if any(-literal in unique for literal in unique):
            continue
        if len(unique) > 3:
            raise ValueError("A non-tautological normalized clause has width greater than 3")
        normalized.add(tuple(sorted(unique, key=abs)))
    return tuple(sorted(normalized, key=lambda clause: (len(clause), clause))), mentioned


def _assemble(normalized, maximum_identifier):
    binary = []
    equations = []
    gadgets = []
    fresh = maximum_identifier + 1
    for clause in normalized:
        if len(clause) < 3:
            binary.append(clause)
            continue
        auxiliary = (fresh, fresh + 1, fresh + 2)
        fresh += 3
        binary.extend((literal, variable)
                      for literal, variable in zip(clause, auxiliary))
        equations.append((auxiliary, 0))
        gadgets.append((clause, auxiliary))
    return tuple(binary), tuple(equations), tuple(gadgets)


def encode_3cnf(clauses):
    """Return (binary_cnf, equations) with exact existential projection.

    Empty, unit, and binary clauses are preserved after local normalization.
    Each remaining three-literal clause gets three private variables u,v,t:
        (literal_1 OR u), (literal_2 OR v), (literal_3 OR t), u XOR v XOR t = 0.
    Duplicate literals/clauses are removed and tautologies are discarded.
    Nonzero integer literals are required, with bool explicitly rejected.
    A non-tautological clause wider than three after normalization is rejected.

    For every assignment of the original variables, the returned mixed formula
    has an auxiliary extension iff the original CNF is true on that assignment.
    Both output collections and their components are immutable tuples.
    """
    normalized, mentioned = _prepare(clauses)
    binary, equations, _ = _assemble(normalized, max(mentioned, default=0))
    return binary, equations


def extend_model(clauses, model):
    """Extend a complete original-variable bool model, or return None.

    This only checks and extends the supplied assignment.  It does not search
    for an original-variable assignment.  Every variable appearing in the raw
    input, including a discarded tautology, must have a bool value in model.
    Extra model keys are ignored, so they cannot collide with fresh IDs.
    """
    normalized, mentioned = _prepare(clauses)
    try:
        if any(variable not in model or type(model[variable]) is not bool
               for variable in mentioned):
            raise ValueError("Supply a bool value for every original variable")
    except TypeError as error:
        raise ValueError("The model must map original variable IDs to bool values") from error
    result = {variable: model[variable] for variable in mentioned}
    if not all(any(result[abs(literal)] == (literal > 0) for literal in clause)
               for clause in normalized):
        return None
    _, _, gadgets = _assemble(normalized, max(mentioned, default=0))
    for clause, auxiliary in gadgets:
        satisfied_index = next(index for index, literal in enumerate(clause)
                               if result[abs(literal)] == (literal > 0))
        # Two True values have even parity.  The only False auxiliary is
        # attached to a literal that is already true in the supplied model.
        result.update((variable, index != satisfied_index)
                      for index, variable in enumerate(auxiliary))
    return result
