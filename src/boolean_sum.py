"""Exact characteristic-two weighted Boolean sums in deficiency time.

For m affine factors in r Boolean variables, k=m-r is the exponential
parameter. This module evaluates the sum by visiting 2**k specializations
one at a time, retaining only truncated univariate series and matrices.
It never substitutes a 2**r assignment enumeration as a fallback.

The identities implemented here are audited from the November 2026
preprint on affine-clause satisfiability by maximum rank deficiency.
This is a numerical algebra primitive, not a proof that P equals NP.
"""


def _poly_mod(value, modulus):
    degree = modulus.bit_length() - 1
    while value and value.bit_length() - 1 >= degree:
        value ^= modulus << (value.bit_length() - 1 - degree)
    return value


def _poly_product(left, right):
    result = 0
    while right:
        if right & 1:
            result ^= left
        left <<= 1
        right >>= 1
    return result


def _poly_gcd(left, right):
    while right:
        left, right = right, _poly_mod(left, right)
    return left


def _irreducible(modulus, degree):
    if modulus.bit_length() - 1 != degree:
        return False
    x = _poly_mod(2, modulus)
    power = x
    for i in range(1, degree + 1):
        power = _poly_mod(_poly_product(power, power), modulus)
        if i <= degree // 2 and _poly_gcd(power ^ x, modulus) != 1:
            return False
    return power == x


_MODULI = {}


class GF2Extension:
    """Polynomial-basis GF(2**bits), represented by integers.

    Without a supplied modulus, deterministic monic-polynomial enumeration
    and a Rabin-style Frobenius/GCD check find one. Construction is polynomial
    in q=2**bits, not asserted polynomial in bits alone. In the SAT application
    q is chosen O(m), so this cost is polynomial in the explicit input length.
    """

    def __init__(self, bits, modulus=None):
        if type(bits) is not int or bits < 1:
            raise ValueError("Field degree must be a positive integer")
        self.bits = bits
        self.q = 1 << bits
        if modulus is None:
            modulus = _MODULI.get(bits)
            if modulus is None:
                for candidate in range(self.q | 1, self.q << 1, 2):
                    if _irreducible(candidate, bits):
                        modulus = candidate
                        _MODULI[bits] = modulus
                        break
        if (type(modulus) is not int or modulus < 2
                or not _irreducible(modulus, bits)):
            raise ValueError("Modulus must be a monic irreducible binary polynomial of the field degree")
        self.modulus = modulus

    def _element(self, value):
        if type(value) is not int or not 0 <= value < self.q:
            raise ValueError("Field elements must be integer representatives from 0 through q-1")

    def mul(self, left, right):
        self._element(left)
        self._element(right)
        result = 0
        while right:
            if right & 1:
                result ^= left
            right >>= 1
            left <<= 1
            if left & self.q:
                left ^= self.modulus
        return result

    def pow(self, value, exponent):
        self._element(value)
        if type(exponent) is not int or exponent < 0:
            raise ValueError("Exponent must be a nonnegative integer")
        result = 1
        while exponent:
            if exponent & 1:
                result = self.mul(result, value)
            exponent >>= 1
            if exponent:
                value = self.mul(value, value)
        return result

    def inv(self, value):
        self._element(value)
        if not value:
            raise ZeroDivisionError("Zero has no multiplicative inverse")
        # Binary polynomial extended Euclid; irreducibility guarantees gcd 1.
        left, right = value, self.modulus
        a, b = 1, 0
        while left != 1:
            shift = left.bit_length() - right.bit_length()
            if shift < 0:
                left, right = right, left
                a, b = b, a
                shift = -shift
            left ^= right << shift
            a ^= b << shift
        return _poly_mod(a, self.modulus)


class _Series:
    """Fixed-length K[u]/(u**length), with immutable coefficient tuples."""

    def __init__(self, field, length):
        self.field = field
        self.length = length
        self.zero = (0,) * length
        self.one = (1,) + (0,) * (length - 1)

    def const(self, scalar):
        return (scalar,) + (0,) * (self.length - 1)

    def add(self, left, right):
        return tuple(a ^ b for a, b in zip(left, right))

    def scale(self, value, scalar):
        if not scalar:
            return self.zero
        if scalar == 1:
            return value
        return tuple(self.field.mul(coefficient, scalar) if coefficient else 0
                     for coefficient in value)

    def mul(self, left, right):
        result = [0] * self.length
        for i, a in enumerate(left):
            if a:
                for j in range(self.length - i):
                    if right[j]:
                        result[i + j] ^= self.field.mul(a, right[j])
        return tuple(result)

    def inverse(self, value):
        if not value[0]:
            raise ZeroDivisionError("A series is a unit only when its constant coefficient is nonzero")
        inverse_constant = self.field.inv(value[0])
        result = [inverse_constant] + [0] * (self.length - 1)
        for degree in range(1, self.length):
            coefficient = 0
            for j in range(1, degree + 1):
                if value[j] and result[degree - j]:
                    coefficient ^= self.field.mul(value[j], result[degree - j])
            result[degree] = self.field.mul(inverse_constant, coefficient)
        return tuple(result)

    def one_plus_scaled(self, value, scalar):
        result = self.scale(value, scalar)
        return (result[0] ^ 1,) + result[1:]


def _matrix_inverse(matrix, field):
    n = len(matrix)
    augmented = [list(row) + [int(i == j) for j in range(n)]
                 for i, row in enumerate(matrix)]
    for column in range(n):
        pivot = next((i for i in range(column, n) if augmented[i][column]), None)
        if pivot is None:
            return None
        augmented[column], augmented[pivot] = augmented[pivot], augmented[column]
        inverse = field.inv(augmented[column][column])
        augmented[column] = [field.mul(value, inverse) for value in augmented[column]]
        for i in range(n):
            if i == column or not augmented[i][column]:
                continue
            factor = augmented[i][column]
            augmented[i] = [a ^ field.mul(factor, b)
                            for a, b in zip(augmented[i], augmented[column])]
    return tuple(tuple(row[n:]) for row in augmented)


def _independent_rows(forms, dimension, field):
    basis = {}
    selected = []
    for index, form in enumerate(forms):
        row = list(form[1:])
        for pivot in range(dimension):
            if not row[pivot]:
                continue
            old = basis.get(pivot)
            if old is None:
                inverse = field.inv(row[pivot])
                basis[pivot] = tuple(field.mul(value, inverse) for value in row)
                selected.append(index)
                break
            factor = row[pivot]
            row = [a ^ field.mul(factor, b) for a, b in zip(row, old)]
        if len(selected) == dimension:
            return tuple(selected)
    return None


def _series_determinant(matrix, series):
    n = len(matrix)
    work = [list(row) for row in matrix]
    determinant = series.one
    for column in range(n):
        pivot = next((i for i in range(column, n) if work[i][column][0]), None)
        if pivot is None:
            raise AssertionError("The determinant's constant matrix should remain invertible")
        work[column], work[pivot] = work[pivot], work[column]
        diagonal = work[column][column]
        determinant = series.mul(determinant, diagonal)
        inverse = series.inverse(diagonal)
        for i in range(column + 1, n):
            if work[i][column] == series.zero:
                continue
            factor = series.mul(work[i][column], inverse)
            for j in range(column, n):
                work[i][j] = series.add(work[i][j], series.mul(factor, work[column][j]))
    return determinant


def _regular_sum(forms, dimension, field, order, stats, inverse=None):
    selected = set(order)
    forms = tuple(forms[i] for i in order) + tuple(
        form for i, form in enumerate(forms) if i not in selected)
    m, r = len(forms), dimension
    k = m - r
    if inverse is None:
        inverse = _matrix_inverse(
            tuple(tuple(forms[i][j + 1] for i in range(r)) for j in range(r)), field)
    if inverse is None:
        raise AssertionError("Selected pivot rows were not independent")
    stats["regular_calls"] += 1
    stats["max_series_length"] = max(stats["max_series_length"], k + 1)
    series = _Series(field, k + 1)
    u = ((0, 1) + (0,) * (k - 1)) if k else series.zero
    result = 0
    for subset in range(1 << k):
        stats["subset_visits"] += 1
        tails = [u if subset & (1 << j) else series.zero for j in range(k)]
        section = [series.zero for _ in range(r)]
        # Solve in ORDINARY truncated power series, before any square-zero
        # reduction. In particular u**2 must survive when k >= 2.
        for degree in range(1, k + 1):
            z = section + tails
            residual = []
            for j in range(r):
                product_value = series.one
                for i, form in enumerate(forms):
                    product_value = series.mul(
                        product_value, series.one_plus_scaled(z[i], form[j + 1]))
                residual.append(product_value[degree])
            for i in range(r):
                correction = 0
                for j in range(r):
                    if inverse[i][j] and residual[j]:
                        correction ^= field.mul(inverse[i][j], residual[j])
                updated = list(section[i])
                updated[degree] ^= correction
                section[i] = tuple(updated)
        z = section + tails
        constant_product = series.one
        for i, form in enumerate(forms):
            constant_product = series.mul(
                constant_product, series.one_plus_scaled(z[i], form[0]))
        # This chosen ordinary-series lift comes from the square-zero identity.
        # It is intentionally NOT the ordinary derivative of P at section.
        jacobian = []
        for j in range(r):
            row = []
            for i in range(r):
                coefficient = forms[i][j + 1]
                value = series.scale(section[i], field.mul(coefficient, coefficient))
                row.append(series.add(series.const(coefficient), value))
            jacobian.append(row)
        lifted = series.mul(constant_product, _series_determinant(jacobian, series))
        result ^= lifted[k]
    return result


def _interpolate_zero(points, field):
    result = 0
    for i, (at, value) in enumerate(points):
        if not value:
            continue
        numerator, denominator = 1, 1
        for j, (other, _) in enumerate(points):
            if i == j:
                continue
            numerator = field.mul(numerator, other)
            denominator = field.mul(denominator, at ^ other)
        result ^= field.mul(value, field.mul(numerator, field.inv(denominator)))
    return result


def boolean_sum(forms, dimension, field, stats=None):
    """Return sum_{y in {0,1}**r} product_i form_i(y), exactly in field.

    Each form is (constant, coefficient_1, ..., coefficient_r), with integer
    representatives in the supplied GF2Extension. Numeric coefficient rank is
    never substituted for the fixed Boolean dimension r in k=m-r.

    Singular weights use polynomial interpolation from m+1 good perturbations.
    If the field is too small to provide those points, ValueError is raised;
    no hidden Boolean assignment enumeration is used. A field with
    q >= 4*(m+1) is more than sufficient. With q=O(m), time is
    2**max(0,m-r) * poly(m,r,log(q)) and storage is polynomial in those inputs.
    """
    if type(dimension) is not int or dimension < 0:
        raise ValueError("Boolean dimension must be a nonnegative integer")
    if not isinstance(field, GF2Extension):
        raise ValueError("Supply a GF2Extension field")
    forms = tuple(tuple(form) for form in forms)
    for form in forms:
        if len(form) != dimension + 1:
            raise ValueError("Every form must have one constant and r coefficients")
        for value in form:
            field._element(value)
    if stats is None:
        stats = {}
    if not isinstance(stats, dict):
        raise ValueError("Statistics must be a mutable dictionary")
    for key in ("numeric_calls", "regular_calls", "subset_visits", "singular_calls",
                "max_series_length", "max_parameter"):
        stats.setdefault(key, 0)
    stats["numeric_calls"] += 1
    m, r = len(forms), dimension
    stats["max_parameter"] = max(stats["max_parameter"], max(0, m - r))
    if r == 0:
        result = 1
        for form in forms:
            result = field.mul(result, form[0])
        return result
    if m < r:
        # A degree-m polynomial cannot contain every one of r coordinates.
        return 0
    order = _independent_rows(forms, r, field)
    if order is not None:
        return _regular_sum(forms, r, field, order, stats)
    stats["singular_calls"] += 1
    if field.q < m + 1:
        raise ValueError("Field too small for m+1 interpolation points")
    points = []
    for parameter in range(field.q):
        moved = [list(form) for form in forms]
        for i in range(r):
            moved[i][i + 1] ^= parameter
        moved = tuple(tuple(form) for form in moved)
        inverse = _matrix_inverse(
            tuple(tuple(moved[i][j + 1] for i in range(r)) for j in range(r)), field)
        if inverse is None:
            continue
        value = _regular_sum(moved, r, field, tuple(range(r)), stats, inverse)
        points.append((parameter, value))
        if len(points) == m + 1:
            return _interpolate_zero(points, field)
    raise ValueError("Field has too few nonsingular interpolation points")
