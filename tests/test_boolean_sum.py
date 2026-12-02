"""Independent small Boolean-sum checks for the deficiency evaluator."""

from itertools import product
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from boolean_sum import GF2Extension, boolean_sum


def oracle_mul(left, right, modulus):
    value = 0
    for i in range(right.bit_length()):
        if right & (1 << i):
            value ^= left << i
    while value.bit_length() >= modulus.bit_length():
        value ^= modulus << (value.bit_length() - modulus.bit_length())
    return value


def direct_sum(forms, dimension, field):
    result = 0
    for assignment in product((0, 1), repeat=dimension):
        value = 1
        for form in forms:
            linear = form[0]
            for bit, coefficient in zip(assignment, form[1:]):
                if bit:
                    linear ^= coefficient
            value = oracle_mul(value, linear, field.modulus)
        result ^= value
    return result


class TestGF2Extension(unittest.TestCase):
    def test_multiplication_inverse_and_frobenius(self):
        for bits in range(1, 7):
            field = GF2Extension(bits)
            for a in range(field.q):
                self.assertEqual(field.pow(a, field.q), a)
                self.assertEqual(field.pow(a, 0), 1)
                if a:
                    self.assertEqual(field.mul(a, field.inv(a)), 1)
                for b in range(field.q):
                    self.assertEqual(field.mul(a, b), oracle_mul(a, b, field.modulus))

    def test_field_distributivity_exhaustively(self):
        field = GF2Extension(4, 0b10011)
        for a, b, c in product(range(16), repeat=3):
            self.assertEqual(field.mul(a, b ^ c), field.mul(a, b) ^ field.mul(a, c))

    def test_invalid_field_and_elements(self):
        for bits in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                GF2Extension(bits)
        for polynomial in (0, 1, 0b10101, 0b111):
            with self.assertRaises(ValueError):
                GF2Extension(4, polynomial)
        field = GF2Extension(4)
        for value in (-1, 16, True, 1.5):
            with self.assertRaises(ValueError):
                field.mul(value, 1)
            with self.assertRaises(ValueError):
                field.mul(1, value)
            with self.assertRaises(ValueError):
                field.inv(value)
        with self.assertRaises(ZeroDivisionError):
            field.inv(0)
        for exponent in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                field.pow(1, exponent)


class TestBooleanSum(unittest.TestCase):
    def test_empty_dimension_and_insufficient_factor_degree(self):
        field = GF2Extension(4)
        self.assertEqual(boolean_sum((), 0, field), 1)
        self.assertEqual(boolean_sum(((2,), (3,), (4,)), 0, field),
                         oracle_mul(oracle_mul(2, 3, field.modulus), 4, field.modulus))
        self.assertEqual(boolean_sum((), 3, field), 0)
        self.assertEqual(boolean_sum(((1, 2, 3, 4),), 3, field), 0)

    def test_exhaustive_one_variable_binary_coefficients(self):
        field = GF2Extension(4)
        possibilities = tuple(product((0, 1), repeat=2))
        checked = 0
        for count in range(5):
            for forms in product(possibilities, repeat=count):
                self.assertEqual(boolean_sum(forms, 1, field), direct_sum(forms, 1, field))
                checked += 1
        self.assertEqual(checked, 341)

    def test_exhaustive_two_variables_two_factors(self):
        field = GF2Extension(4)
        possibilities = tuple(product((0, 1), repeat=3))
        for forms in product(possibilities, repeat=2):
            self.assertEqual(boolean_sum(forms, 2, field), direct_sum(forms, 2, field))

    def test_seeded_extension_field_matrices(self):
        rng = random.Random(26110031)
        for case in range(160):
            field = GF2Extension(4 if case % 2 else 6)
            dimension = rng.randrange(5)
            k = rng.randrange(4)
            m = dimension + k
            forms = tuple(tuple(rng.randrange(field.q) for _ in range(dimension + 1))
                          for _ in range(m))
            if case % 4 == 0 and dimension >= 2:
                normal = [rng.randrange(field.q) for _ in range(dimension)]
                singular = []
                for form in forms:
                    scalar = rng.randrange(field.q)
                    singular.append((form[0],) + tuple(field.mul(scalar, a) for a in normal))
                forms = tuple(singular)
            self.assertEqual(boolean_sum(forms, dimension, field),
                             direct_sum(forms, dimension, field), (case, forms))

    def test_singular_numeric_rank_can_have_nonzero_sum(self):
        field = GF2Extension(4, 0b10011)
        alpha = 2
        forms = ((0, 1, alpha),) * 3
        expected = alpha ^ oracle_mul(alpha, alpha, field.modulus)
        self.assertNotEqual(expected, 0)
        stats = {}
        self.assertEqual(boolean_sum(forms, 2, field, stats), expected)
        self.assertEqual(stats["singular_calls"], 1)
        self.assertEqual(stats["regular_calls"], 4)
        self.assertEqual(stats["subset_visits"], 8)
        self.assertEqual(stats["max_parameter"], 1)

    def test_ordinary_series_keeps_u_squared_and_cubed(self):
        # Reducing u**2 to zero would make the k=2 top coefficient disappear.
        field = GF2Extension(1)
        for count in (3, 4):
            stats = {}
            forms = ((0, 1),) * count
            self.assertEqual(boolean_sum(forms, 1, field, stats), 1)
            self.assertEqual(stats["subset_visits"], 1 << (count - 1))
            self.assertEqual(stats["max_series_length"], count)

    def test_stats_accumulate_and_generators_work(self):
        field = GF2Extension(4)
        stats = {}
        self.assertEqual(boolean_sum((iter(row) for row in ((1, 1), (0, 1))), 1, field, stats), 0)
        self.assertEqual(boolean_sum(((0, 1),), 1, field, stats), 1)
        self.assertEqual(stats["numeric_calls"], 2)
        self.assertEqual(stats["regular_calls"], 2)
        self.assertEqual(stats["subset_visits"], 3)
        self.assertEqual(stats["max_parameter"], 1)

    def test_invalid_inputs_and_small_interpolation_field(self):
        field = GF2Extension(4)
        for dimension in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                boolean_sum((), dimension, field)
        with self.assertRaises(ValueError):
            boolean_sum((), 0, object())
        for forms in (((0,),), ((0, 16),), ((0, True),)):
            with self.assertRaises(ValueError):
                boolean_sum(forms, 1, field)
        with self.assertRaises(ValueError):
            boolean_sum(((0, 1),), 1, field, [])
        with self.assertRaises(ValueError):
            boolean_sum(((1, 0), (1, 0)), 1, GF2Extension(1))


if __name__ == "__main__":
    unittest.main()
