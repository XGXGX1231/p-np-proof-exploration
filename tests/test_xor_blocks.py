"""Independent truth-table checks for parity extraction and Gaussian solving."""

import itertools
from pathlib import Path
import random
import sys
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from xor_blocks import extract_xor, solve_xor
from sat_lab import cycle4_tseitin


def assignments(variables):
    variables = tuple(variables)
    for bits in itertools.product((False, True), repeat=len(variables)):
        yield dict(zip(variables, bits))


def cnf_value(clauses, model):
    return all(any(model.get(abs(literal), False) == (literal > 0)
                   for literal in clause) for clause in clauses)


def xor_value(equations, model):
    return all(sum(model.get(variable, False) for variable in support) % 2 == rhs
               for support, rhs in equations)


def parity_clauses(support, rhs):
    return tuple(tuple(-variable if bit else variable
                       for variable, bit in zip(support, bits))
                 for bits in itertools.product((0, 1), repeat=len(support))
                 if sum(bits) % 2 != rhs)


class TestExtraction(unittest.TestCase):
    def assert_equivalent(self, clauses):
        residual, equations = extract_xor(clauses)
        variables = sorted({abs(literal) for clause in clauses for literal in clause})
        for model in assignments(variables):
            self.assertEqual(cnf_value(clauses, model),
                             cnf_value(residual, model) and xor_value(equations, model),
                             (clauses, residual, equations, model))
        return residual, equations

    def test_all_two_variable_formulas(self):
        universe = tuple(tuple(variable * sign
                               for variable, sign in enumerate(signs, 1) if sign)
                         for signs in itertools.product((0, 1, -1), repeat=2))
        for mask in range(1 << len(universe)):
            clauses = tuple(clause for position, clause in enumerate(universe)
                            if (mask >> position) & 1)
            self.assert_equivalent(clauses)

    def test_all_pattern_subsets_up_to_three_variables(self):
        for k in range(1, 4):
            support = tuple(range(1, k + 1))
            universe = parity_clauses(support, 0) + parity_clauses(support, 1)
            for mask in range(1 << len(universe)):
                clauses = tuple(clause for position, clause in enumerate(universe)
                                if (mask >> position) & 1)
                self.assert_equivalent(clauses)

    def test_complete_incomplete_and_contradictory_classes(self):
        support = (2, 7, 19, 101)
        for rhs in (0, 1):
            block = parity_clauses(support, rhs)
            residual, equations = self.assert_equivalent(block)
            self.assertEqual(residual, ())
            self.assertEqual(equations, ((support, rhs),))
            residual, equations = self.assert_equivalent(block[:-1])
            self.assertEqual(len(residual), 7)
            self.assertEqual(equations, ())
        residual, equations = self.assert_equivalent(
            parity_clauses(support, 0) + parity_clauses(support, 1))
        self.assertEqual(residual, ())
        self.assertEqual(equations, ((support, 0), (support, 1)))
        self.assertIsNone(solve_xor(equations))

    def test_normalization_constants_and_generator_input(self):
        clauses = [(1, 1), (1,), (2, -2), (-3, -3)]
        residual, equations = self.assert_equivalent(clauses)
        self.assertEqual((residual, equations),
                         ((), (((1,), 1), ((3,), 0))))
        self.assertEqual(extract_xor(iter(map(iter, clauses))), (residual, equations))
        self.assertEqual(extract_xor([]), ((), ()))
        residual, equations = self.assert_equivalent([(), (1,), ()])
        self.assertEqual(residual, ((),))
        self.assertEqual(equations, (((1,), 1),))

    def test_random_pointwise_equivalence(self):
        rng = random.Random(20261202)
        for _ in range(1000):
            n = rng.randint(1, 6)
            clauses = []
            for _ in range(rng.randint(0, 14)):
                clauses.append(tuple(rng.choice((-1, 1)) * rng.randint(1, n)
                                     for _ in range(rng.randint(0, 7))))
            if rng.random() < 0.7:
                support = tuple(sorted(rng.sample(range(1, n + 1),
                                                  rng.randint(1, min(5, n)))))
                clauses.extend(parity_clauses(support, rng.randrange(2)))
            rng.shuffle(clauses)
            self.assert_equivalent(clauses)

    def test_large_support_does_not_enumerate_missing_patterns(self):
        clause = tuple(range(1, 5001))
        self.assertEqual(extract_xor([clause]), ((clause,), ()))

    def test_bad_literals(self):
        for literal in (0, True, 1.5, "1"):
            with self.assertRaises(ValueError):
                extract_xor([(literal,)])

    def test_one_affine_model_cannot_decide_mixed_cnf(self):
        clauses = parity_clauses((1, 2), 0) + ((1, 2, 3),)
        residual, equations = self.assert_equivalent(clauses)
        self.assertTrue(residual)
        first_affine_model = solve_xor(equations)
        self.assertIsNotNone(first_affine_model)
        self.assertFalse(cnf_value(residual, first_affine_model))
        another_model = {1: True, 2: True, 3: False}
        self.assertTrue(xor_value(equations, another_model))
        self.assertTrue(cnf_value(clauses, another_model))


class TestGaussian(unittest.TestCase):
    def assert_matches_brute_force(self, equations):
        variables = sorted({variable for support, _ in equations for variable in support})
        expected = next((model for model in assignments(variables)
                         if xor_value(equations, model)), None)
        actual = solve_xor(equations)
        self.assertEqual(actual is None, expected is None, equations)
        if actual is not None:
            self.assertEqual(set(actual), set(variables))
            self.assertTrue(xor_value(equations, actual), (equations, actual))
            self.assertTrue(all(type(value) is bool for value in actual.values()))
        return actual

    def test_all_two_variable_systems(self):
        universe = tuple((support, rhs)
                         for support in ((), (1,), (2,), (1, 2))
                         for rhs in (0, 1))
        for mask in range(1 << len(universe)):
            equations = tuple(row for position, row in enumerate(universe)
                              if (mask >> position) & 1)
            self.assert_matches_brute_force(equations)

    def test_random_systems(self):
        rng = random.Random(240207)
        for _ in range(1000):
            n = rng.randint(0, 7)
            equations = tuple((tuple(variable for variable in range(1, n + 1)
                                     if rng.randrange(2)), rng.randrange(2))
                              for _ in range(rng.randint(0, 12)))
            self.assert_matches_brute_force(equations)

    def test_repetitions_empty_rows_and_gapped_ids(self):
        self.assertEqual(self.assert_matches_brute_force([]), {})
        self.assertEqual(self.assert_matches_brute_force([((4, 4), 0)]), {4: False})
        self.assertIsNone(self.assert_matches_brute_force([((4, 4), 1)]))
        self.assert_matches_brute_force([((3, 12, 105), 1), ((12, 105), 1)])
        self.assertEqual(solve_xor(iter([((3, 12), 1)])), {3: False, 12: True})

    def test_input_validation(self):
        for variable in (0, -1, True, 1.0):
            with self.assertRaises(ValueError):
                solve_xor([((variable,), 0)])
        for rhs in (-1, 2, True, 0.0):
            with self.assertRaises(ValueError):
                solve_xor([((1,), rhs)])

    def test_cycle_four_regular_tseitin_cores(self):
        for vertex_count in range(5, 13):
            for odd in (False, True):
                clauses, edges, charges = cycle4_tseitin(vertex_count, odd=odd)
                residual, equations = extract_xor(clauses)
                self.assertEqual(residual, ())
                self.assertEqual(len(equations), vertex_count)
                self.assertEqual(len(clauses), 8 * vertex_count)
                self.assertEqual(len(edges), 2 * vertex_count)
                model = solve_xor(equations)
                self.assertEqual(model is None, odd)
                if model is not None:
                    self.assertEqual(len(model), len(edges))
                    self.assertTrue(cnf_value(clauses, model))
                    self.assertTrue(xor_value(equations, model))


if __name__ == "__main__":
    unittest.main()
