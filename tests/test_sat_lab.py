"""Independent finite checks for the exact SAT exploration laboratory.

The brute-force oracle below deliberately does not call the implementation's
normalizer, evaluator, eliminator, or solver.  Passing these checks is evidence
against implementation errors, not a proof of a polynomial running-time bound.
Run from the project root with: python -m unittest discover -s tests -v
"""

from __future__ import annotations

import itertools
from pathlib import Path
import random
import sys
import unittest


PROJECT_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT_ROOT / "src"))

from sat_lab import eliminate, eval_cnf, is_blocked, normalize, solve


def assignments(variables):
    variables = tuple(variables)
    for bits in itertools.product((False, True), repeat=len(variables)):
        yield dict(zip(variables, bits))


def oracle_eval(clauses, model):
    return all(
        any(model.get(abs(literal), False) == (literal > 0)
            for literal in clause)
        for clause in clauses
    )


def oracle_exists(clauses, quantified, fixed=None):
    fixed = {} if fixed is None else dict(fixed)
    return any(oracle_eval(clauses, fixed | extension)
               for extension in assignments(quantified))


def clause_universe(variable_count, include_empty=True):
    """All 3**n clauses with no repetition or complementary literals."""
    clauses = []
    for signs in itertools.product((0, 1, -1), repeat=variable_count):
        clause = tuple(index * sign for index, sign in enumerate(signs, 1)
                       if sign)
        if clause or include_empty:
            clauses.append(clause)
    return tuple(clauses)


def all_two_variable_formulas():
    clauses = clause_universe(2)
    assert len(clauses) == 9
    for mask in range(1 << len(clauses)):
        yield tuple(clause for index, clause in enumerate(clauses)
                    if mask & (1 << index))


def oracle_blocked(clauses, clause, pivot):
    """The pivot is a signed literal, not just its variable number."""
    if pivot not in clause:
        return False
    left = set(clause) - {pivot}
    for other in clauses:
        if -pivot not in other:
            continue
        resolvent = left | (set(other) - {-pivot})
        if not any(-literal in resolvent for literal in resolvent):
            return False
    return True


class SatLabTests(unittest.TestCase):
    def assert_solver_matches_oracle(self, clauses):
        original = tuple(tuple(clause) for clause in clauses)
        variables = sorted({abs(literal) for clause in original
                            for literal in clause})
        expected = oracle_exists(original, variables)
        result = solve(original)
        self.assertIsInstance(result, dict)
        self.assertIsInstance(result["sat"], bool)
        self.assertEqual(result["sat"], expected,
                         msg=f"Wrong SAT decision for {original!r}")
        self.assertIsInstance(result["stats"], dict)
        if expected:
            model = result["model"]
            self.assertIsInstance(model, dict)
            self.assertTrue(set(variables) <= set(model),
                            msg=f"Incomplete original-variable model: {original!r}")
            self.assertTrue(all(isinstance(model[var], bool)
                                for var in variables))
            self.assertTrue(oracle_eval(original, model),
                            msg=f"Invalid reconstructed model: {original!r}, {model!r}")
            self.assertTrue(eval_cnf(original, model))
        else:
            self.assertIsNone(result["model"])

    def test_empty_formula_empty_clause_and_evaluator_defaults(self):
        self.assert_solver_matches_oracle(())
        self.assert_solver_matches_oracle(((),))
        self.assert_solver_matches_oracle(((1,), (), (-1,)))
        self.assertTrue(eval_cnf((), {}))
        self.assertFalse(eval_cnf(((),), {}))
        self.assertFalse(eval_cnf(((1,),), {}))
        self.assertTrue(eval_cnf(((-1,),), {}))

    def test_normalize_duplicates_tautologies_subsumption(self):
        original = ((1, 1, 2), (1,), (2, -2), (1, 1), (-3, 2, 2))
        actual = normalize(original)
        self.assertIsInstance(actual, tuple)
        self.assertTrue(all(isinstance(clause, tuple) for clause in actual))
        self.assertEqual({frozenset(clause) for clause in actual},
                         {frozenset((1,)), frozenset((-3, 2))})
        self.assertEqual(normalize(actual), actual)
        self.assertEqual(normalize(((1, -1), (-2, 2))), ())
        self.assertEqual(normalize(((), (1,), (-1,))), ((),))
        for model in assignments((1, 2, 3)):
            self.assertEqual(oracle_eval(original, model),
                             oracle_eval(actual, model))

    def test_all_512_two_variable_formulas(self):
        count = 0
        for clauses in all_two_variable_formulas():
            count += 1
            self.assert_solver_matches_oracle(clauses)
            normalized = normalize(clauses)
            for model in assignments((1, 2)):
                self.assertEqual(oracle_eval(clauses, model),
                                 oracle_eval(normalized, model),
                                 msg=f"Normalization changed {clauses!r}")
                self.assertEqual(eval_cnf(clauses, model),
                                 oracle_eval(clauses, model))
        self.assertEqual(count, 512)

    def test_all_2952_three_variable_formulas_with_at_most_three_clauses(self):
        universe = clause_universe(3, include_empty=False)
        self.assertEqual(len(universe), 26)
        count = 0
        for clause_count in range(4):
            for clauses in itertools.combinations(universe, clause_count):
                count += 1
                self.assert_solver_matches_oracle(clauses)
        self.assertEqual(count, 2952)

    def test_elimination_preserves_every_free_assignment_exhaustively(self):
        count = 0
        for clauses in all_two_variable_formulas():
            for variable in (1, 2):
                remaining = tuple(var for var in (1, 2) if var != variable)
                projected = eliminate(normalize(clauses), variable)
                self.assertFalse(any(abs(literal) == variable
                                     for clause in projected for literal in clause))
                for fixed in assignments(remaining):
                    count += 1
                    self.assertEqual(oracle_eval(projected, fixed),
                                     oracle_exists(clauses, (variable,), fixed),
                                     msg=f"Wrong projection: {clauses!r}, x={variable}, {fixed!r}")
        self.assertEqual(count, 2048)

    def test_elimination_positive_negative_absent_and_contradictory_sides(self):
        for clauses in (
            ((1, 2), (1, -2), (-3,)),
            ((-1, 2), (-1, -2), (-3,)),
        ):
            actual = eliminate(normalize(clauses), 1)
            self.assertEqual({frozenset(clause) for clause in actual},
                             {frozenset((-3,))})
        self.assertEqual(eliminate(normalize(((2,),)), 1), normalize(((2,),)))
        self.assertEqual(eliminate(normalize(((1,), (-1,))), 1), ((),))

    def test_blocked_clause_projection_for_every_free_assignment(self):
        checked = 0
        for raw in all_two_variable_formulas():
            clauses = normalize(raw)
            for clause in clauses:
                for pivot in clause:
                    expected = oracle_blocked(clauses, clause, pivot)
                    self.assertEqual(is_blocked(clauses, clause, pivot), expected,
                                     msg=f"Wrong blocked test: {clauses!r}, {clause!r}, {pivot}")
                    if not expected:
                        continue
                    reduced = tuple(other for other in clauses if other != clause)
                    variable = abs(pivot)
                    free = tuple(var for var in (1, 2) if var != variable)
                    for fixed in assignments(free):
                        checked += 1
                        self.assertEqual(oracle_exists(clauses, (variable,), fixed),
                                         oracle_exists(reduced, (variable,), fixed),
                                         msg=f"BCE projection failed: {clauses!r}, {pivot}, {fixed!r}")
        self.assertGreater(checked, 0)

    def test_blocked_on_free_variable_is_not_projection_preserving(self):
        # C=(x OR y) is blocked on x.  If x stays free and only y is
        # quantified, deleting C changes the projection from x to True.
        clause = (1, 2)
        original = normalize((clause, (-2,)))
        self.assertTrue(is_blocked(original, clause, 1))
        reduced = normalize(((-2,),))
        self.assertFalse(oracle_exists(original, (2,), {1: False}))
        self.assertTrue(oracle_exists(reduced, (2,), {1: False}))
        self.assertEqual(oracle_exists(original, (1, 2)),
                         oracle_exists(reduced, (1, 2)))

    def test_one_sided_single_occurrence_can_increase_literal_count(self):
        original = normalize(tuple((1, index) for index in (2, 3, 4, 5))
                             + ((-1, 6, 7),))
        projected = eliminate(original, 1)
        self.assertEqual(sum(map(len, original)), 11)
        self.assertEqual(sum(map(len, projected)), 12)
        self.assertEqual(len(original), 5)
        self.assertEqual(len(projected), 4)
        self.assertEqual({frozenset(clause) for clause in projected},
                         {frozenset((index, 6, 7)) for index in (2, 3, 4, 5)})
        for fixed in assignments((2, 3, 4, 5, 6, 7)):
            self.assertEqual(oracle_eval(projected, fixed),
                             oracle_exists(original, (1,), fixed))
        self.assert_solver_matches_oracle(original)

    def test_seeded_random_formulas_and_reconstructed_witnesses(self):
        rng = random.Random(20261202)
        for _ in range(700):
            variable_count = rng.randint(1, 6)
            clauses = []
            for _ in range(rng.randint(0, 13)):
                clause = tuple(rng.choice((-1, 1)) * rng.randint(1, variable_count)
                               for _ in range(rng.randint(0, 5)))
                clauses.append(clause)
            self.assert_solver_matches_oracle(clauses)

    def test_seeded_three_variable_elimination_and_bce_projection(self):
        rng = random.Random(7331)
        universe = clause_universe(3, include_empty=False)
        blocked_checks = 0
        for _ in range(250):
            clauses = normalize(rng.sample(universe, rng.randint(0, 10)))
            for variable in (1, 2, 3):
                projected = eliminate(clauses, variable)
                free = tuple(var for var in (1, 2, 3) if var != variable)
                for fixed in assignments(free):
                    self.assertEqual(oracle_eval(projected, fixed),
                                     oracle_exists(clauses, (variable,), fixed))
            for clause in clauses:
                for pivot in clause:
                    expected = oracle_blocked(clauses, clause, pivot)
                    self.assertEqual(is_blocked(clauses, clause, pivot), expected)
                    if not expected:
                        continue
                    reduced = tuple(other for other in clauses if other != clause)
                    free = tuple(var for var in (1, 2, 3) if var != abs(pivot))
                    for fixed in assignments(free):
                        blocked_checks += 1
                        self.assertEqual(oracle_exists(clauses, (abs(pivot),), fixed),
                                         oracle_exists(reduced, (abs(pivot),), fixed))
        self.assertGreater(blocked_checks, 0)

    def test_pigeonhole_three_pigeons_two_holes_is_unsatisfiable(self):
        def variable(pigeon, hole):
            return 1 + 2 * pigeon + hole

        clauses = [tuple(variable(pigeon, hole) for hole in range(2))
                   for pigeon in range(3)]
        clauses += [(-variable(first, hole), -variable(second, hole))
                    for hole in range(2)
                    for first, second in itertools.combinations(range(3), 2)]
        self.assertFalse(oracle_exists(clauses, range(1, 7)))
        self.assert_solver_matches_oracle(clauses)


if __name__ == "__main__":
    unittest.main()
