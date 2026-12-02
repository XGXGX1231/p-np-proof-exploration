"""Independent small end-to-end checks for one-sided weighted SAT detection.

Brute-force truth tables below do not use implementation normalization,
evaluation, affine coordinates, or Gaussian elimination.  Random all-zero
outcomes are explicitly required to remain UNKNOWN, including on UNSAT cores.
"""

import itertools
from pathlib import Path
import random
import sys
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from rado_sat import reduce_to_rado_core
from weighted_sat import solve_weighted, solve_weighted_exact


SAT_CORE = ((1, 2), (1, -2), (-1, 2))
UNSAT_CORE = SAT_CORE + ((-1, -2),)


def assignments(variables):
    variables = tuple(variables)
    for bits in itertools.product((False, True), repeat=len(variables)):
        yield dict(zip(variables, bits))


def original_variables(clauses, equations):
    return sorted({abs(literal) for clause in clauses for literal in clause}
                  | {variable for support, _ in equations for variable in support})


def satisfies(clauses, equations, model):
    return (all(any(model[abs(literal)] == (literal > 0) for literal in clause)
                for clause in clauses)
            and all(sum(model[variable] for variable in support) % 2 == rhs
                    for support, rhs in equations))


def oracle_model(clauses, equations=()):
    return next((model for model in assignments(original_variables(clauses, equations))
                 if satisfies(clauses, equations, model)), None)


class AllZeroRandom:
    def randrange(self, *args, **kwargs):
        return 0


class TestWeightedSAT(unittest.TestCase):
    def assert_sound_detection(self, clauses, equations=(), **kwargs):
        clauses = tuple(tuple(clause) for clause in clauses)
        equations = tuple((tuple(support), rhs) for support, rhs in equations)
        expected = oracle_model(clauses, equations)
        result = solve_weighted(clauses, equations, **kwargs)
        self.assertIn(result["status"], ("sat", "unsat", "unknown"))
        self.assertIsInstance(result["stats"], dict)
        if result["status"] == "sat":
            self.assertIsNotNone(expected)
            model = result["model"]
            self.assertTrue(set(original_variables(clauses, equations)) <= set(model))
            self.assertTrue(all(type(model[var]) is bool
                                for var in original_variables(clauses, equations)))
            self.assertTrue(satisfies(clauses, equations, model))
        elif result["status"] == "unsat":
            self.assertIsNone(expected)
            self.assertIsNone(result["model"])
            self.assertIn(result["reason"], ("inconsistent_affine_system", "affine_false_clause"))
        else:
            self.assertIsNone(result["model"])
        return result

    def test_nonzero_recovery_selects_original_literals_and_returns_unique_model(self):
        result = self.assert_sound_detection(SAT_CORE, trials=4, seed=20261202)
        self.assertEqual(result["status"], "sat")
        self.assertEqual(result["model"], {1: True, 2: True})
        reduction = reduce_to_rado_core(SAT_CORE)
        selected = result["stats"]["selected_original_literals"]
        self.assertEqual(len(selected), len(reduction["core_clauses"]))
        for literal, clause in zip(selected, reduction["core_clauses"]):
            self.assertIn(literal, clause)
            self.assertEqual(result["model"][abs(literal)], literal > 0)
        self.assertEqual(result["stats"]["deficiency"], 1)
        self.assertEqual(result["stats"]["numeric"]["max_parameter"], 1)

    def test_full_total_rank_is_not_a_substitute_for_matched_core_reduction(self):
        # Total original rank and clause count are both four; the first three
        # clauses have deficiency one.  Evaluating the unreduced weighted sum
        # would always give zero because the last clause spans two new bits.
        clauses = SAT_CORE + ((3, 4),)
        result = self.assert_sound_detection(clauses, trials=4, seed=7)
        self.assertEqual(result["status"], "sat")
        self.assertEqual(result["stats"]["deficiency"], 1)
        self.assertEqual(result["stats"]["core_rank"], 2)
        self.assertEqual(result["stats"]["reduction"]["core_clauses"], 3)

    def test_all_zero_seeded_weights_on_sat_are_unknown_never_unsat(self):
        with patch("weighted_sat.Random", return_value=AllZeroRandom()):
            result = self.assert_sound_detection(SAT_CORE, trials=3, seed=123)
        self.assertEqual(result["status"], "unknown")
        self.assertEqual(result["reason"], "all_weighted_trials_zero")
        self.assertEqual(result["stats"]["trials_used"], 3)
        self.assertEqual(result["stats"]["random_source"], "seeded")
        self.assertIsNone(result["stats"]["miss_probability_bound"])

    def test_system_random_is_default_and_zero_outcome_stays_unknown(self):
        with patch("weighted_sat.SystemRandom", return_value=AllZeroRandom()) as system:
            with patch("weighted_sat.Random", side_effect=AssertionError("Seeded RNG used by default")):
                result = self.assert_sound_detection(SAT_CORE, trials=2)
        system.assert_called_once_with()
        self.assertEqual(result["status"], "unknown")
        self.assertEqual(result["stats"]["random_source"], "system")
        bound = result["stats"]["miss_probability_bound"]
        self.assertIsNotNone(bound)
        self.assertLess(bound["numerator"] * 16, bound["denominator"])
        # The mock creates a particular zero outcome.  This test checks API
        # bookkeeping, not a probability guarantee for the nonuniform mock.

    def test_unsatisfiable_positive_core_is_unknown_after_all_trials(self):
        result = self.assert_sound_detection(UNSAT_CORE, trials=2, seed=2026)
        self.assertEqual(result["status"], "unknown")
        self.assertEqual(result["reason"], "all_weighted_trials_zero")
        self.assertEqual(result["stats"]["deficiency"], 2)
        self.assertEqual(result["stats"]["numeric"]["max_parameter"], 2)

    def test_no_trials_and_explicit_budget_do_not_invoke_numeric_exponential_stage(self):
        with patch("weighted_sat.boolean_sum", side_effect=AssertionError("Numeric stage entered")):
            no_trials = solve_weighted(SAT_CORE, trials=0, seed=0)
            budget = solve_weighted(SAT_CORE, trials=2, seed=0, max_deficiency=0)
        self.assertEqual(no_trials["status"], "unknown")
        self.assertEqual(no_trials["reason"], "no_trials_requested")
        self.assertEqual(budget["status"], "unknown")
        self.assertEqual(budget["reason"], "explicit_deficiency_budget")
        self.assertEqual(no_trials["stats"]["trials_used"], 0)
        self.assertEqual(budget["stats"]["trials_used"], 0)

    def test_weighted_interface_has_no_hidden_exact_solver_fallback(self):
        with patch("weighted_sat.solve_rado", side_effect=AssertionError("Hidden exact fallback")):
            with patch("rado_sat.solve_affine", side_effect=AssertionError("Hidden 2**rank fallback")):
                sat = self.assert_sound_detection(SAT_CORE, trials=4, seed=2)
                unsat = self.assert_sound_detection(UNSAT_CORE, trials=1, seed=2)
        self.assertEqual(sat["status"], "sat")
        self.assertEqual(unsat["status"], "unknown")

    def test_exact_wrapper_explicitly_uses_fallback_when_sampling_is_disabled(self):
        for clauses, expected in ((SAT_CORE, True), (UNSAT_CORE, False)):
            result = solve_weighted_exact(clauses, trials=0, seed=1)
            self.assertIs(result["sat"], expected)
            self.assertIsNotNone(result["stats"]["fallback"])
            self.assertEqual(result["method"], "deterministic_exponential_fallback")
            if expected:
                self.assertTrue(satisfies(clauses, (), result["model"]))
            else:
                self.assertIsNone(result["model"])

    def test_empty_structural_unsat_and_tautological_variables(self):
        for clauses, equations in (
            ((), ()), (((),), ()), (((1,),), (((1,), 0),)),
            ((), (((), 1),)), (((1, -1, 9),), ()),
            (((1,),), (((1, 2), 0),)),
        ):
            self.assert_sound_detection(clauses, equations, trials=0, seed=0)

    def test_seed_reproducibility_and_field_size_guards(self):
        first = solve_weighted(SAT_CORE, trials=2, seed=44)
        second = solve_weighted(SAT_CORE, trials=2, seed=44)
        self.assertEqual(first, second)
        m = first["stats"]["reduction"]["core_clauses"]
        q = first["stats"]["field_size"]
        self.assertGreaterEqual(q, 4 * (m + 1))
        self.assertLess(q, 8 * (m + 1))
        self.assertEqual(first["stats"]["random_source"], "seeded")

    def test_all_512_two_variable_formulas_by_independent_truth_table(self):
        universe = []
        for signs in itertools.product((0, 1, -1), repeat=2):
            universe.append(tuple(variable * sign for variable, sign in enumerate(signs, 1) if sign))
        checked = 0
        for mask in range(512):
            clauses = tuple(clause for i, clause in enumerate(universe) if mask & (1 << i))
            result = self.assert_sound_detection(clauses, trials=1, seed=mask, max_deficiency=3)
            if result["status"] == "unknown":
                exact = solve_weighted_exact(clauses, trials=0, max_deficiency=3)
                self.assertEqual(exact["sat"], oracle_model(clauses) is not None)
                if exact["sat"]:
                    self.assertTrue(satisfies(clauses, (), exact["model"]))
            checked += 1
        self.assertEqual(checked, 512)

    def test_seeded_small_mixed_instances_and_original_equation_witnesses(self):
        rng = random.Random(2026120212)
        for case in range(90):
            n = rng.randint(1, 4)
            clauses = tuple(tuple(rng.choice((-1, 1)) * rng.randint(1, n)
                                   for _ in range(rng.randint(0, 3)))
                            for _ in range(rng.randint(0, 6)))
            equations = tuple((tuple(variable for variable in range(1, n + 1)
                                     if rng.getrandbits(1)), rng.randrange(2))
                              for _ in range(rng.randint(0, 3)))
            self.assert_sound_detection(clauses, equations, trials=2,
                                        seed=case, max_deficiency=3)

    def test_rank_five_deficiency_one_does_not_revert_to_rank_enumeration(self):
        n = 5
        clauses = tuple((i + 1, -((i + 1) % n + 1), -((i + 2) % n + 1))
                        for i in range(n)) + ((-1, -2, -3),)
        result = self.assert_sound_detection(clauses, trials=2, seed=20261208,
                                            max_deficiency=1)
        self.assertEqual(result["status"], "sat")
        self.assertEqual(result["stats"]["core_rank"], 5)
        self.assertEqual(result["stats"]["deficiency"], 1)
        self.assertEqual(result["stats"]["numeric"]["max_parameter"], 1)
        self.assertLessEqual(result["stats"]["numeric"]["max_series_length"], 2)


if __name__ == "__main__":
    unittest.main()
