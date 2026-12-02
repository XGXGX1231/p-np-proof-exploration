"""Independent finite regressions for the refuted deficiency branching rule."""

import itertools
from pathlib import Path
import random
import sys
import unittest


PROJECT_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT_ROOT / "src"))
from affine_closure import close_affine, leaf_path_contradiction, merge_complementary_pairs
from affine_sat import decompose_clause
from sat_lab import solve


def assignments(variables):
    variables = tuple(sorted(variables))
    for bits in itertools.product((False, True), repeat=len(variables)):
        yield dict(zip(variables, bits))


def cnf_value(clauses, model):
    return all(any(model[abs(literal)] == (literal > 0)
                   for literal in clause) for clause in clauses)


def xor_value(equations, model):
    return all(sum(model[variable] for variable in support) % 2 == rhs
               for support, rhs in equations)


def variable_ids(clauses, equations=()):
    return {abs(literal) for clause in clauses for literal in clause} | {
        variable for support, _ in equations for variable in support}


def canonical_sets(clauses):
    unique = set()
    for raw in clauses:
        clause = frozenset(raw)
        if not clause:
            return (frozenset(),)
        if not any(-literal in clause for literal in clause):
            unique.add(clause)
    return tuple(clause for clause in unique if not any(other < clause for other in unique))


def truth_delta(clauses, equations=()):
    """Exact small-instance rank deficiency, using truth-table image sizes."""
    models = [model for model in assignments(variable_ids(clauses, equations))
              if xor_value(equations, model)]
    if not models:
        return None
    active = [clause for clause in canonical_sets(clauses)
              if not all(cnf_value((clause,), model) for model in models)]
    deficiency = 0
    for mask in range(1 << len(active)):
        used = sorted({abs(literal) for i, clause in enumerate(active)
                       if (mask >> i) & 1 for literal in clause})
        images = {tuple(model[variable] for variable in used) for model in models}
        rank = len(images).bit_length() - 1
        deficiency = max(deficiency, mask.bit_count() - rank)
    return deficiency


class TestAffineClosure(unittest.TestCase):
    def assert_equisatisfiable(self, clauses, equations=()):
        clauses = tuple(tuple(clause) for clause in clauses)
        equations = tuple((tuple(support), rhs) for support, rhs in equations)
        original_ids = variable_ids(clauses, equations)
        expected = any(cnf_value(clauses, model) and xor_value(equations, model)
                       for model in assignments(original_ids))
        result = close_affine(clauses, equations)
        self.assertIn(result["status"], {"sat", "unsat", "reduced"})
        self.assertFalse(result["model_reconstruction"])
        self.assertEqual(result["interface"], "decision_and_measurement_only")
        self.assertIsNone(result["model"])
        if result["status"] == "sat":
            self.assertTrue(expected, (clauses, equations, result))
            self.assertEqual(result["clauses"], ())
        elif result["status"] == "unsat":
            self.assertFalse(expected, (clauses, equations, result))
        else:
            self.assertTrue(variable_ids(result["clauses"], result["equations"]) <= original_ids)
            remaining_sat = any(cnf_value(result["clauses"], model)
                                and xor_value(result["equations"], model)
                                for model in assignments(original_ids))
            self.assertEqual(remaining_sat, expected, (clauses, equations, result))
            self.assertGreater(result["stats"]["final_delta"], 0)
            self.assertEqual(result["stats"]["final_delta"],
                             truth_delta(result["clauses"], result["equations"]))
            for clause in result["clauses"]:
                decomposition = decompose_clause(clause, result["equations"])
                self.assertEqual(decomposition["status"], "split")
                self.assertGreaterEqual(decomposition["rank"], 2)
        for stage in result["stages"]:
            if stage["kind"] == "rank1" and stage["output_delta"] is not None:
                self.assertLessEqual(stage["output_delta"], stage["input_delta"])
            if stage["kind"] == "rado_core":
                self.assertEqual(stage["output_delta"], stage["input_delta"])
                self.assertGreater(stage["removed_clauses"], 0)
        return result

    def test_family_shape_exact_false_partition_and_hard_bound(self):
        for depth in range(1, 7):
            clauses = leaf_path_contradiction(depth)
            self.assertEqual(len(clauses), 1 << depth)
            self.assertEqual(len(variable_ids(clauses)), (1 << depth) - 1)
            self.assertTrue(all(len(clause) == depth for clause in clauses))
            if depth <= 3:
                for model in assignments(variable_ids(clauses)):
                    self.assertEqual(sum(not cnf_value((clause,), model) for clause in clauses), 1)
        for invalid in (0, 7, -1, True, 2.0, "3"):
            with self.assertRaises(ValueError):
                leaf_path_contradiction(invalid)

    def test_depth_three_counterexample_parent_and_proper_subsets(self):
        clauses = leaf_path_contradiction()
        result = self.assert_equisatisfiable(clauses)
        self.assertEqual(result["status"], "reduced")
        self.assertEqual(result["stats"]["final_delta"], 1)
        self.assertEqual(result["stats"]["rank1_enforcements"], 0)
        for mask in range((1 << len(clauses)) - 1):
            used = {abs(literal) for index, clause in enumerate(clauses)
                    if (mask >> index) & 1 for literal in clause}
            self.assertLessEqual(mask.bit_count() - len(used), 0)

    def test_all_254_affine_branches_fail_strict_decrease(self):
        clauses = leaf_path_contradiction()
        histogram = {}
        for mask in range(1, 128):
            support = tuple(i + 1 for i in range(7) if (mask >> i) & 1)
            for rhs in (0, 1):
                result = close_affine(clauses, ((support, rhs),))
                self.assertEqual(result["status"], "reduced")
                self.assertEqual(result["stats"]["rank1_enforcements"], 0)
                self.assertGreaterEqual(result["stats"]["final_delta"], 1)
                delta = result["stats"]["final_delta"]
                histogram[delta] = histogram.get(delta, 0) + 1
                for clause in result["clauses"]:
                    decomposition = decompose_clause(clause, result["equations"])
                    self.assertEqual(decomposition["status"], "split")
                    self.assertGreaterEqual(decomposition["rank"], 2)
        self.assertEqual(histogram, {1: 42, 2: 212})

    def test_weak_plus_one_bound_is_sharp(self):
        clauses = leaf_path_contradiction()
        self.assertEqual(truth_delta(clauses), 1)
        for rhs in (0, 1):
            equations = (((4, 5), rhs),)
            self.assertEqual(truth_delta(clauses, equations), 2)
            closed = close_affine(clauses, equations)
            self.assertEqual(closed["stats"]["final_delta"], 2)
            self.assertEqual(closed["stats"]["rank1_enforcements"], 0)

    def test_random_independent_restriction_weak_bound(self):
        rng = random.Random(202612021600)
        checked = 0
        for _ in range(180):
            n = rng.randint(1, 4)
            planted = {variable: rng.randrange(2) for variable in range(1, n + 1)}
            equations = [((variable, variable), 0) for variable in range(1, n + 1)]
            for _ in range(rng.randint(0, 2)):
                support = tuple(variable for variable in range(1, n + 1) if rng.randrange(2))
                equations.append((support, sum(planted[variable] for variable in support) % 2))
            clauses = tuple(tuple(rng.randint(1, n) * rng.choice((-1, 1))
                                   for _ in range(rng.randint(1, 4)))
                            for _ in range(rng.randint(0, 6)))
            parent_models = [model for model in assignments(range(1, n + 1))
                             if xor_value(equations, model)]
            parent_delta = truth_delta(clauses, equations)
            for mask in range(1, 1 << n):
                support = tuple(variable for variable in range(1, n + 1)
                                if (mask >> (variable - 1)) & 1)
                values = {sum(model[variable] for variable in support) % 2
                          for model in parent_models}
                if len(values) != 2:
                    continue
                for rhs in (0, 1):
                    child_delta = truth_delta(clauses, tuple(equations) + ((support, rhs),))
                    self.assertLessEqual(child_delta, parent_delta + 1)
                    checked += 1
        self.assertGreater(checked, 100)

    def test_rank_one_enforcement_is_shared_and_nonincreasing(self):
        result = self.assert_equisatisfiable(((1, 2),), (((1, 2), 0),))
        self.assertEqual(result["status"], "sat")
        self.assertEqual(result["stats"]["rank1_enforcements"], 1)
        for model in assignments((1, 2)):
            if xor_value(result["equations"], model):
                self.assertEqual(model, {1: True, 2: True})
        result = self.assert_equisatisfiable(
            ((1, 2), (-1, 3), (-2, 4), (-3, -4)), (((1, 2), 0),))
        self.assertEqual(result["status"], "unsat")
        self.assertGreaterEqual(result["stats"]["rank1_enforcements"], 2)

    def test_random_closure_decisions_are_equisatisfiable(self):
        rng = random.Random(2718281828)
        for _ in range(250):
            n = rng.randint(1, 5)
            equations = tuple((tuple(rng.randint(1, n) for _ in range(rng.randint(0, 5))),
                               rng.randrange(2)) for _ in range(rng.randint(0, 3)))
            clauses = tuple(tuple(rng.randint(1, n) * rng.choice((-1, 1))
                                   for _ in range(rng.randint(0, 4)))
                            for _ in range(rng.randint(0, 7)))
            self.assert_equisatisfiable(clauses, equations)

    def test_rado_core_is_not_an_original_model_interface(self):
        clauses = ((1, 2), (1, -2), (-1, 2), (3, 4))
        result = self.assert_equisatisfiable(clauses)
        self.assertEqual(result["status"], "reduced")
        self.assertTrue(any(stage["kind"] == "rado_core" for stage in result["stages"]))
        self.assertFalse(result["model_reconstruction"])
        self.assertEqual(variable_ids(result["clauses"]), {1, 2})
        naive_model = {1: True, 2: True, 3: False, 4: False}
        self.assertTrue(cnf_value(result["clauses"], naive_model))
        self.assertFalse(cnf_value(clauses, naive_model))

    def test_family_codimension_barrier_and_old_solver(self):
        for depth in range(1, 7):
            clauses = leaf_path_contradiction(depth)
            old = solve(clauses)
            self.assertFalse(old["sat"])
            self.assertEqual(old["stats"]["decisions"], 0)
            if depth >= 2:
                equations = tuple(((variable,), variable % 2)
                                  for variable in range(1, depth - 1))
                result = close_affine(clauses, equations)
                self.assertEqual(result["status"], "reduced")
                self.assertEqual(result["stats"]["rank1_enforcements"], 0)
                for clause in result["clauses"]:
                    decomposition = decompose_clause(clause, result["equations"])
                    self.assertGreaterEqual(decomposition["rank"], 2)

    def test_complement_pair_merge_is_separate_and_exact(self):
        universe = tuple(tuple(variable * sign
                               for variable, sign in enumerate(signs, 1) if sign)
                         for signs in itertools.product((0, 1, -1), repeat=2))
        for mask in range(1 << len(universe)):
            clauses = tuple(clause for i, clause in enumerate(universe) if (mask >> i) & 1)
            merged = merge_complementary_pairs(clauses)
            for model in assignments((1, 2)):
                self.assertEqual(cnf_value(clauses, model), cnf_value(merged, model))
            self.assertLessEqual(truth_delta(merged), truth_delta(clauses))
        for depth in range(1, 7):
            self.assertEqual(merge_complementary_pairs(leaf_path_contradiction(depth)), ((),))
        self.assertEqual(close_affine(leaf_path_contradiction())["status"], "reduced")

    def test_constants_gapped_ids_and_generators(self):
        for clauses, equations in [((), ()), (((),), ()),
                                   (((1, -1),), ()), ((), (((), 1),))]:
            self.assert_equisatisfiable(clauses, equations)
        a, b = 19, 10 ** 22 + 31
        result = close_affine(iter([iter((a, b))]), iter([((a, b), 0)]))
        self.assertEqual(result["status"], "sat")
        self.assertEqual(result["stats"]["rank1_enforcements"], 1)


if __name__ == "__main__":
    unittest.main()
