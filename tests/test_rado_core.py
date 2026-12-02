"""Independent truth-table oracles for Rado certificates and exact SAT cores.

Small vector ranks are computed from the complete image of the linear map,
not by calling the implementation's Gaussian or matroid operations.  Complete
Boolean enumeration checks both SAT answers and extension of EVERY core model.
"""

import itertools
from pathlib import Path
import random
import sys
import unittest


PROJECT_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT_ROOT / "src"))
from rado_sat import (extend_core_model, maximum_independent_representatives,
                      reduce_to_rado_core, solve_rado)


def truth_rank(vectors):
    vectors = tuple(vectors)
    dimension = max((vector.bit_length() for vector in vectors), default=0)
    images = {tuple((vector & point).bit_count() % 2 for vector in vectors)
              for point in range(1 << dimension)}
    return len(images).bit_length() - 1


def brute_representative_size(groups):
    optimum = 0
    for choices in itertools.product(*(tuple(range(-1, len(group))) for group in groups)):
        vectors = [group[choice] for group, choice in zip(groups, choices) if choice >= 0]
        if len(vectors) > optimum and truth_rank(vectors) == len(vectors):
            optimum = len(vectors)
    return optimum


def true_deficiency(groups):
    return max((sum((mask >> group) & 1 for group in range(len(groups)))
                - truth_rank(vector for group, vectors in enumerate(groups)
                             if (mask >> group) & 1 for vector in vectors)
                for mask in range(1 << len(groups))), default=0)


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


def variable_ids(clauses, equations):
    return {abs(literal) for clause in clauses for literal in clause} | {
        variable for support, _ in equations for variable in support}


def normalized_clause_sets(clauses):
    unique = set()
    for raw in clauses:
        clause = frozenset(raw)
        if not clause:
            return {frozenset()}
        if not any(-literal in clause for literal in clause):
            unique.add(clause)
    return {clause for clause in unique if not any(other < clause for other in unique)}


class TestIndependentRepresentatives(unittest.TestCase):
    def assert_optimal(self, groups):
        groups = tuple(tuple(group) for group in groups)
        expected_size = brute_representative_size(groups)
        expected_deficiency = true_deficiency(groups)
        result = maximum_independent_representatives(groups)
        selected = result["selected"]
        self.assertEqual(result["size"], expected_size, (groups, result))
        self.assertEqual(len(selected), expected_size, (groups, result))
        self.assertEqual(result["deficiency"], len(groups) - expected_size, result)
        self.assertEqual(result["deficiency"], expected_deficiency, (groups, result))
        self.assertEqual(len({group for group, _ in selected}), len(selected), result)
        for group, element in selected:
            self.assertIn(group, range(len(groups)))
            self.assertIn(element, range(len(groups[group])))
        chosen_vectors = [groups[group][element] for group, element in selected]
        self.assertEqual(truth_rank(chosen_vectors), len(chosen_vectors), result)
        core = result["core_groups"]
        self.assertEqual(tuple(core), tuple(sorted(set(core))), result)
        self.assertTrue(set(core) <= set(range(len(groups))), result)
        core_vectors = [vector for group in core for vector in groups[group]]
        rank = truth_rank(core_vectors)
        self.assertEqual(result["core_rank"], rank, result)
        self.assertEqual(len(core) - rank, expected_deficiency, (groups, result))
        outside = [groups[group][element] for group, element in selected if group not in core]
        self.assertEqual(len(outside), len(groups) - len(core), result)
        self.assertEqual(truth_rank(core_vectors + outside), rank + len(outside), result)
        self.assertIsInstance(result["stats"], dict)
        return result

    def test_exhaustive_groups_in_two_dimensions(self):
        possible_groups = tuple(tuple(vector for vector in range(4) if (mask >> vector) & 1)
                                for mask in range(16))
        for group_count in range(4):
            for groups in itertools.product(possible_groups, repeat=group_count):
                self.assert_optimal(groups)

    def test_random_generic_vector_groups(self):
        rng = random.Random(202612021440)
        for _ in range(600):
            dimension = rng.randint(0, 4)
            groups = tuple(tuple(rng.randrange(1 << dimension)
                                 for _ in range(rng.randint(0, 3)))
                           for _ in range(rng.randint(0, 5)))
            self.assert_optimal(groups)

    def test_exchange_augmentation_is_required(self):
        result = self.assert_optimal(((1, 2), (1,)))
        self.assertEqual(result["size"], 2)
        self.assertGreaterEqual(result["stats"]["max_path_length"], 3)
        # The long-path warning in the note has a dependent symmetric
        # difference.  A shortest path instead obtains all four groups here.
        result = self.assert_optimal(((1, 6), (2, 5), (4, 8), (3,)))
        self.assertEqual(result["size"], 4)
        self.assertGreaterEqual(result["stats"]["max_path_length"], 5)

    def test_duplicates_zero_vectors_and_empty_groups(self):
        for groups in [(), ((),), ((0,),), ((1,), (1,)),
                       ((1, 1), (1,), (2,)),
                       ((), (0, 0), (1, 2, 3), (3,))]:
            self.assert_optimal(groups)

    def test_sparse_high_bit_vectors_and_generator_input(self):
        a, b, c = 1 << 10000, 1 << 1007, 1 << 71
        groups = ((a, a ^ b), (a,), (b ^ c,))
        result = maximum_independent_representatives(iter(map(iter, groups)))
        self.assertEqual(result["size"], 3)
        self.assertEqual(result["deficiency"], 0)
        self.assertEqual(result["core_groups"], ())

    def test_deficiency_one_core_need_not_have_bounded_rank(self):
        for dimension in range(2, 7):
            groups = tuple((1 << index,) for index in range(dimension)) + (
                ((1 << dimension) - 1,),)
            result = self.assert_optimal(groups)
            self.assertEqual(result["deficiency"], 1)
            self.assertEqual(result["core_rank"], dimension)
            self.assertEqual(len(result["core_groups"]), dimension + 1)


class TestRadoCoreReduction(unittest.TestCase):
    def assert_original_model(self, model, clauses, equations):
        self.assertEqual(set(model), variable_ids(clauses, equations))
        self.assertTrue(all(type(value) is bool for value in model.values()))
        self.assertTrue(cnf_value(clauses, model), (clauses, equations, model))
        self.assertTrue(xor_value(equations, model), (clauses, equations, model))

    def assert_exact(self, clauses, equations=(), extend_every_model=False):
        clauses = tuple(tuple(clause) for clause in clauses)
        equations = tuple((tuple(support), rhs) for support, rhs in equations)
        all_ids = variable_ids(clauses, equations)
        original_models = [model for model in assignments(all_ids)
                           if cnf_value(clauses, model) and xor_value(equations, model)]
        reduction = reduce_to_rado_core(clauses, equations)
        self.assertIn(reduction["status"], {"sat", "unsat", "reduced"})
        if reduction["status"] == "sat":
            self.assertTrue(original_models, (clauses, equations, reduction))
            self.assert_original_model(reduction["model"], clauses, equations)
            self.assertEqual(reduction["core_clauses"], ())
        elif reduction["status"] == "unsat":
            self.assertFalse(original_models, (clauses, equations, reduction))
        else:
            stats = reduction["stats"]
            core = reduction["core_clauses"]
            core_ids = {abs(literal) for clause in core for literal in clause}
            self.assertEqual(set(reduction["core_variable_ids"]), core_ids)
            self.assertTrue({frozenset(clause) for clause in core}
                            <= normalized_clause_sets(clauses))
            self.assertEqual(stats["deficiency"],
                             stats["active_clauses"] - stats["representative_count"])
            self.assertGreater(stats["deficiency"], 0)
            self.assertEqual(stats["core_clauses"], len(core))
            self.assertEqual(len(core) - stats["core_rank"], stats["deficiency"])
            self.assertEqual(reduction["equations"], equations)
            core_domain = core_ids | {variable for support, _ in equations for variable in support}
            core_models = [model for model in assignments(core_domain)
                           if cnf_value(core, model) and xor_value(equations, model)]
            self.assertEqual(bool(core_models), bool(original_models),
                             (clauses, equations, reduction))
            selected_models = core_models if extend_every_model else core_models[:1]
            for core_model in selected_models:
                before = dict(core_model)
                extended = extend_core_model(clauses, equations, reduction, core_model)
                self.assertEqual(core_model, before, "Extension mutated its input model")
                self.assert_original_model(extended, clauses, equations)
                self.assertTrue(all(extended[variable] == core_model[variable]
                                    for variable in core_ids))

        solved = solve_rado(clauses, equations)
        self.assertIs(type(solved["sat"]), bool)
        self.assertEqual(solved["sat"], bool(original_models),
                         (clauses, equations, solved))
        self.assertTrue({"reduction", "core_search"} <= set(solved["stats"]))
        if solved["sat"]:
            self.assert_original_model(solved["model"], clauses, equations)
        else:
            self.assertIsNone(solved["model"])
        return reduction, solved

    def test_full_certificate_and_failure_are_distinct(self):
        reduction, _ = self.assert_exact(((1, 2), (-2, 3)))
        self.assertEqual(reduction["status"], "sat")
        # Canonical SAT CNF with three clauses and rank only two; unique model11.
        reduction, solved = self.assert_exact(((1, 2), (1, -2), (-1, 2)),
                                              extend_every_model=True)
        self.assertEqual(reduction["status"], "reduced")
        self.assertEqual(reduction["stats"]["deficiency"], 1)
        self.assertEqual(solved["model"], {1: True, 2: True})

    def test_affine_constants_complementary_forms_and_normalization(self):
        cases = [
            ((), ()), (((),), ()),
            (((1,),), (((1,), 1),)),
            (((1,),), (((1,), 0),)),
            (((1, -2),), (((1, 2), 0),)),
            (((1, 2),), (((1, 2), 1),)),
            (((1, 2),), (((1,), 0),)),
            (((1, 1), (1,), (2, -2)), ()),
            (((1, -1),), (((5, 5), 0),)),
            ((), (((), 1),)),
            (((1,), (-1,)), ())]
        for clauses, equations in cases:
            self.assert_exact(clauses, equations, extend_every_model=True)

    def test_every_small_core_model_extends(self):
        universe = tuple(tuple(variable * sign
                               for variable, sign in enumerate(signs, 1) if sign)
                         for signs in itertools.product((0, 1, -1), repeat=2))
        systems = [(), (((1, 2), 0),), (((1, 2), 1),),
                   (((1,), 0),), (((1,), 1),), (((), 1),)]
        for mask in range(1 << len(universe)):
            clauses = tuple(clause for index, clause in enumerate(universe) if (mask >> index) & 1)
            for equations in systems:
                self.assert_exact(clauses, equations, extend_every_model=True)

    def test_noncore_equation_variables_may_change_during_extension(self):
        clauses = ((1, 2), (1, -2), (-1, 2), (3,))
        equations = (((3, 4), 0),)
        reduction = reduce_to_rado_core(clauses, equations)
        self.assertEqual(reduction["status"], "reduced")
        self.assertEqual(set(reduction["core_variable_ids"]), {1, 2})
        initial_model = {1: True, 2: True, 3: False, 4: False}
        extended = extend_core_model(clauses, equations, reduction, initial_model)
        self.assertEqual(extended, {1: True, 2: True, 3: True, 4: True})
        self.assertEqual(initial_model, {1: True, 2: True, 3: False, 4: False})
        self.assert_exact(clauses, equations, extend_every_model=True)

    def test_random_mixed_instances(self):
        rng = random.Random(202612021445)
        for _ in range(1000):
            n = rng.randint(1, 6)
            equations = tuple((tuple(rng.randint(1, n) for _ in range(rng.randint(0, 6))),
                               rng.randrange(2)) for _ in range(rng.randint(0, 4)))
            clauses = tuple(tuple(rng.randint(1, n) * rng.choice((-1, 1))
                                   for _ in range(rng.randint(0, 5)))
                            for _ in range(rng.randint(0, 10)))
            self.assert_exact(clauses, equations, extend_every_model=True)

    def test_realized_generic_linear_coefficients(self):
        rng = random.Random(8675309)
        for _ in range(300):
            free_dimension = rng.randint(1, 3)
            occurrence_variables = rng.randint(1, 4)
            equations = []
            literal_ids = list(range(free_dimension + 1,
                                     free_dimension + occurrence_variables + 1))
            for variable in literal_ids:
                mask = rng.randrange(1 << free_dimension)
                support = (variable,) + tuple(index + 1 for index in range(free_dimension)
                                             if (mask >> index) & 1)
                equations.append((support, rng.randrange(2)))
            clauses = tuple(tuple(rng.choice(literal_ids) * rng.choice((-1, 1))
                                   for _ in range(rng.randint(1, 4)))
                            for _ in range(rng.randint(1, 8)))
            self.assert_exact(clauses, equations, extend_every_model=True)

    def test_invalid_core_models_are_not_silently_extended(self):
        clauses = ((1, 2), (1, -2), (-1, 2), (3,))
        equations = (((3, 4), 0),)
        reduction = reduce_to_rado_core(clauses, equations)
        for bad in [{1: True, 2: True},
                    {1: False, 2: False, 3: False, 4: False},
                    {1: True, 2: True, 3: True, 4: False},
                    {1: 1, 2: True, 3: False, 4: False}]:
            with self.assertRaises(ValueError):
                extend_core_model(clauses, equations, reduction, bad)

    def test_gapped_ids_cancelled_equations_and_generators(self):
        a, b, c = 17, 10 ** 20 + 7, 10 ** 24 + 9
        clauses = ((a, b), (a, -b), (-a, b), (c,))
        equations = (((c, c), 0),)
        self.assert_exact(clauses, equations, extend_every_model=True)
        result = solve_rado((iter(clause) for clause in clauses),
                            ((iter(support), rhs) for support, rhs in equations))
        self.assertTrue(result["sat"])
        self.assert_original_model(result["model"], clauses, equations)


if __name__ == "__main__":
    unittest.main()
