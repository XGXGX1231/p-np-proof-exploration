"""Independent projection and witness tests for the binary-CNF/XOR reduction."""

import importlib
import itertools
from pathlib import Path
import random
import sys
import unittest


PROJECT_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT_ROOT / "src"))
from binary_xor_reduction import encode_3cnf, extend_model


def assignments(variables):
    variables = tuple(variables)
    for bits in itertools.product((False, True), repeat=len(variables)):
        yield dict(zip(variables, bits))


def cnf_value(clauses, model):
    return all(any(model[abs(literal)] == (literal > 0) for literal in clause)
               for clause in clauses)


def xor_value(equations, model):
    return all(sum(model[variable] for variable in support) % 2 == rhs
               for support, rhs in equations)


def local_extension_exists(binary, equations, original_model):
    """Enumerate each private component; never enumerate all gadgets jointly.

    Disjoint auxiliary supports and clause membership are checked explicitly.
    The oracle evaluates emitted constraints and does not call extend_model.
    """
    auxiliary_owner = {}
    groups = [[] for _ in equations]
    for index, (support, rhs) in enumerate(equations):
        assert len(support) == 3 and len(set(support)) == 3 and rhs == 0
        for variable in support:
            assert variable not in original_model
            assert variable not in auxiliary_owner
            auxiliary_owner[variable] = index
    for clause in binary:
        assert len(clause) <= 2
        owners = {auxiliary_owner[abs(literal)] for literal in clause
                  if abs(literal) in auxiliary_owner}
        assert len(owners) <= 1
        if not owners:
            if not cnf_value((clause,), original_model):
                return False
        else:
            groups[owners.pop()].append(clause)
    for index, (support, rhs) in enumerate(equations):
        if not any(cnf_value(groups[index], original_model | extension)
                   and xor_value(((support, rhs),), original_model | extension)
                   for extension in assignments(support)):
            return False
    return True


class TestBinaryXorReduction(unittest.TestCase):
    def assert_projection(self, clauses, original_variables=None):
        clauses = tuple(tuple(clause) for clause in clauses)
        if original_variables is None:
            original_variables = sorted({abs(literal) for clause in clauses
                                         for literal in clause})
        binary, equations = encode_3cnf(clauses)
        self.assertIsInstance(binary, tuple)
        self.assertIsInstance(equations, tuple)
        self.assertTrue(all(isinstance(clause, tuple) and len(clause) <= 2
                            for clause in binary))
        for fixed in assignments(original_variables):
            expected = cnf_value(clauses, fixed)
            self.assertEqual(local_extension_exists(binary, equations, fixed), expected,
                             msg=f"Projection failed: {clauses!r}, {fixed!r}")
            extended = extend_model(clauses, fixed)
            if expected:
                self.assertIsInstance(extended, dict)
                mentioned = {abs(literal) for clause in clauses for literal in clause}
                self.assertTrue(all(extended[variable] == fixed[variable]
                                    for variable in mentioned))
                self.assertTrue(cnf_value(binary, extended))
                self.assertTrue(xor_value(equations, extended))
            else:
                self.assertIsNone(extended)

    def test_single_gadget_all_64_full_assignments(self):
        original = ((1, -2, 3),)
        binary, equations = encode_3cnf(original)
        self.assertEqual(equations, (((4, 5, 6), 0),))
        self.assertEqual(binary, ((1, 4), (-2, 5), (3, 6)))
        full_checks = 0
        total_accepting = 0
        for fixed in assignments((1, 2, 3)):
            accepting = 0
            for extension in assignments((4, 5, 6)):
                full_checks += 1
                model = fixed | extension
                accepting += cnf_value(binary, model) and xor_value(equations, model)
            true_literals = sum(fixed[abs(literal)] == (literal > 0)
                                for literal in original[0])
            self.assertEqual(accepting, 0 if true_literals == 0 else 2 ** (true_literals - 1))
            total_accepting += accepting
        self.assertEqual(full_checks, 64)
        self.assertEqual(total_accepting, 13)
        self.assert_projection(original)

    def test_all_256_subsets_of_eight_full_three_variable_clauses(self):
        universe = tuple(tuple(sign * variable for sign, variable in zip(signs, (1, 2, 3)))
                         for signs in itertools.product((-1, 1), repeat=3))
        count = 0
        for mask in range(256):
            clauses = tuple(clause for index, clause in enumerate(universe)
                            if mask & (1 << index))
            self.assert_projection(clauses, (1, 2, 3))
            count += 1
        self.assertEqual(count, 256)

    def test_empty_unit_binary_duplicate_and_tautological_inputs(self):
        for clauses in (
            (), ((),), ((1,),), ((1,), (-1,)), ((1, -2),),
            ((1, 1, 1),), ((1, -1),),
            ((1, 1, 2, 2, 3), (3, 2, 1)),
            ((1, -1, 2, 3, 4, 5),),
            ((), (1, 2, 3)),
            ((1, -1, 9), (-2, -2), (2, 3)),
        ):
            self.assert_projection(clauses)
        self.assertEqual(encode_3cnf(()), ((), ()))
        self.assertEqual(encode_3cnf(((),)), (((),), ()))
        self.assertEqual(encode_3cnf(((1, 1, 2),)), (((1, 2),), ()))
        self.assertEqual(len(encode_3cnf(((1, 1, 2, 3), (3, 2, 1)))[1]), 1)

    def test_sparse_identifiers_and_discarded_tautology_reserve_ids(self):
        largest = 2 ** 80 + 17
        clauses = ((1, -17, 10 ** 12), (largest, -largest))
        binary, equations = encode_3cnf(clauses)
        self.assertEqual(equations, ((((largest + 1), (largest + 2), (largest + 3)), 0),))
        self.assertEqual(binary, ((1, largest + 1), (-17, largest + 2),
                                  (10 ** 12, largest + 3)))
        self.assert_projection(clauses)

    def test_generated_auxiliary_supports_are_private(self):
        clauses = ((1, 2, 3), (-1, 2, 3), (1, -2, 3), (-1, -2, -3))
        binary, equations = encode_3cnf(clauses)
        supports = [set(support) for support, _ in equations]
        self.assertEqual(len(equations), 4)
        self.assertEqual(len(binary), 12)
        self.assertEqual(sum(map(len, supports)), len(set().union(*supports)))
        self.assertTrue(all(variable > 3 for support in supports for variable in support))
        self.assert_projection(clauses)

    def test_seeded_random_small_formulas(self):
        rng = random.Random(2026120203)
        for _ in range(180):
            variable_count = rng.randint(1, 4)
            clauses = []
            for _ in range(rng.randint(0, 8)):
                clause = [rng.choice((-1, 1)) * rng.randint(1, variable_count)
                          for _ in range(rng.randint(0, 3))]
                if clause and rng.randrange(3) == 0:
                    clause += [rng.choice(clause)] * rng.randint(1, 3)
                clauses.append(tuple(clause))
            self.assert_projection(clauses, tuple(range(1, variable_count + 1)))

    def test_reject_invalid_literals_and_overwide_normalized_clauses(self):
        for literal in (0, True, False, 1.0, "1", None, (1,)):
            with self.subTest(literal=literal):
                with self.assertRaises(ValueError):
                    encode_3cnf(((literal,),))
        for clauses in (None, (1,), ((1, 2, 3, 4),), ((1, -1, 0),)):
            with self.assertRaises(ValueError):
                encode_3cnf(clauses)
        with self.assertRaises(ValueError):
            extend_model(((1, 2, 3),), {1: True, 2: False})
        with self.assertRaises(ValueError):
            extend_model(((1,),), {1: 1})

    def test_iterators_are_supported_and_input_is_not_modified(self):
        original = [[3, 1, 2, 2], [-1, 2]]
        copied = [clause[:] for clause in original]
        expected = encode_3cnf(original)
        actual = encode_3cnf(iter(iter(clause) for clause in original))
        self.assertEqual(actual, expected)
        self.assertEqual(original, copied)

    def test_small_gadgets_with_affine_solver_when_available(self):
        try:
            solve_affine = importlib.import_module("affine_sat").solve_affine
        except ModuleNotFoundError as error:
            if error.name == "affine_sat":
                self.skipTest("The independently implemented affine solver is not present yet")
            raise
        for clauses in (
            ((1, 2, 3),),
            ((1, 2, 3), (-1,), (-2,), (-3,)),
            ((1, 2, 3), (-1, -2, -3)),
            ((1, -2, 3), (-1,), (2,)),
            ((),), (),
        ):
            variables = sorted({abs(literal) for clause in clauses for literal in clause})
            expected = any(cnf_value(clauses, model) for model in assignments(variables))
            binary, equations = encode_3cnf(clauses)
            result = solve_affine(binary, equations)
            self.assertEqual(result["sat"], expected)
            self.assertLessEqual(result["stats"]["max_clause_rank"], 2)
            if expected:
                self.assertTrue(cnf_value(binary, result["model"]))
                self.assertTrue(xor_value(equations, result["model"]))

    def test_rank_one_clauses_can_have_large_global_rank(self):
        try:
            solve_affine = importlib.import_module("affine_sat").solve_affine
        except ModuleNotFoundError as error:
            if error.name == "affine_sat":
                self.skipTest("The independently implemented affine solver is not present yet")
            raise
        # Each block has y=x and z=1+x, so x OR y OR NOT z equals x.
        # Different blocks have independent x coordinates: global rho is six,
        # although every clause has local affine rank one.
        block_count = 6
        clauses = []
        equations = []
        for block in range(block_count):
            x, y, z = 3 * block + 1, 3 * block + 2, 3 * block + 3
            clauses.append((x, y, -z))
            equations.extend((((x, y), 0), ((x, z), 1)))
        result = solve_affine(clauses, equations)
        self.assertTrue(result["sat"])
        self.assertEqual(result["stats"]["initial_relevant_rank"], block_count)
        self.assertLessEqual(result["stats"]["max_clause_rank"], 1)
        self.assertTrue(cnf_value(clauses, result["model"]))
        self.assertTrue(xor_value(equations, result["model"]))
        for block in range(block_count):
            self.assertTrue(result["model"][3 * block + 1])
            self.assertTrue(result["model"][3 * block + 2])
            self.assertFalse(result["model"][3 * block + 3])
        contradictory = solve_affine(tuple(clauses) + ((-1,),), equations)
        self.assertFalse(contradictory["sat"])
        self.assertLessEqual(contradictory["stats"]["max_clause_rank"], 1)

    def test_pure_three_clause_encoding_has_rho_n_plus_twice_m(self):
        try:
            solve_affine = importlib.import_module("affine_sat").solve_affine
        except ModuleNotFoundError as error:
            if error.name == "affine_sat":
                self.skipTest("The independently implemented affine solver is not present yet")
            raise
        clauses = ((1, 2, 3), (-1, 2, 4))
        original_count, clause_count = 4, 2
        binary, equations = encode_3cnf(clauses)
        variables = {abs(literal) for clause in binary for literal in clause}
        self.assertEqual(len(variables), original_count + 3 * clause_count)
        self.assertEqual(len(equations), clause_count)
        self.assertEqual(len(set().union(*(set(support) for support, _ in equations))),
                         3 * clause_count)
        result = solve_affine(binary, equations)
        self.assertTrue(result["sat"])
        self.assertEqual(result["stats"]["initial_dimension"], original_count + 2 * clause_count)
        self.assertEqual(result["stats"]["initial_relevant_rank"], original_count + 2 * clause_count)
        self.assertLessEqual(result["stats"]["max_clause_rank"], 2)


if __name__ == "__main__":
    unittest.main()
