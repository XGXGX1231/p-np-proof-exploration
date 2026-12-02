"""Independent finite checks for exact CNF + GF(2) affine branching.

The oracle enumerates ordinary Boolean assignments and does not import the
implementation's normalization, Gaussian operations, or branch decomposition.
These checks detect implementation mistakes; they are not a polynomial-time
bound for general SAT.
"""

import itertools
from pathlib import Path
import random
import sys
import unittest


PROJECT_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT_ROOT / "src"))
from affine_sat import decompose_clause, solve_affine
from sat_lab import cycle4_tseitin
from xor_blocks import extract_xor


def assignments(variables):
    variables = tuple(variables)
    for bits in itertools.product((False, True), repeat=len(variables)):
        yield dict(zip(variables, bits))


def cnf_value(clauses, model):
    return all(any(model[abs(literal)] == (literal > 0)
                   for literal in clause) for clause in clauses)


def xor_value(equations, model):
    return all(sum(model[variable] for variable in support) % 2 == rhs
               for support, rhs in equations)


def all_variables(clauses, equations):
    return sorted({abs(literal) for clause in clauses for literal in clause}
                  | {variable for support, _ in equations for variable in support})


def normalized_clauses(clauses):
    """Tiny independent set-based normalizer used only to define initial rho."""
    unique = set()
    for raw in clauses:
        clause = frozenset(raw)
        if not clause:
            return (frozenset(),)
        if any(-literal in clause for literal in clause):
            continue
        unique.add(clause)
    return tuple(clause for clause in unique
                 if not any(other < clause for other in unique))


def read_dimacs(path):
    clauses = []
    pending = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith(("c", "p", "%")):
            continue
        for token in line.split():
            literal = int(token)
            if literal:
                pending.append(literal)
            else:
                clauses.append(tuple(pending))
                pending = []
    if pending:
        raise AssertionError("Unterminated DIMACS clause")
    return tuple(clauses)


class TestAffineSAT(unittest.TestCase):
    def assert_stats(self, result, clauses, equations, linear_models=None):
        stats = result["stats"]
        required = {"nodes", "max_depth", "max_clause_rank", "initial_dimension",
                    "initial_relevant_rank", "branches_by_rank"}
        self.assertTrue(required <= set(stats), stats)
        for field in required - {"branches_by_rank"}:
            self.assertIs(type(stats[field]), int, (field, stats))
        for field in ("nodes", "max_depth", "max_clause_rank", "initial_relevant_rank"):
            self.assertGreaterEqual(stats[field], 0, stats)
        self.assertIsInstance(stats["branches_by_rank"], dict)
        for rank, count in stats["branches_by_rank"].items():
            self.assertGreaterEqual(int(rank), 1, stats)
            self.assertIs(type(count), int, stats)
            self.assertGreaterEqual(count, 0, stats)
        self.assertLessEqual(stats["max_clause_rank"],
                             max((len(set(map(abs, clause))) for clause in clauses),
                                 default=0), stats)
        self.assertLessEqual(stats["max_depth"], stats["initial_relevant_rank"], stats)
        if linear_models is not None:
            if not linear_models:
                self.assertEqual(stats["initial_dimension"], -1, stats)
                self.assertEqual(stats["initial_relevant_rank"], 0, stats)
            else:
                dimension = len(linear_models).bit_length() - 1
                self.assertEqual(stats["initial_dimension"], dimension, stats)
                used = sorted({abs(literal) for clause in normalized_clauses(clauses)
                               for literal in clause})
                projections = {tuple(model[variable] for variable in used)
                               for model in linear_models}
                rho = len(projections).bit_length() - 1
                self.assertEqual(stats["initial_relevant_rank"], rho, stats)
                self.assertLessEqual(stats["initial_relevant_rank"], dimension, stats)

    def assert_matches_brute_force(self, clauses, equations=()):
        clauses = tuple(tuple(clause) for clause in clauses)
        equations = tuple((tuple(support), rhs) for support, rhs in equations)
        variables = all_variables(clauses, equations)
        linear_models = [model for model in assignments(variables)
                         if xor_value(equations, model)]
        expected = next((model for model in linear_models if cnf_value(clauses, model)), None)
        result = solve_affine(clauses, equations)
        self.assertIs(type(result["sat"]), bool)
        self.assertEqual(result["sat"], expected is not None,
                         (clauses, equations, result, expected))
        if result["sat"]:
            model = result["model"]
            self.assertEqual(set(model), set(variables), (clauses, equations, result))
            self.assertTrue(all(type(value) is bool for value in model.values()), result)
            self.assertTrue(cnf_value(clauses, model), (clauses, equations, result))
            self.assertTrue(xor_value(equations, model), (clauses, equations, result))
        else:
            self.assertIsNone(result["model"])
        self.assert_stats(result, clauses, equations, linear_models)
        return result

    def test_all_two_variable_cnfs_with_representative_affine_systems(self):
        universe = tuple(tuple(variable * sign
                               for variable, sign in enumerate(signs, 1) if sign)
                         for signs in itertools.product((0, 1, -1), repeat=2))
        systems = [(), (((1,), 0),), (((1,), 1),),
                   (((2,), 0),), (((2,), 1),),
                   (((1, 2), 0),), (((1, 2), 1),),
                   (((1,), 0), ((2,), 0)),
                   (((1,), 0), ((2,), 1)),
                   (((1,), 1), ((2,), 0)),
                   (((1,), 1), ((2,), 1)),
                   (((), 1),)]
        for mask in range(1 << len(universe)):
            clauses = tuple(clause for position, clause in enumerate(universe)
                            if (mask >> position) & 1)
            for equations in systems:
                self.assert_matches_brute_force(clauses, equations)

    def test_random_mixed_instances(self):
        rng = random.Random(202612021407)
        for _ in range(1500):
            n = rng.randint(1, 7)
            planted = {variable: rng.randrange(2) for variable in range(1, n + 1)}
            equations = []
            for _ in range(rng.randint(0, 7)):
                support = [variable for variable in range(1, n + 1) if rng.randrange(2)]
                if rng.random() < 0.2:
                    variable = rng.randint(1, n)
                    support.extend((variable, variable))
                rhs = sum(planted[variable] for variable in support) % 2
                if rng.random() < 0.2:
                    rhs ^= 1
                equations.append((tuple(support), rhs))
            clauses = []
            for _ in range(rng.randint(0, 14)):
                support = rng.sample(range(1, n + 1), rng.randint(1, min(5, n)))
                clause = tuple(variable * rng.choice((-1, 1)) for variable in support)
                if rng.random() < 0.08:
                    clause += (rng.choice(clause),)
                if rng.random() < 0.03:
                    clause = ()
                clauses.append(clause)
            self.assert_matches_brute_force(clauses, equations)

    def test_empty_and_contradictory_inputs(self):
        for clauses, equations in [
                ((), ()), (((),), ()),
                ((), (((), 0),)), ((), (((), 1),)),
                ((), (((1,), 0), ((1,), 1))),
                (((1,), (-1,)), ()),
                (((1, -1),), ()),
                (((1, -1), (2, -2)), (((3, 3), 0),))]:
            self.assert_matches_brute_force(clauses, equations)

    def test_one_linear_particular_solution_is_not_enough(self):
        result = self.assert_matches_brute_force(((1, 2),), (((1, 2), 0),))
        self.assertTrue(result["sat"])
        self.assertEqual(result["model"], {1: True, 2: True})
        self.assertEqual(result["stats"]["initial_dimension"], 1)
        self.assertEqual(result["stats"]["initial_relevant_rank"], 1)
        self.assertEqual(result["stats"]["max_clause_rank"], 1)

    def test_constant_literals_and_correlated_falsifying_conditions(self):
        cases = [
            (((1,),), (((1,), 1),)),
            (((-1,),), (((1,), 1),)),
            (((1, -2),), (((1, 2), 0),)),
            (((1, 2),), (((1, 2), 1),)),
            (((1,), (-2,)), (((1, 2), 0),)),
            (((1, 2), (-1, -2)), (((1, 2), 0),)),
            (((1, 2, 3), (-1, 2, 3), (-2, 3)),
             (((1, 2), 0), ((2, 3), 0)))
        ]
        for clauses, equations in cases:
            self.assert_matches_brute_force(clauses, equations)

    def test_eight_fully_correlated_variables_have_clause_rank_one(self):
        clauses = (tuple(range(1, 9)),)
        equations = tuple(((1, variable), 0) for variable in range(2, 9))
        result = self.assert_matches_brute_force(clauses, equations)
        self.assertTrue(all(result["model"].values()))
        self.assertEqual(result["stats"]["initial_dimension"], 1)
        self.assertEqual(result["stats"]["initial_relevant_rank"], 1)
        self.assertEqual(result["stats"]["max_clause_rank"], 1)

    def test_eight_variables_in_four_equal_pairs_have_clause_rank_four(self):
        clauses = (tuple(range(1, 9)),)
        equations = tuple(((variable, variable + 1), 0) for variable in (1, 3, 5, 7))
        result = self.assert_matches_brute_force(clauses, equations)
        self.assertEqual(result["stats"]["initial_dimension"], 4)
        self.assertEqual(result["stats"]["initial_relevant_rank"], 4)
        self.assertEqual(result["stats"]["max_clause_rank"], 4)
        branches = result["stats"]["branches_by_rank"]
        self.assertGreaterEqual(branches.get(4, branches.get("4", 0)), 1)

    def test_irrelevant_affine_dimension_does_not_increase_relevant_rank(self):
        clauses = ((1, 2),)
        equations = tuple(((variable, variable), 0) for variable in range(3, 31))
        result = solve_affine(clauses, equations)
        self.assertTrue(result["sat"])
        self.assertEqual(set(result["model"]), set(range(1, 31)))
        self.assertTrue(cnf_value(clauses, result["model"]))
        self.assertTrue(xor_value(equations, result["model"]))
        self.assertEqual(result["stats"]["initial_dimension"], 30)
        self.assertEqual(result["stats"]["initial_relevant_rank"], 2)
        self.assertLessEqual(result["stats"]["max_depth"], 2)

    def test_repeated_variables_gapped_ids_and_generator_inputs(self):
        large = 10 ** 25 + 17
        clauses = ((3, large), (-3, 10 ** 18 + 3))
        equations = (((3, 3, large), 1), ((10 ** 18 + 3, large), 0))
        expected = self.assert_matches_brute_force(clauses, equations)
        generated = solve_affine((iter(clause) for clause in clauses),
                                 ((iter(support), rhs) for support, rhs in equations))
        self.assertEqual(generated["sat"], expected["sat"])
        self.assertTrue(cnf_value(clauses, generated["model"]))
        self.assertTrue(xor_value(equations, generated["model"]))

    def test_saved_eight_variable_residual_counterexamples(self):
        for name, clause_count, model_count in [
                ("residual-3cnf-unsat.cnf", 34, 0),
                ("residual-3cnf-sat.cnf", 36, 2)]:
            path = PROJECT_ROOT / "examples" / name
            self.assertTrue(path.is_file(), path)
            clauses = read_dimacs(path)
            self.assertEqual(len(clauses), clause_count)
            self.assertEqual(len(all_variables(clauses, ())), 8)
            self.assertEqual(sum(cnf_value(clauses, model)
                                 for model in assignments(range(1, 9))), model_count)
            self.assert_matches_brute_force(clauses)

    def test_extracted_cycle_tseitin_systems(self):
        for n in range(5, 13):
            for odd in (False, True):
                clauses, edges, charges = cycle4_tseitin(n, odd=odd)
                residual, equations = extract_xor(clauses)
                self.assertEqual(residual, ())
                result = solve_affine(residual, equations)
                self.assertEqual(result["sat"], not odd)
                if result["sat"]:
                    self.assertEqual(set(result["model"]), set(range(1, len(edges) + 1)))
                    self.assertTrue(cnf_value(clauses, result["model"]))
                    self.assertTrue(xor_value(equations, result["model"]))
                    self.assertEqual(result["stats"]["initial_dimension"], n + 1)
                else:
                    self.assertIsNone(result["model"])
                    self.assertEqual(result["stats"]["initial_dimension"], -1)
                self.assertEqual(result["stats"]["initial_relevant_rank"], 0)
                self.assertEqual(result["stats"]["max_depth"], 0)

    def test_direct_tseitin_cnf_without_xor_extraction(self):
        for n in (5, 6):
            for odd in (False, True):
                clauses, edges, charges = cycle4_tseitin(n, odd=odd)
                self.assert_matches_brute_force(clauses)


class TestClauseDecomposition(unittest.TestCase):
    def assert_decomposition(self, clause, equations):
        clause = tuple(clause)
        equations = tuple((tuple(support), rhs) for support, rhs in equations)
        variables = all_variables((clause,), equations)
        models = tuple(assignments(variables))
        linear = tuple(model for model in models if xor_value(equations, model))
        result = decompose_clause(clause, equations)
        self.assertEqual(tuple(result["variables"]), tuple(variables), result)
        self.assertIn(result["status"], {"inconsistent", "true", "false", "split"})
        branches = result["branches"]
        if not linear:
            self.assertEqual(result["status"], "inconsistent", result)
            self.assertEqual(result["dimension"], -1, result)
            self.assertEqual(len(branches), 0, result)
            return

        dimension = len(linear).bit_length() - 1
        self.assertEqual(result["dimension"], dimension, result)
        satisfied = tuple(model for model in linear if cnf_value((clause,), model))
        if len(satisfied) == len(linear):
            self.assertEqual(result["status"], "true", result)
            self.assertEqual(branches, ((),), result)
        elif not satisfied:
            self.assertEqual(result["status"], "false", result)
            self.assertEqual(result["rank"], 0, result)
            self.assertEqual(len(branches), 0, result)
        else:
            self.assertEqual(result["status"], "split", result)
            false_count = len(linear) - len(satisfied)
            rank = dimension - (false_count.bit_length() - 1)
            self.assertEqual(false_count, 1 << (dimension - rank))
            self.assertEqual(result["rank"], rank, result)
            self.assertEqual(len(branches), rank, result)
            for j, branch in enumerate(branches, 1):
                self.assertEqual(len(branch), j, result)
                branch_models = tuple(model for model in linear if xor_value(branch, model))
                self.assertEqual(len(branch_models), 1 << (dimension - j), result)

        # Check coverage AND disjointness on every assignment, including points
        # outside the original affine space.  Branches are added constraints;
        # the original equations are always conjoined again here.
        for branch in branches:
            for support, rhs in branch:
                self.assertTrue(set(support) <= set(variables), result)
                self.assertIn(rhs, (0, 1), result)
        for model in models:
            memberships = sum(xor_value(equations, model) and xor_value(branch, model)
                              for branch in branches)
            expected = int(xor_value(equations, model) and cnf_value((clause,), model))
            self.assertEqual(memberships, expected, (clause, equations, result, model))

    def test_all_two_variable_clause_and_linear_system_decompositions(self):
        clauses = tuple(tuple(variable * sign
                              for variable, sign in enumerate(signs, 1) if sign)
                        for signs in itertools.product((0, 1, -1), repeat=2))
        universe = tuple((support, rhs)
                         for support in ((), (1,), (2,), (1, 2))
                         for rhs in (0, 1))
        for mask in range(1 << len(universe)):
            equations = tuple(row for position, row in enumerate(universe)
                              if (mask >> position) & 1)
            for clause in clauses:
                self.assert_decomposition(clause, equations)

    def test_random_correlated_decompositions(self):
        rng = random.Random(314159265)
        for _ in range(500):
            n = rng.randint(1, 6)
            planted = {variable: rng.randrange(2) for variable in range(1, n + 1)}
            equations = []
            for _ in range(rng.randint(0, 7)):
                support = tuple(rng.randint(1, n) for _ in range(rng.randint(0, 8)))
                rhs = sum(planted[variable] for variable in support) % 2
                if rng.random() < 0.2:
                    rhs ^= 1
                equations.append((support, rhs))
            clause = tuple(rng.randint(1, n) * rng.choice((-1, 1))
                           for _ in range(rng.randint(0, 9)))
            self.assert_decomposition(clause, equations)


if __name__ == "__main__":
    unittest.main()
