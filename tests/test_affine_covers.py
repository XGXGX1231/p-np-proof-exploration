"""Bounded independent regression checks for the affine-cover experiment."""

from itertools import combinations, product
from pathlib import Path
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
from check_affine_covers import (
    all_affine_spaces, check_random_correlated_spaces, containing_hyperplanes,
    hyperplane, is_affine, minimal_single_block_cover, model_set, product_piece,
    run_checks,
)


class TestAffineCovers(unittest.TestCase):
    def test_all_51_three_coordinate_affine_spaces(self):
        spaces = all_affine_spaces(3)
        self.assertEqual(len(spaces), 51)
        self.assertEqual(len(set(spaces)), 51)
        dimensions = [len(space).bit_length() - 1 for space in spaces]
        self.assertEqual([dimensions.count(d) for d in range(4)], [8, 28, 14, 1])
        # Independent fixed-anchor affine test on every nonempty subset.
        expected = set()
        for mask in range(1, 256):
            points = frozenset(point for point in range(8) if mask & (1 << point))
            anchor = min(points)
            translated = {point ^ anchor for point in points}
            if all((x ^ y) in translated for x in translated for y in translated):
                expected.add(points)
        self.assertEqual(set(spaces), expected)

    def test_legal_block_pieces_enlarge_to_valid_hyperplanes(self):
        legal = [space for space in all_affine_spaces(3) if 0 not in space]
        self.assertEqual(len(legal), 35)
        for space in legal:
            self.assertLessEqual(len(space), 4)
            extensions = containing_hyperplanes(space)
            self.assertTrue(extensions)
            for normal in extensions:
                self.assertTrue(space <= hyperplane(normal))
        self.assertEqual(len({hyperplane(a) for a in range(1, 8)}), 7)
        for point in range(1, 8):
            self.assertEqual(sum(point in hyperplane(a) for a in range(1, 8)), 4)

    def test_single_block_exact_cover_is_three_not_volume_lower_bound(self):
        target = set(range(1, 8))
        for first, second in combinations(range(1, 8), 2):
            self.assertEqual(len(hyperplane(first) | hyperplane(second)), 6)
        self.assertEqual(hyperplane(1) | hyperplane(2) | hyperplane(4), target)
        result = minimal_single_block_cover()
        self.assertEqual(result["subsets_checked"], 128)
        self.assertEqual(result["minimum_cover_size"], 3)
        self.assertEqual(result["two_plane_covers"], 0)
        self.assertEqual(result["three_plane_covers"], 28)
        self.assertEqual((7 + 4 - 1) // 4, 2)

    def test_all_product_pieces_and_explicit_coordinate_covers(self):
        for blocks in (1, 2, 3):
            target = model_set(blocks)
            self.assertEqual(len(target), 7 ** blocks)
            for normals in product(range(1, 8), repeat=blocks):
                piece = product_piece(normals)
                self.assertEqual(len(piece), 4 ** blocks)
                self.assertTrue(piece <= target)
                for point in piece:
                    self.assertTrue(all((point >> (3 * i)) & 7 for i in range(blocks)))
            witness = set().union(*(product_piece(normals)
                                    for normals in product((1, 2, 4), repeat=blocks)))
            self.assertEqual(witness, target)

    def test_genuine_cross_block_affine_correlations_are_allowed(self):
        diagonal = frozenset(point | (point << 3) for point in (1, 3, 5, 7))
        self.assertTrue(is_affine(diagonal, 6))
        self.assertTrue(diagonal <= model_set(2))
        self.assertEqual(len(diagonal), 4)
        first = {(point & 7) for point in diagonal}
        second = {point >> 3 for point in diagonal}
        self.assertEqual(len(first) * len(second), 16)
        self.assertTrue(diagonal < product_piece((1, 1)))

    def test_seeded_six_coordinate_sampling_is_bounded_and_reproducible(self):
        result = check_random_correlated_spaces(100, 20261202)
        self.assertEqual(result, check_random_correlated_spaces(100, 20261202))
        self.assertEqual(result["trials"], 100)
        self.assertEqual(sum(result["generated_by_dimension"].values()), 100)
        self.assertEqual(result["ambient_dimension"], 6)
        self.assertLessEqual(result["maximum_contained_sample_size"], 16)
        self.assertEqual(result["violations"], 0)
        self.assertFalse(result["exhaustive_six_coordinate_enumeration"])
        self.assertTrue(result["explicit_correlated_fixture"]["proper_subset_of_projection_product"])
        self.assertGreater(result["contained_random_spaces_checked"], 0)

    def test_combined_report_states_only_verified_small_cases(self):
        report = run_checks(trials=50, seed=5)
        self.assertEqual(report["one_block_affine_spaces"]["all_nonempty_affine_spaces"], 51)
        self.assertEqual(report["single_block_cover"]["minimum_cover_size"], 3)
        products = report["product_covers"]
        self.assertEqual([row["volume_lower_bound_ceiling"] for row in products], [2, 4, 6])
        self.assertEqual([row["verified_coordinate_cover_size"] for row in products], [3, 9, 27])
        self.assertEqual([row["verified_coordinate_cover_union_size"] for row in products], [7, 49, 343])
        self.assertEqual([row["minimum_integer_cover_claimed"] for row in products], [True, False, False])
        self.assertEqual(report["limits"]["maximum_exhaustive_affine_ambient_dimension"], 3)

    def test_explicit_limits_reject_accidental_large_enumeration(self):
        for ambient in (-1, 4, 6, True):
            with self.assertRaises(ValueError):
                all_affine_spaces(ambient)
        for blocks in (0, 4, 20):
            with self.assertRaises(ValueError):
                model_set(blocks)
        for normals in ((), (1, 1, 1, 1), (0,), (8,)):
            with self.assertRaises(ValueError):
                product_piece(normals)
        for trials in (0, 5001, -1, True):
            with self.assertRaises(ValueError):
                check_random_correlated_spaces(trials)
        with self.assertRaises(ValueError):
            is_affine((64,), 6)
        self.assertFalse(is_affine((), 3))


if __name__ == "__main__":
    unittest.main()
