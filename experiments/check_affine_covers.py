"""Bounded finite checks for explicit affine covers of independent 3-ORs.

This is deliberately small exhaustive enumeration plus seeded sampling, not a
polynomial-time SAT algorithm.  Exhaustive affine enumeration is restricted
to ambient dimension <= 3, product checks to <= 3 blocks, and random sampling
to 6 coordinates, affine dimension <= 4, and at most 5000 trials.

Run: python -B experiments/check_affine_covers.py
The report is atomically saved to results/affine-cover-checks.json.
"""

import argparse
from collections import Counter
from datetime import datetime, timedelta, timezone
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import random


ROOT = Path(__file__).resolve().parents[1]
MAX_EXHAUSTIVE_AMBIENT = 3
MAX_BLOCKS = 3
MAX_RANDOM_TRIALS = 5000


def _bounded_integer(value, lower, upper, description):
    if type(value) is not int or not lower <= value <= upper:
        raise ValueError(f"{description} must be an integer in [{lower}, {upper}]")
    return value


def is_affine(points, ambient_dimension=3):
    """Check nonempty ternary XOR closure, with ambient dimension capped at 6."""
    _bounded_integer(ambient_dimension, 0, 6, "Ambient dimension")
    points = frozenset(points)
    if any(type(point) is not int or not 0 <= point < (1 << ambient_dimension)
           for point in points):
        raise ValueError("Points must be integers inside the bounded Boolean cube")
    return bool(points) and all((x ^ y ^ z) in points
                                for x in points for y in points for z in points)


def all_affine_spaces(ambient_dimension=3):
    """Inspect every nonempty subset; at n=3 this means exactly 255 subsets."""
    _bounded_integer(ambient_dimension, 0, MAX_EXHAUSTIVE_AMBIENT,
                     "Exhaustive ambient dimension")
    point_count = 1 << ambient_dimension
    spaces = []
    for mask in range(1, 1 << point_count):
        points = frozenset(point for point in range(point_count)
                           if (mask >> point) & 1)
        if is_affine(points, ambient_dimension):
            spaces.append(points)
    return tuple(spaces)


def hyperplane(normal):
    """The nonzero affine hyperplane {x in F_2^3 : normal dot x = 1}."""
    _bounded_integer(normal, 1, 7, "Three-bit nonzero normal")
    return frozenset(point for point in range(8)
                     if (normal & point).bit_count() % 2)


def containing_hyperplanes(points):
    points = frozenset(points)
    if not points or any(type(point) is not int or not 1 <= point <= 7
                         for point in points):
        raise ValueError("Supply a nonempty subset of the seven nonzero block points")
    return tuple(normal for normal in range(1, 8)
                 if points <= hyperplane(normal))


def _pack_blocks(blocks):
    return sum(block << (3 * index) for index, block in enumerate(blocks))


def model_set(block_count):
    _bounded_integer(block_count, 1, MAX_BLOCKS, "Product block count")
    return frozenset(_pack_blocks(blocks)
                     for blocks in product(range(1, 8), repeat=block_count))


def product_piece(normals):
    normals = tuple(normals)
    _bounded_integer(len(normals), 1, MAX_BLOCKS, "Product block count")
    planes = [hyperplane(normal) for normal in normals]
    return frozenset(_pack_blocks(blocks) for blocks in product(*planes))


def minimal_single_block_cover():
    target = frozenset(range(1, 8))
    covers_by_size = Counter()
    witness = None
    subsets_checked = 0
    maximum_two_plane_union = 0
    for size in range(8):
        for normals in combinations(range(1, 8), size):
            subsets_checked += 1
            union = frozenset().union(*(hyperplane(normal) for normal in normals))
            if size == 2:
                maximum_two_plane_union = max(maximum_two_plane_union, len(union))
            if union == target:
                covers_by_size[size] += 1
                if witness is None:
                    witness = list(normals)
    assert subsets_checked == 128
    assert witness is not None and len(witness) == 3
    assert maximum_two_plane_union == 6
    return {
        "subsets_checked": subsets_checked,
        "minimum_cover_size": len(witness),
        "witness_normals": witness,
        "two_plane_covers": covers_by_size[2],
        "three_plane_covers": covers_by_size[3],
        "maximum_two_plane_union": maximum_two_plane_union,
    }


def _random_six_coordinate_space(rng, dimension):
    _bounded_integer(dimension, 0, 4, "Sample affine dimension")
    linear = {0}
    # Select from an explicit bounded candidate list: there is no unbounded
    # rejection-sampling loop, even for a pathological pseudorandom stream.
    for _ in range(dimension):
        vector = rng.choice([value for value in range(1, 64) if value not in linear])
        linear |= {point ^ vector for point in tuple(linear)}
    anchor = rng.randrange(64)
    return frozenset(anchor ^ point for point in linear)


def _verify_two_block_piece(points):
    points = frozenset(points)
    assert points and is_affine(points, 6)
    target = model_set(2)
    assert points <= target
    projections = [frozenset((point >> (3 * index)) & 7 for point in points)
                   for index in range(2)]
    normals = []
    for projection in projections:
        assert 0 not in projection and is_affine(projection, 3)
        extensions = containing_hyperplanes(projection)
        assert extensions
        normals.append(extensions[0])
    enlargement = product_piece(normals)
    assert points <= enlargement <= target
    assert len(points) <= 16 and len(enlargement) == 16
    return {
        "dimension": len(points).bit_length() - 1,
        "size": len(points),
        "projection_sizes": [len(projection) for projection in projections],
        "enlargement_normals": normals,
        "enlarged_product_size": len(enlargement),
        "proper_subset_of_projection_product":
            len(points) < len(projections[0]) * len(projections[1]),
    }


def check_random_correlated_spaces(trials=1000, seed=20261202):
    _bounded_integer(trials, 1, MAX_RANDOM_TRIALS, "Random trial count")
    if type(seed) is not int:
        raise ValueError("The random seed must be an integer")
    rng = random.Random(seed)
    target = model_set(2)
    generated = Counter()
    contained = Counter()
    correlated = 0
    maximum_size = 0
    for index in range(trials):
        dimension = index % 5
        points = _random_six_coordinate_space(rng, dimension)
        generated[dimension] += 1
        assert len(points) == 1 << dimension
        if not points <= target:
            continue
        row = _verify_two_block_piece(points)
        assert row["dimension"] == dimension
        contained[dimension] += 1
        maximum_size = max(maximum_size, row["size"])
        correlated += row["proper_subset_of_projection_product"]

    # A guaranteed genuinely correlated valid piece: identical nonzero blocks
    # drawn from one four-point affine plane.  It has four points, whereas its
    # two projections have a sixteen-point Cartesian product.
    fixture_points = frozenset(point | (point << 3) for point in hyperplane(1))
    fixture = _verify_two_block_piece(fixture_points)
    assert fixture["proper_subset_of_projection_product"]
    fixture["points"] = sorted(fixture_points)
    return {
        "seed": seed,
        "trials": trials,
        "ambient_dimension": 6,
        "generated_by_dimension": {str(d): generated[d] for d in range(5)},
        "contained_by_dimension": {str(d): contained[d] for d in range(5)},
        "contained_random_spaces_checked": sum(contained.values()),
        "noncontained_random_spaces_ignored": trials - sum(contained.values()),
        "genuinely_correlated_random_spaces": correlated,
        "maximum_contained_sample_size": maximum_size,
        "size_upper_bound": 16,
        "explicit_correlated_fixture": fixture,
        "violations": 0,
        "exhaustive_six_coordinate_enumeration": False,
    }


def run_checks(trials=1000, seed=20261202):
    spaces = all_affine_spaces(3)
    dimensions = Counter(len(space).bit_length() - 1 for space in spaces)
    assert len(spaces) == 51
    assert dimensions == {0: 8, 1: 28, 2: 14, 3: 1}
    legal = [space for space in spaces if 0 not in space]
    legal_dimensions = Counter(len(space).bit_length() - 1 for space in legal)
    assert len(legal) == 35
    assert legal_dimensions == {0: 7, 1: 21, 2: 7}
    extension_counts = Counter()
    for space in legal:
        assert len(space) <= 4
        extensions = containing_hyperplanes(space)
        assert extensions
        extension_counts[len(extensions)] += 1
    assert len({hyperplane(normal) for normal in range(1, 8)}) == 7
    assert all(sum(point in hyperplane(normal) for normal in range(1, 8)) == 4
               for point in range(1, 8))

    products = []
    for block_count in range(1, MAX_BLOCKS + 1):
        target = model_set(block_count)
        degrees = Counter()
        pieces_checked = 0
        for normals in product(range(1, 8), repeat=block_count):
            piece = product_piece(normals)
            assert len(piece) == 4 ** block_count and piece <= target
            degrees.update(piece)
            pieces_checked += 1
        assert pieces_checked == 7 ** block_count
        assert set(degrees) == target
        assert set(degrees.values()) == {4 ** block_count}
        coordinate_normals = list(product((1, 2, 4), repeat=block_count))
        coordinate_cover = set().union(*(product_piece(normals)
                                         for normals in coordinate_normals))
        assert coordinate_cover == target
        products.append({
            "blocks": block_count,
            "variables": 3 * block_count,
            "target_model_count": len(target),
            "all_product_pieces_checked": pieces_checked,
            "size_of_every_product_piece": 4 ** block_count,
            "coverage_degree_in_complete_product_family": 4 ** block_count,
            "volume_lower_bound_ceiling":
                (7 ** block_count + 4 ** block_count - 1) // (4 ** block_count),
            "verified_coordinate_cover_size": len(coordinate_normals),
            "verified_coordinate_cover_union_size": len(coordinate_cover),
            "minimum_integer_cover_claimed": block_count == 1,
        })
    return {
        "schema": 1,
        "status": "Finite validation only; no proof of P=NP or P!=NP.",
        "limits": {
            "maximum_exhaustive_affine_ambient_dimension": MAX_EXHAUSTIVE_AMBIENT,
            "maximum_product_blocks": MAX_BLOCKS,
            "sample_affine_ambient_dimension": 6,
            "maximum_sample_affine_dimension": 4,
            "maximum_random_trials": MAX_RANDOM_TRIALS,
        },
        "one_block_affine_spaces": {
            "nonempty_subsets_examined": 255,
            "all_nonempty_affine_spaces": len(spaces),
            "affine_spaces_by_dimension": {str(d): dimensions[d] for d in range(4)},
            "legal_spaces_avoiding_zero": len(legal),
            "legal_spaces_by_dimension": {str(d): legal_dimensions[d] for d in range(3)},
            "maximum_legal_dimension": 2,
            "all_legal_spaces_extend_to_a_valid_hyperplane": True,
            "extension_count_histogram": {str(k): v for k, v in sorted(extension_counts.items())},
        },
        "single_block_cover": minimal_single_block_cover(),
        "product_covers": products,
        "correlated_space_samples": check_random_correlated_spaces(trials, seed),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=1000,
                        help="Seeded six-coordinate samples, from 1 to 5000")
    parser.add_argument("--seed", type=int, default=20261202)
    args = parser.parse_args()
    report = run_checks(args.trials, args.seed)
    report["timestamp"] = datetime.now(timezone(timedelta(hours=8))).isoformat()
    checked_paths = [Path(__file__).resolve(), ROOT / "tests" / "test_affine_covers.py",
                     ROOT / "notes" / "2026-12-02-affine-cover.md"]
    report["sha256"] = {
        path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in checked_paths
    }
    from run_validation import atomic_write
    destination = ROOT / "results" / "affine-cover-checks.json"
    atomic_write(destination, json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    assert json.loads(destination.read_text(encoding="utf-8")) == report
    print(json.dumps({
        "saved": destination.relative_to(ROOT).as_posix(),
        "nonempty_affine_spaces_in_three_coordinates": 51,
        "minimum_one_block_cover": report["single_block_cover"]["minimum_cover_size"],
        "product_blocks_checked": [1, 2, 3],
        "correlated_samples": report["correlated_space_samples"],
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
