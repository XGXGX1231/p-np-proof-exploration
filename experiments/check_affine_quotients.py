"""Finite checks for affine quotient obstructions; enumerator is exponential."""

import hashlib
import json
import random
import sys
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from run_validation import atomic_write


def table(clauses, n):
    return [all(any(bool(a & (1 << (abs(l) - 1))) == (l > 0) for l in c)
                for c in clauses) for a in range(1 << n)]


def is_symmetry(values, direction):
    return all(value == values[a ^ direction] for a, value in enumerate(values))


def image_rank(rows, dimension):
    image = {tuple((row & vector).bit_count() & 1 for row in rows)
             for vector in range(1 << dimension)}
    size = len(image)
    assert size and size & (size - 1) == 0
    return size.bit_length() - 1


def main():
    stars = []
    for k in range(1, 6):
        n = 2 * k + 1
        cnf = tuple((1, 2 * i + 2, 2 * i + 3) for i in range(k))
        values = table(cnf, n)
        symmetries = [h for h in range(1 << n) if is_symmetry(values, h)]
        assert sum(values) == 4 ** k + 3 ** k
        assert symmetries == [0]
        stars.append({"k": k, "variables": n, "clauses": k,
                      "models": sum(values), "translation_symmetries": symmetries,
                      "minimum_exact_affine_coordinates": n})

    universe = []
    for signs in product((0, 1, -1), repeat=2):
        universe.append(tuple((i + 1) * sign for i, sign in enumerate(signs) if sign))
    reduction_counts = {"G_sat": 0, "G_unsat": 0}
    for mask in range(1 << len(universe)):
        g = tuple(clause for i, clause in enumerate(universe) if mask & (1 << i))
        g_sat = any(table(g, 2))
        f = g + ((3,),)
        symmetry = is_symmetry(table(f, 3), 1 << 2)
        assert symmetry == (not g_sat)
        reduction_counts["G_sat" if g_sat else "G_unsat"] += 1

    rng = random.Random(20261205)
    for _ in range(1000):
        dimension = rng.randrange(0, 9)
        rows = [rng.randrange(1 << dimension) for _ in range(rng.randrange(13))]
        transform = [1 << i for i in range(dimension)]
        if dimension >= 2:
            for _ in range(3 * dimension):
                a, b = rng.sample(range(dimension), 2)
                transform[a] ^= transform[b]
        moved = []
        for row in rows:
            result = 0
            for i, transformed_row in enumerate(transform):
                if row & (1 << i):
                    result ^= transformed_row
            moved.append(result)
        assert image_rank(transform, dimension) == dimension
        assert image_rank(rows, dimension) == image_rank(moved, dimension)

    path = Path(__file__).resolve()
    report = {"schema": 1, "star_3cnf": stars,
              "symmetry_unsat_reduction_cases": 512,
              "reduction_counts": reduction_counts,
              "invertible_coordinate_checks": 1000, "seed": 20261205,
              "failures": 0,
              "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
              "scope": "Finite checks only. The explicit stabilizer enumerator is exponential, not a SAT polynomial algorithm."}
    atomic_write(ROOT / "results" / "affine-quotient-checks.json",
                 json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(report, ensure_ascii=True))


if __name__ == "__main__":
    main()
