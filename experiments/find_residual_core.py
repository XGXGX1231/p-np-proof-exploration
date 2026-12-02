"""Find reproducible 3-CNF examples missed by local rules and XOR blocks."""

import hashlib
import json
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from sat_lab import normalize, reduce_formula, solve
from xor_blocks import extract_xor
from run_validation import atomic_write, independent_models


def main():
    seed = 20261203
    rng = random.Random(seed)
    found = {}
    attempted = 0
    for attempted in range(1, 1001):
        raw = []
        for _ in range(36):
            support = rng.sample(range(1, 9), 3)
            raw.append(tuple(v if rng.getrandbits(1) else -v for v in support))
        cnf = normalize(raw)
        residual, equations = extract_xor(cnf)
        if equations:
            continue
        reduced, trace = reduce_formula(cnf)
        if trace or reduced != cnf:
            continue
        models = list(independent_models(cnf))
        name = "sat" if models else "unsat"
        if name in found:
            continue
        actual = solve(cnf)
        assert actual["sat"] == bool(models)
        assert actual["stats"]["decisions"] > 0
        path = ROOT / "examples" / ("residual-3cnf-" + name + ".cnf")
        dimacs = f"c Seed {seed}, attempt {attempted}; independently enumerated 256 assignments.\n"
        dimacs += f"p cnf 8 {len(cnf)}\n"
        dimacs += "".join(" ".join(map(str, clause)) + " 0\n" for clause in cnf)
        atomic_write(path, dimacs)
        found[name] = {
            "attempt": attempted, "variables": 8, "clauses": len(cnf),
            "width": 3, "model_count": len(models),
            "local_rules_stalled": True, "extracted_xor_equations": 0,
            "solver_stats": actual["stats"],
            "example": path.relative_to(ROOT).as_posix(),
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        }
        if len(found) == 2:
            break
    report = {"seed": seed, "attempted": attempted, "examples": found,
              "found_both": len(found) == 2,
              "claim": "Finite counterexamples to completeness of these syntactic rules only; no general SAT lower bound."}
    atomic_write(ROOT / "results" / "residual-cores.json",
                 json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(report, ensure_ascii=True))


if __name__ == "__main__":
    main()
