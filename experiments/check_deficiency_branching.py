"""Reproduce the 7-variable counterexample to strict deficiency branching.

Standard library only.  The report contains hashes of every local source used.
Saving is atomic; an identical report is verified without rewriting.  A
different existing report is preserved: use --output with a fresh path.
"""

import argparse
from collections import Counter
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import sys
import tempfile


PROJECT_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT_ROOT / "src"))
from affine_closure import close_affine, leaf_path_contradiction, merge_complementary_pairs
from affine_sat import decompose_clause
from sat_lab import solve


SOURCE_PATHS = (
    "src/affine_closure.py", "src/affine_sat.py", "src/rado_sat.py",
    "src/sat_lab.py", "src/xor_blocks.py", "tests/test_affine_closure.py",
    "experiments/check_deficiency_branching.py",
)


def source_hashes():
    return {relative: hashlib.sha256((PROJECT_ROOT / relative).read_bytes()).hexdigest()
            for relative in SOURCE_PATHS}


def cnf_value(clauses, model):
    return all(any(model[abs(literal)] == (literal > 0)
                   for literal in clause) for clause in clauses)


def collect_report():
    before_hashes = source_hashes()
    clauses = leaf_path_contradiction(3)
    parent = close_affine(clauses)
    if parent["status"] != "reduced" or parent["stats"]["final_delta"] != 1:
        raise AssertionError("Unexpected parent closure for the documented counterexample")
    original_model_count = sum(cnf_value(clauses, dict(zip(range(1, 8), values)))
                               for values in itertools.product((False, True), repeat=7))
    proper_deficiency = max(
        mask.bit_count() - len({abs(literal) for i, clause in enumerate(clauses)
                                if (mask >> i) & 1 for literal in clause})
        for mask in range((1 << len(clauses)) - 1))
    cuts = []
    delta_histogram = Counter()
    rank_histogram = Counter()
    for mask in range(1, 128):
        support = tuple(i + 1 for i in range(7) if (mask >> i) & 1)
        outcomes = []
        for rhs in (0, 1):
            equations = ((support, rhs),)
            result = close_affine(clauses, equations)
            if result["status"] != "reduced" or result["stats"]["rank1_enforcements"]:
                raise AssertionError("A documented branch unexpectedly closed or propagated")
            ranks = []
            for clause in result["clauses"]:
                decomposition = decompose_clause(clause, result["equations"])
                if decomposition["status"] != "split" or decomposition["rank"] < 2:
                    raise AssertionError("An original rank-three clause lost more than one rank")
                ranks.append(decomposition["rank"])
            delta = result["stats"]["final_delta"]
            if not 1 <= delta <= 2:
                raise AssertionError("Unexpected deficiency outside the proved interval")
            delta_histogram[delta] += 1
            rank_histogram.update(ranks)
            outcomes.append({"rhs": rhs, "status": result["status"], "delta": delta,
                             "rank1_enforcements": result["stats"]["rank1_enforcements"],
                             "remaining_clauses": len(result["clauses"]),
                             "remaining_clause_ranks": ranks})
        cuts.append({"mask": mask, "support": support, "outcomes": outcomes})

    family = []
    for depth in range(1, 7):
        member = leaf_path_contradiction(depth)
        baseline = solve(member)
        merged = merge_complementary_pairs(member)
        if baseline["sat"] or baseline["stats"]["decisions"] != 0 or merged != ((),):
            raise AssertionError("This family should yield to the older exact local rules")
        record = {"depth": depth, "variables": (1 << depth) - 1,
                  "clauses": len(member), "width": depth,
                  "old_solver_sat": baseline["sat"],
                  "old_solver_branch_decisions": baseline["stats"]["decisions"],
                  "complement_pair_merge_result": merged}
        if depth >= 2:
            # t=h-2 independent restrictions are still too few for rank-one
            # propagation.  The proof covers arbitrary consistent restrictions.
            equations = tuple(((variable,), variable % 2)
                              for variable in range(1, depth - 1))
            closed = close_affine(member, equations)
            if closed["status"] != "reduced" or closed["stats"]["rank1_enforcements"]:
                raise AssertionError("Codimension barrier check failed")
            record.update(codimension=len(equations), closed_status=closed["status"],
                          closed_delta=closed["stats"]["final_delta"],
                          rank1_enforcements=closed["stats"]["rank1_enforcements"])
        family.append(record)

    expected_histogram = {1: 42, 2: 212}
    if dict(delta_histogram) != expected_histogram or original_model_count or proper_deficiency:
        raise AssertionError("The exhaustive report differs from the independently proved example")
    if source_hashes() != before_hashes:
        raise RuntimeError("A source changed during the experiment; rerun on a stable checkout")
    return {
        "schema_version": 1,
        "experiment": "rank-one-saturation-and-rado-core-deficiency-branching",
        "python_version": platform.python_version(),
        "source_sha256": before_hashes,
        "interface": "decision_and_measurement_only_no_original_model_lifting",
        "parent": {"depth": 3, "clauses": clauses, "variables": 7,
                   "status": parent["status"], "delta": parent["stats"]["final_delta"],
                   "original_model_count": original_model_count,
                   "maximum_proper_subset_deficiency": proper_deficiency},
        "summary": {"nonzero_linear_functionals": len(cuts), "branches": 2 * len(cuts),
                    "all_branches_reduced": True, "rank1_enforcements": 0,
                    "delta_histogram": {str(k): v for k, v in sorted(delta_histogram.items())},
                    "remaining_clause_rank_histogram": {
                        str(k): v for k, v in sorted(rank_histogram.items())},
                    "any_split_with_both_children_rejected_or_lower_delta": any(
                        all(outcome["status"] == "unsat" or outcome["delta"] < 1
                            for outcome in cut["outcomes"]) for cut in cuts),
                    "weak_plus_one_bound_sharp": True,
                    "p_equals_np_proved": False, "delta_fpt_ruled_out": False},
        "all_linear_splits": cuts,
        "bounded_family_checks": family,
    }


def save_atomically(path, report):
    path = Path(path).resolve()
    encoded = (json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if path.exists():
        if path.read_bytes() != encoded:
            raise FileExistsError("Preserving a different existing report; choose a fresh --output path")
        return "verified_identical_existing_report"
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(mode="wb", dir=path.parent,
                                         prefix=path.name + ".", suffix=".tmp",
                                         delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(encoded)
            stream.flush()
            os.fsync(stream.fileno())
        if path.exists():
            raise FileExistsError("Output appeared while writing; existing report preserved")
        os.replace(temporary, path)
        temporary = None
        if path.read_bytes() != encoded:
            raise AssertionError("Saved report did not match its verified in-memory data")
        return "atomically_saved_and_verified"
    finally:
        if temporary is not None and temporary.exists():
            temporary.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=PROJECT_ROOT / "results" / "deficiency-branching.json")
    arguments = parser.parse_args()
    report = collect_report()
    operation = save_atomically(arguments.output, report)
    path = arguments.output.resolve()
    print(json.dumps({"output": str(path), "operation": operation,
                      "report_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                      "summary": report["summary"]}, ensure_ascii=False))


if __name__ == "__main__":
    main()
