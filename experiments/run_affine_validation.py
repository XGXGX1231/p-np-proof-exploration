"""Reproduce shared-affine search checks without overwriting earlier reports."""

import hashlib
import io
import json
import random
import sys
import time
import unittest
from collections import Counter
from datetime import datetime, timedelta, timezone
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from affine_sat import decompose_clause, solve_affine
from binary_xor_reduction import encode_3cnf
from sat_lab import cycle4_tseitin
from xor_blocks import extract_xor
from run_validation import atomic_write


def variables_in(clauses, equations):
    return sorted({abs(l) for c in clauses for l in c}
                  | {v for support, _ in equations for v in support})


def original_value(clauses, equations, model):
    return (all(any(model[abs(l)] == (l > 0) for l in c) for c in clauses)
            and all((sum(model[v] for v in support) & 1) == rhs
                    for support, rhs in equations))


def oracle(clauses, equations):
    # Direct original Boolean semantics; no tested Gaussian or CNF evaluator.
    variables = variables_in(clauses, equations)
    for bits in product((False, True), repeat=len(variables)):
        model = dict(zip(variables, bits))
        if original_value(clauses, equations, model):
            return model
    return None


def read_dimacs(path):
    clauses, pending = [], []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line or line[0] in "cp%":
            continue
        for token in line.split():
            if int(token):
                pending.append(int(token))
            else:
                clauses.append(tuple(pending))
                pending = []
    assert not pending
    return tuple(clauses)


def alpha(width):
    if width < 2:
        return 1.0
    low, high = 1.0, 2.0
    for _ in range(80):
        middle = (low + high) / 2
        if sum(middle ** (-j) for j in range(1, width + 1)) > 1:
            low = middle
        else:
            high = middle
    return (low + high) / 2


def main():
    started = time.perf_counter()
    output = io.StringIO()
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    checked = unittest.TextTestRunner(stream=output, verbosity=2).run(suite)
    if not checked.wasSuccessful() or checked.skipped:
        print(output.getvalue())
        raise AssertionError("Integration tests failed or unexpectedly skipped")
    rng = random.Random(20261204)
    counts = Counter()
    dimensions, relevant_ranks = Counter(), Counter()
    total_rank_checks = 0
    hardest = None
    for case in range(5000):
        n = rng.randrange(1, 9)
        planted = {v: bool(rng.getrandbits(1)) for v in range(1, n + 1)}
        equations = []
        for _ in range(rng.randrange(n + 1)):
            support = tuple(rng.sample(range(1, n + 1), rng.randrange(n + 1)))
            rhs = (sum(planted[v] for v in support) & 1) if case % 3 else rng.getrandbits(1)
            equations.append((support, rhs))
        clauses = []
        for _ in range(rng.randrange(0, 5 * n + 1)):
            width = 3 if case % 2 and n >= 3 else rng.randrange(1, min(n, 4) + 1)
            support = rng.sample(range(1, n + 1), width)
            clauses.append(tuple(v if rng.getrandbits(1) else -v for v in support))
        if case % 97 == 0:
            clauses.append(())
        if case % 31 == 0:
            clauses.append((1, -1))
        expected = oracle(clauses, equations)
        actual = solve_affine(clauses, equations)
        assert actual["sat"] == (expected is not None), (case, clauses, equations)
        if actual["sat"]:
            assert original_value(clauses, equations, actual["model"])
        stats = actual["stats"]
        assert stats["rank_drop_violations"] == 0
        assert stats["max_depth"] <= stats["initial_relevant_rank"]
        counts["sat" if actual["sat"] else "unsat"] += 1
        dimensions[stats["initial_dimension"]] += 1
        relevant_ranks[stats["initial_relevant_rank"]] += 1
        total_rank_checks += stats["rank_drop_checks"]
        if hardest is None or stats["nodes"] > hardest["stats"]["nodes"]:
            hardest = {"case": case, "seed": 20261204, "clauses": clauses,
                       "equations": equations, "expected_sat": expected is not None,
                       "stats": stats}

    # The saved pure 3-CNF cores remain general-CNF tests with no extracted XOR.
    residual_cores = []
    for kind in ("sat", "unsat"):
        path = ROOT / "examples" / ("residual-3cnf-" + kind + ".cnf")
        clauses = read_dimacs(path)
        residual, equations = extract_xor(clauses)
        assert not equations
        result = solve_affine(residual, equations)
        assert result["sat"] == (kind == "sat")
        binary, encoded_xor = encode_3cnf(clauses)
        all_variables = variables_in(binary, encoded_xor)
        used_in_cnf = {abs(l) for c in binary for l in c}
        auxiliary = [set(support) for support, _ in encoded_xor]
        assert sum(map(len, auxiliary)) == len(set().union(*auxiliary))
        assert all(len(support) == 3 and rhs == 0 for support, rhs in encoded_xor)
        assert set(all_variables) == used_in_cnf
        dimension = len(all_variables) - len(encoded_xor)
        assert dimension == 8 + 2 * len(clauses)
        residual_cores.append({"kind": kind, "clauses": len(clauses),
                               "solver_stats": result["stats"],
                               "binary_encoding_variables": len(all_variables),
                               "independent_xor_rows": len(encoded_xor),
                               "encoded_dimension_and_rho": dimension,
                               "encoded_instance_was_not_searched": True})

    rank_one_examples = []
    for blocks in (1, 6, 32):
        clauses, equations = [], []
        for block in range(blocks):
            x, y, z = (3 * block + k for k in (1, 2, 3))
            clauses.append((x, y, -z))
            equations.extend((((x, y), 0), ((x, z), 1)))
        result = solve_affine(clauses, equations)
        assert result["sat"] and original_value(clauses, equations, result["model"])
        assert result["stats"]["initial_relevant_rank"] == blocks
        assert result["stats"]["max_clause_rank"] <= 1
        assert result["stats"]["nodes"] == blocks + 1
        rank_one_examples.append({"rho": blocks, "stats": result["stats"]})

    graph_examples = []
    for vertices in range(5, 21):
        for odd in (False, True):
            clauses, _, _ = cycle4_tseitin(vertices, odd)
            residual, equations = extract_xor(clauses)
            result = solve_affine(residual, equations)
            assert result["sat"] == (not odd)
            assert result["stats"]["nodes"] == 1
            if result["sat"]:
                assert original_value(clauses, (), result["model"])
            graph_examples.append({"vertices": vertices, "odd": odd,
                                   "stats": result["stats"]})

    # First counterexample to checking only the zero-free-variable linear model.
    witness_case = solve_affine(((1, 2),), (((1, 2), 0),))
    assert witness_case["sat"] and witness_case["model"] == {1: True, 2: True}
    decomposition = decompose_clause((1, 2), (((1, 2), 0),))
    assert decomposition["rank"] == 1
    code = sorted(list((ROOT / "src").glob("*.py"))
                  + list((ROOT / "tests").glob("*.py")) + [Path(__file__).resolve()])
    hashes = {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
              for path in code}
    report = {
        "schema": 1,
        "timestamp": datetime.now(timezone(timedelta(hours=8))).isoformat(),
        "python": sys.version.split()[0],
        "research_status": "No P=NP or P!=NP proof. O(alpha_w^rho poly(N)) is exponential in general.",
        "integration_tests": {"run": checked.testsRun, "failures": len(checked.failures),
                              "errors": len(checked.errors), "skipped": len(checked.skipped),
                              "successful": checked.wasSuccessful()},
        "mixed_differential": {"seed": 20261204, "cases": 5000, "counts": dict(counts),
                               "mismatches": 0, "witness_failures": 0,
                               "rank_drop_checks": total_rank_checks,
                               "rank_drop_violations": 0,
                               "initial_dimensions": dict(sorted(dimensions.items())),
                               "initial_relevant_ranks": dict(sorted(relevant_ranks.items()))},
        "alpha_2": alpha(2), "alpha_3": alpha(3),
        "saved_residual_cores": residual_cores,
        "rank_one_examples": rank_one_examples,
        "graph_examples": graph_examples,
        "shared_witness_example": witness_case,
        "sha256": hashes,
        "elapsed_seconds": round(time.perf_counter() - started, 6),
    }
    atomic_write(ROOT / "results" / "affine-validation.json",
                 json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    atomic_write(ROOT / "results" / "affine-unit-tests.txt", output.getvalue())
    atomic_write(ROOT / "examples" / "affine-largest-observed.json",
                 json.dumps(hardest, ensure_ascii=False, indent=2) + "\n")
    assert json.loads((ROOT / "results" / "affine-validation.json").read_text(encoding="utf-8"))["sha256"] == hashes
    text = f"""# 2026-12-02 仿射分支实际验证

生成时间：{report['timestamp']}。Python {report['python']}，仅使用标准库。

- 集成测试 {checked.testsRun} 项全部通过，无失败、错误或跳过。
- 新增固定种子 20261204 的 5000 个混合 CNF-XOR 实例，与独立原赋值真值表对拍。
- SAT {counts['sat']} 例，UNSAT {counts['unsat']} 例；判定不一致 0，原模型核验失败 0。
- 逐分支全局相关秩下降检查 {total_rank_checks} 次，违反 0。
- 最大观察搜索节点数 {hardest['stats']['nodes']}，输入已保存至 examples/affine-largest-observed.json。
- 原有八变量 SAT/UNSAT 核均核验正确，不能因此推断一般输入的复杂度。
- 其二元 CNF-XOR 编码的相关秩分别为 80（36 子句）和 76（34 子句），未对这些大编码执行指数搜索。
- rho=1、6、32 的局部秩 1 实例分别只访问 2、7、33 个节点，模型全部通过原约束检查。
- v=5,…,20 的奇偶图核各两种 charge，共 {len(graph_examples)} 个；提取 XOR 后均在单节点正确判定。

新独立测试还包含 6144 个混合小实例、2304 个穷举分支分解与 500 个随机分解的互斥覆盖检查，
以及三变量 256 个全宽 CNF 子集的归约投影检查。测试名称见 affine-unit-tests.txt。
完整统计与源码 SHA-256 见 affine-validation.json。

理论上界仍为 O(alpha_w^rho poly(N))；alpha_3≈{alpha(3):.12f}。
局部秩 2 的混合类别已能表达一般 3-SAT，尚未证明其多项式算法，也未证明 P≠NP。
"""
    atomic_write(ROOT / "results" / "仿射验证报告.md", text)
    print(json.dumps({"tests": checked.testsRun, "mixed_cases": 5000,
                      "counts": dict(counts), "rank_drop_checks": total_rank_checks,
                      "graph_cases": len(graph_examples), "largest_nodes": hardest['stats']['nodes'],
                      "mismatches": 0, "seconds": report['elapsed_seconds']}))


if __name__ == "__main__":
    main()
