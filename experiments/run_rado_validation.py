"""Reproduce polynomial Rado-core checks and exact mixed-SAT fallback tests."""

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
from affine_sat import solve_affine
from rado_sat import extend_core_model, reduce_to_rado_core, solve_rado
from run_affine_validation import oracle, original_value, read_dimacs, variables_in
from run_validation import atomic_write


def main():
    start = time.perf_counter()
    transcript = io.StringIO()
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    tests = unittest.TextTestRunner(stream=transcript, verbosity=2).run(suite)
    if not tests.wasSuccessful() or tests.skipped:
        print(transcript.getvalue())
        raise AssertionError("Integration tests failed or skipped")
    rng = random.Random(20261206)
    statuses, outcomes = Counter(), Counter()
    extension_checks = sampled_reduced = contractions = 0
    max_path = max_oracles = 0
    for case in range(4000):
        n = rng.randrange(1, 8)
        planted = {v: bool(rng.getrandbits(1)) for v in range(1, n + 1)}
        equations = []
        for _ in range(rng.randrange(n + 1)):
            support = tuple(rng.sample(range(1, n + 1), rng.randrange(n + 1)))
            rhs = (sum(planted[v] for v in support) & 1) if case % 4 else rng.getrandbits(1)
            equations.append((support, rhs))
        clauses = []
        for _ in range(rng.randrange(4 * n + 1)):
            width = 3 if case % 2 and n >= 3 else rng.randrange(1, min(4, n) + 1)
            support = rng.sample(range(1, n + 1), width)
            clauses.append(tuple(v if rng.getrandbits(1) else -v for v in support))
        if case % 113 == 0:
            clauses.append(())
        expected = oracle(clauses, equations)
        reduction = reduce_to_rado_core(clauses, equations)
        actual = solve_rado(clauses, equations)
        assert actual["sat"] == (expected is not None), (case, clauses, equations)
        if actual["sat"]:
            assert original_value(clauses, equations, actual["model"])
        statuses[reduction["status"]] += 1
        outcomes["sat" if actual["sat"] else "unsat"] += 1
        stats = reduction["stats"]
        matroid = stats.get("matroid", {})
        max_path = max(max_path, matroid.get("max_path_length", 0))
        max_oracles = max(max_oracles, matroid.get("independence_oracle_calls", 0))
        if reduction["status"] == "reduced":
            assert stats["core_clauses"] - stats["core_rank"] == stats["deficiency"]
            assert actual["stats"]["core_search"]["initial_relevant_rank"] == stats["core_rank"]
            contractions += stats["core_clauses"] < stats["active_clauses"]
            if sampled_reduced < 80:
                vs = variables_in(clauses, equations)
                models = 0
                for bits in product((False, True), repeat=len(vs)):
                    model = dict(zip(vs, bits))
                    if original_value(reduction["core_clauses"], equations, model):
                        models += 1
                        lifted = extend_core_model(clauses, equations, reduction, model)
                        assert original_value(clauses, equations, lifted)
                        assert all(lifted[v] == model[v] for v in reduction["core_variable_ids"])
                        extension_checks += 1
                assert bool(models) == (expected is not None)
                sampled_reduced += 1

    # Keep an old genuine residual core, add connected but independently
    # satisfiable constraints, and verify Gaussian extension through XOR links.
    padded = []
    for kind in ("sat", "unsat"):
        core = read_dimacs(ROOT / "examples" / ("residual-3cnf-" + kind + ".cnf"))
        for outer in (4, 12):
            clauses, equations = list(core), []
            for j in range(outer):
                p, q = 9 + 2 * j, 10 + 2 * j
                clauses.append((1, p, q))
                equations.append(((2, p, q), 0))
            reduction = reduce_to_rado_core(clauses, equations)
            result = solve_rado(clauses, equations)
            assert reduction["status"] == "reduced"
            assert result["sat"] == (kind == "sat")
            assert set(reduction["core_clauses"]) == set(core)
            assert reduction["stats"]["core_rank"] == 8
            assert len(reduction["outside_literals"]) == outer
            if result["sat"]:
                assert original_value(clauses, equations, result["model"])
            padded.append({"kind": kind, "outer_clauses": outer,
                           "variables": len(variables_in(clauses, equations)),
                           "total_clauses": len(clauses), "core_clauses": len(core),
                           "stats": result["stats"]})

    # delta=1 does not bound this reduction's rank or clause count. These
    # examples are nevertheless easy: their remaining clauses have rank one.
    circuits = []
    for dimension in (3, 6, 12):
        equations = ((tuple(range(1, dimension + 2)), 0),)
        for desired_sat in (False, True):
            values = [True] * dimension
            values.append(bool(dimension % 2) if desired_sat else not bool(dimension % 2))
            clauses = tuple((i if value else -i,)
                            for i, value in enumerate(values, 1))
            reduction = reduce_to_rado_core(clauses, equations)
            result = solve_rado(clauses, equations)
            assert reduction["status"] == "reduced"
            assert reduction["stats"]["deficiency"] == 1
            assert reduction["stats"]["core_rank"] == dimension
            assert len(reduction["core_clauses"]) == dimension + 1
            assert result["sat"] == desired_sat
            circuits.append({"dimension": dimension, "expected_sat": desired_sat,
                             "stats": result["stats"]})

    paths = sorted(list((ROOT / "src").glob("*.py"))
                   + list((ROOT / "tests").glob("*.py"))
                   + [Path(__file__).resolve(), ROOT / "experiments/run_affine_validation.py",
                      ROOT / "experiments/run_validation.py"])
    hashes = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in paths}
    report = {
        "schema": 1,
        "timestamp": datetime.now(timezone(timedelta(hours=8))).isoformat(),
        "python": sys.version.split()[0],
        "research_status": "Polynomial core reduction only; the general fallback remains exponential. No P=NP or P!=NP proof.",
        "integration_tests": {"run": tests.testsRun, "failures": len(tests.failures),
                              "errors": len(tests.errors), "skipped": len(tests.skipped),
                              "successful": tests.wasSuccessful()},
        "mixed_differential": {"seed": 20261206, "cases": 4000,
                               "outcomes": dict(outcomes), "reduction_statuses": dict(statuses),
                               "mismatches": 0, "witness_failures": 0,
                               "strict_random_core_contractions": contractions,
                               "all_models_checked_instances": sampled_reduced,
                               "core_model_extensions_checked": extension_checks,
                               "max_observed_shortest_path_length": max_path,
                               "max_observed_oracle_calls": max_oracles},
        "connected_padded_cores": padded, "deficiency_one_circuits": circuits,
        "sha256": hashes, "elapsed_seconds": round(time.perf_counter() - start, 6),
    }
    atomic_write(ROOT / "results/rado-validation.json",
                 json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    atomic_write(ROOT / "results/rado-unit-tests.txt", transcript.getvalue())
    assert json.loads((ROOT / "results/rado-validation.json").read_text(encoding="utf-8"))["sha256"] == hashes
    text = f"""# 2026-12-02 独立代表与保真核心实际验证

生成时间：{report['timestamp']}。Python {report['python']}，仅使用标准库。

- 集成测试 {tests.testsRun} 项全部通过，无失败、错误或跳过。
- 固定种子 20261206 的 4000 例混合 CNF-XOR 独立真值表差分全部一致。
- SAT {outcomes['sat']}、UNSAT {outcomes['unsat']}；错误判定 0，模型错误 0。
- 多项式阶段结果：{dict(statuses)}。其中 reduced 表示需要继续求核心，绝不表示 UNSAT。
- 对 {sampled_reduced} 个剩余核心逐一遍历全部合法共同模型，完成 {extension_checks} 次提升，
  每次均满足原 CNF、原 XOR，并保持所有核心原变量值。
- 随机集中 {contractions} 个 reduced 实例严格减少活跃子句；最大观察最短增广路径长度 {max_path}。
- 两个旧八变量核心各加 4 或 12 条通过 CNF 与 XOR 连接的外部约束后，均精确恢复原核心，
  搜索相关秩维持 8；全部 SAT/UNSAT 结果正确。
- delta=1、秩为 3、6、12 的线性回路实例仍保留 4、7、13 条核心子句，说明该削减本身
  没有仅依赖 delta 的大小界；这些单位子句实例可由线性推理高效解决，并不是时间下界。

独立测试另覆盖 4369 个小向量分组、600 个一般向量分组，以及全部组子集的亏损对拍。
完整测试名称与源码 SHA-256 见 rado-unit-tests.txt、rado-validation.json。
仿射显式覆盖的另外八项检查和数据见 affine-cover-checks.json。

核外提升与核心削减均为多项式成本；剩余搜索仍只有参数化指数界，未证明 P=NP。
"""
    atomic_write(ROOT / "results/Rado验证报告.md", text)
    print(json.dumps({"tests": tests.testsRun, "mixed_cases": 4000,
                      "outcomes": dict(outcomes), "statuses": dict(statuses),
                      "core_model_extensions": extension_checks,
                      "strict_contractions": contractions,
                      "max_shortest_path_length": max_path,
                      "mismatches": 0, "seconds": report["elapsed_seconds"]}))


if __name__ == "__main__":
    main()
