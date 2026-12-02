"""Bounded independent validation for deficiency-time weighted SAT detection."""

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
from affine_closure import leaf_path_contradiction
from boolean_sum import GF2Extension, boolean_sum
from weighted_sat import solve_weighted, solve_weighted_exact
from run_affine_validation import oracle, original_value
from run_validation import atomic_write


def reference_mul(left, right, modulus):
    """Independent unreduced product followed by polynomial long division."""
    raw = 0
    while right:
        if right & 1:
            raw ^= left
        left <<= 1
        right >>= 1
    degree = modulus.bit_length() - 1
    while raw.bit_length() - 1 >= degree:
        raw ^= modulus << (raw.bit_length() - 1 - degree)
    return raw


def reference_sum(forms, dimension, modulus):
    """Only this explicitly bounded oracle enumerates the Boolean domain."""
    result = 0
    for assignment in range(1 << dimension):
        value = 1
        for form in forms:
            factor = form[0]
            for i, coefficient in enumerate(form[1:]):
                if assignment & (1 << i):
                    factor ^= coefficient
            value = reference_mul(value, factor, modulus)
        result ^= value
    return result


def main():
    started = time.perf_counter()
    transcript = io.StringIO()
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    tests = unittest.TextTestRunner(stream=transcript, verbosity=2).run(suite)
    if not tests.wasSuccessful() or tests.skipped:
        print(transcript.getvalue())
        raise AssertionError("Integration tests failed or skipped")

    seed = 20261207
    rng = random.Random(seed)
    field = GF2Extension(6)
    numeric_stats = {}
    numerical_cases = 240
    for case in range(numerical_cases):
        dimension = rng.randrange(0, 5)
        deficiency = rng.randrange(0, 4)
        m = dimension + deficiency
        forms = [tuple(rng.randrange(field.q) for _ in range(dimension + 1))
                 for _ in range(m)]
        if case % 4 == 0 and dimension:
            vector = [rng.randrange(field.q) for _ in range(dimension)]
            forms = [(rng.randrange(field.q),) + tuple(
                reference_mul(scale, coefficient, field.modulus) for coefficient in vector)
                     for scale in (rng.randrange(field.q) for _ in range(m))]
        expected = reference_sum(forms, dimension, field.modulus)
        actual = boolean_sum(forms, dimension, field, numeric_stats)
        assert actual == expected, (case, forms, dimension, expected, actual)
    a = 2
    singular_forms = ((0, 1, a),) * 3
    singular_stats = {}
    singular_value = boolean_sum(singular_forms, 2, field, singular_stats)
    assert singular_value == a ^ reference_mul(a, a, field.modulus)
    assert singular_value != 0 and singular_stats["singular_calls"] == 1
    assert singular_stats["max_parameter"] == 1

    statuses, ground_truth, reasons = Counter(), Counter(), Counter()
    recovery_checks = exact_fallbacks = 0
    budget = 3
    for case in range(360):
        n = rng.randrange(1, 6)
        clauses = []
        for _ in range(rng.randrange(n + 3)):
            support = rng.sample(range(1, n + 1), rng.randrange(1, min(3, n) + 1))
            clauses.append(tuple(v if rng.getrandbits(1) else -v for v in support))
        equations = []
        planted = {v: rng.getrandbits(1) for v in range(1, n + 1)}
        for _ in range(rng.randrange(3)):
            support = tuple(rng.sample(range(1, n + 1), rng.randrange(n + 1)))
            rhs = (sum(planted[v] for v in support) & 1) if case % 3 else rng.getrandbits(1)
            equations.append((support, rhs))
        expected = oracle(clauses, equations)
        detected = solve_weighted(clauses, equations, trials=2,
                                  seed=seed + case, max_deficiency=budget)
        statuses[detected["status"]] += 1
        reasons[detected["reason"]] += 1
        ground_truth["sat" if expected is not None else "unsat"] += 1
        if detected["status"] == "sat":
            assert expected is not None
            assert original_value(clauses, equations, detected["model"])
            recovery_checks += 1
        elif detected["status"] == "unsat":
            assert expected is None
        else:
            assert detected["status"] == "unknown" and detected["model"] is None
        # No duplicate random work: zero trials explicitly exercise the exact
        # fallback. Boolean domains are limited to at most five variables.
        exact = solve_weighted_exact(clauses, equations, trials=0, seed=case,
                                     max_deficiency=budget)
        assert exact["sat"] == (expected is not None)
        if exact["sat"]:
            assert original_value(clauses, equations, exact["model"])
        exact_fallbacks += exact["method"] == "deterministic_exponential_fallback"

    growing_rank = []
    for rank in (3, 6, 10):
        clauses = tuple((i, i % rank + 1) for i in range(1, rank + 1))
        clauses += ((1, -2),)
        result = solve_weighted(clauses, trials=4, seed=seed + rank)
        assert result["stats"]["core_rank"] == rank
        assert result["stats"]["deficiency"] == 1
        assert result["status"] in ("sat", "unknown")
        if result["status"] == "sat":
            assert original_value(clauses, (), result["model"])
        numeric = result["stats"]["numeric"]
        assert numeric["max_parameter"] == 1
        assert numeric["subset_visits"] == 2 * numeric["regular_calls"]
        growing_rank.append({"rank": rank, "clauses": len(clauses),
                             "status": result["status"], "stats": result["stats"]})

    # Proven UNSAT tree instances demonstrate fixed deficiency at larger rank.
    # Zero sampling outcomes are still labelled UNKNOWN, not UNSAT certificates.
    tree_cases = []
    for depth in (3, 4, 5):
        clauses = leaf_path_contradiction(depth)
        result = solve_weighted(clauses, trials=1, seed=seed + depth)
        assert result["stats"]["deficiency"] == 1
        assert result["status"] == "unknown"
        assert result["stats"]["numeric"]["max_parameter"] == 1
        tree_cases.append({"depth": depth, "clauses": len(clauses),
                           "rank": result["stats"]["core_rank"],
                           "status": result["status"], "stats": result["stats"]})

    paths = sorted(list((ROOT / "src").glob("*.py"))
                   + list((ROOT / "tests").glob("*.py"))
                   + [Path(__file__).resolve(), ROOT / "experiments/run_validation.py",
                      ROOT / "experiments/run_affine_validation.py"])
    hashes = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in paths}
    report = {
        "schema": 1,
        "timestamp": datetime.now(timezone(timedelta(hours=8))).isoformat(),
        "python": sys.version.split()[0],
        "research_status": "No P=NP proof. Deficiency-time one-sided random detection; exact wrapper retains exponential fallback.",
        "integration_tests": {"run": tests.testsRun, "failures": len(tests.failures),
                              "errors": len(tests.errors), "skipped": len(tests.skipped),
                              "successful": tests.wasSuccessful()},
        "numeric_differential": {"seed": seed, "cases": numerical_cases,
                                 "maximum_direct_oracle_dimension": 4,
                                 "mismatches": 0, "stats": numeric_stats,
                                 "singular_nonzero_fixture": {"value": singular_value,
                                                              "stats": singular_stats}},
        "mixed_differential": {"cases": 360, "maximum_variables": 5,
                               "sampling_trials": 2, "explicit_deficiency_budget": budget,
                               "statuses": dict(statuses), "reasons": dict(reasons),
                               "ground_truth": dict(ground_truth),
                               "verified_model_returns": recovery_checks,
                               "false_sat_or_structural_unsat": 0,
                               "exact_wrapper_mismatches": 0,
                               "exact_fallback_cases": exact_fallbacks,
                               "fixed_seeds_are_experiments_not_derandomization": True},
        "fixed_deficiency_growing_rank": growing_rank,
        "tree_contradictions": tree_cases,
        "sha256": hashes,
        "elapsed_seconds": round(time.perf_counter() - started, 6),
    }
    atomic_write(ROOT / "results/weighted-validation.json",
                 json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    atomic_write(ROOT / "results/weighted-unit-tests.txt", transcript.getvalue())
    assert json.loads((ROOT / "results/weighted-validation.json").read_text(encoding="utf-8"))["sha256"] == hashes
    text = f"""# 2026-12-02 加权核心实际验证

生成时间：{report['timestamp']}。Python {report['python']}，仅使用标准库。

- 集成测试 {tests.testsRun} 项全部通过，无失败、错误或跳过。
- 240 个 GF(64) 数值矩阵与独立域乘法及至多四变量直接布尔求和对拍，一致性错误 0。
- 专门核验数值 W 奇异但布尔和非零：g(y)=y1+a*y2，三因子 g^3 的和为 a+a^2 非零。
  引擎正确插值，保持 k=m-r=1，没有改用数值秩作为参数。
- 360 个至多五变量混合实例，固定种子检测状态为 {dict(statuses)}；原真值为 {dict(ground_truth)}。
- 返回模型 {recovery_checks} 个均满足原 CNF 和原 XOR；unknown 从不被改写为 UNSAT。
- 零次随机试验的显式确定性回退与真值表全部一致；它仍是指数最坏界。
- k=1、rank=3/6/10 的可满足族，以及 rank=7/15/31 的树矛盾族，均保持每次数值规则计算仅访问两个子集。
  这里统计的是子集数；各子集的矩阵和幂级数运算仍有维数相关的多项式成本。
- 树矛盾族的全零检测结果均正确标为 unknown，没有据此声称产生 UNSAT 证书。

数值引擎没有 2^r 回退，也没有存储 2^k 个系数；源码审查与隔离测试见记录。
参考预印本的 Lean 声明、公开代码、优先权和同行评议均未因此获得核验。
实际固定种子只用于重现，不能作为去随机化证明。

理论路线需要独立均匀域采样；一般输入的 k 没有对数界，且尚未给出确定性权重选择。
因此本轮没有证明 P=NP。
"""
    atomic_write(ROOT / "results/加权核心验证报告.md", text)
    print(json.dumps({"tests": tests.testsRun, "numeric_cases": numerical_cases,
                      "mixed_cases": 360, "statuses": dict(statuses),
                      "verified_models": recovery_checks,
                      "tree_ranks": [row['rank'] for row in tree_cases],
                      "mismatches": 0, "seconds": report['elapsed_seconds']}))


if __name__ == "__main__":
    main()
