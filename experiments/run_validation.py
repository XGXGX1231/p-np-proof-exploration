"""Reproduce tests and write checked research artifacts; standard library only."""

import hashlib
import io
import json
import random
import shutil
import sys
import time
import unittest
from collections import Counter
from datetime import datetime, timedelta, timezone
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from sat_lab import (cycle4_tseitin, eliminate, eval_cnf, is_blocked,
                     normalize, reduce_formula, solve, variables)


def atomic_write(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = content.encode("utf-8")
    if path.exists():
        if path.read_bytes() == data:
            return
        stamp = datetime.now(timezone(timedelta(hours=8))).strftime("%Y%m%d-%H%M%S-%f")
        shutil.copy2(path, path.with_name(path.name + ".bak-" + stamp))
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(data)
    temporary.replace(path)
    if path.read_bytes() != data:
        raise AssertionError("Read-back verification failed")


def independent_models(cnf):
    # Do not call the solver's normalization or evaluation as the oracle.
    vs = sorted({abs(lit) for c in cnf for lit in c})
    for bits in product((False, True), repeat=len(vs)):
        model = dict(zip(vs, bits))
        if all(any(model[abs(lit)] == (lit > 0) for lit in c) for c in cnf):
            yield model


def main():
    started = time.perf_counter()
    output = io.StringIO()
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    tests = unittest.TextTestRunner(stream=output, verbosity=2).run(suite)
    if not tests.wasSuccessful():
        print(output.getvalue())
        raise AssertionError("Unit tests failed; no successful report written")

    seed, cases = 20261202, 6000
    rng = random.Random(seed)
    counts = Counter()
    max_nodes = max_decisions = 0
    for i in range(cases):
        n = rng.randrange(1, 8)
        if i % 2 and n >= 3:
            m, width = rng.randrange(3 * n, 6 * n + 1), 3
        else:
            m, width = rng.randrange(0, 4 * n + 1), None
        cnf = []
        for _ in range(m):
            size = width if width is not None else rng.randrange(1, min(n, 5) + 1)
            support = rng.sample(range(1, n + 1), size)
            cnf.append(tuple(v if rng.getrandbits(1) else -v for v in support))
        if i % 31 == 0:
            cnf.append((1, -1))
        if i % 47 == 0 and cnf:
            cnf.append(cnf[0])
        if i % 101 == 0:
            cnf.append(())
        expected = next(independent_models(cnf), None)
        actual = solve(cnf)
        assert actual["sat"] == (expected is not None), (i, cnf, actual)
        if actual["sat"]:
            model = actual["model"]
            assert all(any(model[abs(l)] == (l > 0) for l in c) for c in cnf)
        counts["sat" if actual["sat"] else "unsat"] += 1
        max_nodes = max(max_nodes, actual["stats"]["nodes"])
        max_decisions = max(max_decisions, actual["stats"]["decisions"])

    from xor_blocks import extract_xor, solve_xor
    cores = []
    for vertices in range(5, 15):
        for odd in (False, True):
            cnf, edges, charges = cycle4_tseitin(vertices, odd)
            candidates = [len(eliminate(cnf, v)) for v in variables(cnf)]
            blocked = sum(is_blocked(cnf, c, l) for c in cnf for l in c)
            reduced, trace = reduce_formula(cnf)
            assert len(cnf) == 8 * vertices
            assert set(candidates) == {8 * vertices + 16}
            assert blocked == 0 and reduced == cnf and not trace
            residual, equations = extract_xor(cnf)
            assert not residual
            model = solve_xor(equations)
            assert (model is None) == odd
            if model is not None:
                assert eval_cnf(cnf, model)
            row = {
                "vertices": vertices, "variables": len(edges), "clauses": len(cnf),
                "odd_charge": odd, "blocked_literals": blocked,
                "all_candidate_clause_counts": sorted(set(candidates)),
                "local_rules_stalled": True, "extracted_equations": len(equations),
                "xor_sat": model is not None,
            }
            if vertices <= 8:
                baseline = solve(cnf)
                assert baseline["sat"] == (not odd)
                row["baseline_solver_stats"] = baseline["stats"]
            if vertices == 5:
                row["independent_model_count"] = sum(1 for _ in independent_models(cnf))
                assert row["independent_model_count"] == (0 if odd else 64)
                name = "k5-odd-unsat" if odd else "k5-even-sat"
                dimacs = "c Generated graph parity core; not a general SAT lower bound.\n"
                dimacs += f"p cnf {len(edges)} {len(cnf)}\n"
                dimacs += "".join(" ".join(map(str, c)) + " 0\n" for c in cnf)
                atomic_write(ROOT / "examples" / (name + ".cnf"), dimacs)
            cores.append(row)

    paths = sorted(list((ROOT / "src").glob("*.py"))
                   + list((ROOT / "tests").glob("*.py"))
                   + [Path(__file__).resolve()])
    hashes = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in paths}
    report = {
        "schema": 1,
        "timestamp": datetime.now(timezone(timedelta(hours=8))).isoformat(),
        "research_status": "No proof of P=NP or P!=NP; worst-case search bound remains exponential.",
        "python": sys.version.split()[0],
        "unit_tests": {"run": tests.testsRun, "failures": len(tests.failures),
                       "errors": len(tests.errors), "successful": tests.wasSuccessful()},
        "differential": {"seed": seed, "cases": cases, "counts": dict(counts),
                         "mismatches": 0, "witness_failures": 0,
                         "max_nodes": max_nodes, "max_decisions": max_decisions},
        "cores": cores, "sha256": hashes,
        "elapsed_seconds": round(time.perf_counter() - started, 6),
    }
    encoded = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    atomic_write(ROOT / "results" / "validation.json", encoded)
    atomic_write(ROOT / "results" / "unit-tests.txt", output.getvalue())
    assert json.loads((ROOT / "results" / "validation.json").read_text(encoding="utf-8")) == report
    markdown = f"""# 2026-12-02 实际验证报告

生成时间：{report['timestamp']}。Python {report['python']}，仅使用标准库。

- unittest：{tests.testsRun} 项全部通过，失败 0、错误 0。
- 固定种子 {seed} 的差分实验：{cases} 例，SAT {counts['sat']}、UNSAT {counts['unsat']}。
- 差分不一致 0，恢复见证失败 0。随机测试的真值表 oracle 独立于被测评价函数。
- 连通简单 4 正则循环图 v=5,…,14，奇偶 charge 各一组，共 {len(cores)} 个核。
- 每个核的全部单变量候选消元均使子句数从 8v 增至 8v+16；无阻塞文字，局部预处理原地停滞。
- 完整奇偶子句组提取后，GF(2) 高斯消元对所有核给出正确奇偶判定；SAT 模型逐子句核对。
- K5：偶 charge 模型数 64，奇 charge 模型数 0，由独立枚举全部 1024 个赋值核对。
- 本次随机实验最多搜索节点 {max_nodes}，最多分支决策 {max_decisions}；这些数字不构成渐近复杂度结论。

完整结构化结果及源文件 SHA-256：`validation.json`。
测试名称和运行记录：`unit-tests.txt`。
可以运行 `python experiments/run_validation.py` 重现；时间戳和耗时随运行改变。

仍未证明 P=NP 或 P≠NP。一般混合 CNF-XOR 输入的多项式算法尚未建立。
"""
    atomic_write(ROOT / "results" / "验证报告.md", markdown)
    print(json.dumps({"tests": tests.testsRun, "random_cases": cases,
                      "random_counts": dict(counts), "cores": len(cores),
                      "mismatches": 0, "seconds": report["elapsed_seconds"]}))


if __name__ == "__main__":
    main()
