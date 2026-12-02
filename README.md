# P 与 NP 证明探索

这是以寻找一般 SAT 的确定性多项式时间算法为目标的公开研究记录。
**尚未证明 P=NP，也未证明 P≠NP。** 有限实验用于查错，不能替代任意输入上的证明。

项目包含数学推导、明确反例、可恢复满足赋值的精确求解器和可重现实验。
不主张其中标准消元、阻塞删除或奇偶编码具有文献意义上的原创性。

## 内容

- `研究进度.md`：此前各轮推导，保留适用条件及未完成命题。
- `notes/2026-12-02-elimination.md`：本轮的规模界、局部规则停滞族及复杂度审查。
- `src/xor_blocks.py`: exact complete parity-block extraction and GF(2) elimination.
- `src/sat_lab.py`：仅依赖 Python 标准库的确定性精确 SAT 实验程序。
- `tests/test_sat_lab.py`：独立编写的穷举与投影保真测试。
- `experiments/run_validation.py`：固定种子的差分实验与奇偶实例核验。
- `results/`：实际运行生成的结构化结果，不把计划运行写成已完成。

## 运行

需要 Python 3.10 或更新版本，不安装第三方依赖。

```powershell
python -m unittest discover -s tests -v
python experiments/run_validation.py
python experiments/find_residual_core.py
```

求解器包含单位传播、纯文字赋值、子句数不增的精确变量消元和阻塞子句删除。
局部规则无可用项时进行两个确定性分支，逆序恢复原公式的满足赋值。
其已证明的总体时间上界仍是 `O(2^n poly(N))`，尚无一般输入上的多项式分支数界。

## 研究边界

1. 给出紧凑表示不等于给出多项式零检验或非空判定。
2. 局部变换成本为多项式，不等于整个搜索树为多项式。
3. 限定表示模型的下界，不是一般 SAT 时间下界。
4. 程序测试与独立审查不等于 Lean 等证明助理的内核验证。

欢迎提供可复现反例、证明缺口和算法改进。公开内容应保留这些适用边界。
