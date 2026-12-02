# P 与 NP 证明探索

这是以寻找一般 SAT 的确定性多项式时间算法为目标的公开研究记录。
**尚未证明 P=NP，也未证明 P≠NP。** 有限实验用于查错，不能替代任意输入上的证明。

项目包含数学推导、明确反例、可恢复满足赋值的精确求解器和可重现实验。
不主张其中标准消元、阻塞删除或奇偶编码具有文献意义上的原创性。

## 内容

- `研究进度.md`：此前各轮推导，保留适用条件及未完成命题。
- `notes/2026-12-02-elimination.md`：本轮的规模界、局部规则停滞族及复杂度审查。
- `src/xor_blocks.py`：完整奇偶子句组的精确提取和 GF(2) 高斯消元。
- `src/boolean_sum.py`：按亏损参数求加权布尔和，含奇异插值与多项式空间级数计算。
- `src/weighted_sat.py`：单侧随机 SAT 见证搜索；全零返回 unknown，显式 exact 包装使用旧指数回退。
- `src/affine_closure.py`：秩 1 与 Rado 闭包测量、亏损分支反例，不提供原模型恢复接口。
- `src/rado_sat.py`：多项式独立代表搜索、保真残余核心和高斯模型提升。
- `src/affine_sat.py`：保留共同线性见证的精确仿射分支，含原模型与秩下降检查。
- `src/binary_xor_reduction.py`：3-CNF 到二元 CNF 与三元 XOR 的投影保真归约。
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
python experiments/run_affine_validation.py
python experiments/check_affine_quotients.py
python experiments/check_affine_covers.py
python experiments/run_rado_validation.py
python experiments/check_deficiency_branching.py
python experiments/check_weighted_identity.py
python experiments/run_weighted_validation.py
```

求解器包含单位传播、纯文字赋值、子句数不增的精确变量消元和阻塞子句删除。
局部规则无可用项时进行两个确定性分支，逆序恢复原公式的满足赋值。
其已证明的总体时间上界仍是 `O(2^n poly(N))`，尚无一般输入上的多项式分支数界。

另一个混合求解器的已证明上界为 `O(alpha_w^rho poly(N))`，其中 rho 为全部 CNF 文字在线性解空间中的全局变化秩，alpha_3 约为 1.839286755。一般输入的 rho 未被证明为对数规模，所以该算法仍是指数上界。单纯换高斯坐标不降低 rho；精确语义商的识别成本也不能忽略，证明与反例见 `notes/2026-12-02-affine-quotients.md`。

独立代表方法可以多项式构造部分输入的 SAT 模型，或者把问题削减到可恢复模型的剩余核心；随后只搜索核心，当前总界为 `poly(N)+O(alpha_w^r_core poly(N))`。代表不足表示仍需求解，不能据此判 UNSAT。正亏损核心的秩尚无一般小参数界。显式仿射并覆盖的片数障碍及共享表示边界见 `notes/2026-12-02-affine-cover.md`。

加权核心路线在独立均匀抽样假设下，以 `O(2^k poly(L) log(1/epsilon))` 时间和多项式空间搜索 SAT 见证，k 是最大秩亏损。所有返回模型均核验原约束；全零评价仅报告 unknown。显式固定 seed 只是实验重现，不能证明去随机化；一般输入的 k 也尚无对数界。原始预印本出处及项目内独立推导见 `notes/2026-12-02-weighted-core.md`。

## 研究边界

1. 给出紧凑表示不等于给出多项式零检验或非空判定。
2. 局部变换成本为多项式，不等于整个搜索树为多项式。
3. 限定表示模型的下界，不是一般 SAT 时间下界。
4. 程序测试与独立审查不等于 Lean 等证明助理的内核验证。

欢迎提供可复现反例、证明缺口和算法改进。公开内容应保留这些适用边界。
