# 已核对的主要来源

查阅日期：2026-12-02（Asia/Shanghai）。只以官方问题页面、作者论文及作者机构页面作本轮文献定位。

- [Clay Mathematics Institute：P vs NP](https://www.claymath.org/millennium/p-vs-np/)
  页面仍标为 **Unsolved**。本项目并未解决它。
- [弗赖堡大学：Bounded Variable Elimination](https://cca.informatik.uni-freiburg.de/bounded-variable-elimination/)
  列出 Niklas Eén、Armin Biere 的 SAT 2005 论文 *Effective Preprocessing in SAT through Variable and Clause Elimination*。
- [Järvisalo、Biere、Heule：Blocked Clause Elimination](https://www.cs.utexas.edu/~marijn/publications/BCE.pdf)
  阻塞子句删除的基础来源。
- [Järvisalo、Biere：Reconstructing Solutions after Blocked Clause Elimination](https://fmv.jku.at/papers/JaervisaloBiere-SAT10.pdf)
  §2 定义变量消元与阻塞删除；§3—4 证明单步与混合处理后逆序恢复满足赋值。

本轮将这些已知规则实现并做差分核验，不声称重新发现了全新的通用算法。
局部停滞族的证明完整写在本项目笔记；它只针对具体的局部规则组合。

## 共同 XOR 推理的文献定位

- [Laitinen、Junttila、Niemelä（2012）：Extending Clause Learning SAT Solvers with Complete Parity Reasoning](https://arxiv.org/abs/1207.0988)
  作者论文介绍 DPLL(XOR)、增量 Gauss-Jordan 推理及变量消元；本项目不把这些基本思想声称为新发现。
- [Soos（2012）：Enhanced Gaussian Elimination in DPLL-based SAT Solvers](https://easychair.org/publications/paper/j1D)
  作者论文记录搜索过程中高斯消元的增强；本轮简单分支界不宣称优于已有最优 SAT 算法。

## 独立代表、匹配与亏损

- D. J. A. Welsh，Transversal Theory and Matroids（1969），DOI: 10.4153/CJM-1969-145-0。作者论文陈述 Rado 独立代表条件及部分代表的秩条件；本项目另保存了使用的完整有限维推导。
- [Alexander Schrijver：A Course in Combinatorial Optimization](https://homepages.cwi.nl/~lex/files/dict.pdf)，作者机构提供的课程书稿，matroid intersection 与最短增广方法。
- [Stefan Szeider：On Fixed-Parameter Tractable Parameterizations of SAT](https://ac.tuwien.ac.at/files/pub/szeider-SAT-2003.pdf)，作者综述第 5 节的普通 CNF 最大 deficiency 参数结果。这里不把该结论直接推广为混合 XOR 版本。

## 加权核心原始预印本

- *Solving affine-clause satisfiability by maximum rank deficiency*，AiraXiv 2611.0031 v1，原文日期 2026-11-23，署名 OpenAI Codex 与 Yichuan Wang。
- [本轮实际阅读的四页 PDF](https://airaxiv.com/papers/pdf/2611.0031/?t=1795383815&v=1)。
- 本项目阅读正文并独立推导、实现、核验其加权和路线；未验证该来源声称的 Lean 工件、参考实现、优先权或同行评议。详见 `2026-12-02-weighted-core.md`。不把其来源署名视为本项目用户身份或机构背书。
