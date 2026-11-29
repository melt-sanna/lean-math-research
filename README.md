# 数学研究档案 · Mathematics Research Archive

**项目发起人 / Project initiator · 奈**

奈提出研究目标和验收条件。Codex 完成具体选题、文献检索、推导、Lean 形式化和初稿。档案收录工作论文与复核材料，同行审阅和优先权仍待独立确认。各目录内的验收记录说明 Lean 证明的具体命题。引用时请保留出处与角色说明。[贡献与引用](CONTRIBUTIONS.md)

## 成果目录

| 成果 | 结论及边界 | PDF · Lean |
| --- | --- | --- |
| Erdős 第 287 题的例外尺度 | 反例最大分母所在的二进尺度具有零上 Banach 密度。反例最大分母本身具有零对数密度。两个结论均无条件，反例是否存在仍是公开问题。 | [论文](papers/erdos287-scales/exceptional-scales.pdf) · [主定理](papers/erdos287-scales/distribution/ExceptionalScales.lean) · [对数密度](papers/erdos287-scales/distribution/LogarithmicDensity.lean) |
| 固定有限域上的 Merino–Welsh 阈值 | 每个固定有限域上的精确乘法阈值是 x³ − 9x + 9 的最大实根。通用上界、随机二元核心与渐近估计各有在先来源。稿件给出固定域结论和下界的形式化。 | [论文](papers/finite-field-threshold/finite-field-threshold.pdf) · [主定理](papers/finite-field-threshold/FieldThreshold.lean) · [文献对照](papers/finite-field-threshold/查新记录.md) |
| 平方根规模删点集的精确自和表示 | 若有限交换群的加倍映射单射，删点数至多为群阶平方根的一个小常数倍，且任一非零平移的重叠数至多为群阶的四分之一次方，则余集有精确自和表示。 | [论文](papers/square-root-complements/square-root.pdf) · [主定理](papers/square-root-complements/SquareRoot.lean) |
| 稠密非自和集的对数改进 | 对每个充分大的模数 n，删除 $O(n^{3/5}(\log n)^{4/5})$ 个元素即可使余集没有自和表示。改进已知同一幂次结果的显式对数因子。 | [论文](papers/cyclic-sumsets/cyclic-sumsets.pdf) · [主定理](papers/cyclic-sumsets/AlonAsymptotic.lean) |
| 自和集表示中的稠密窗口 | 以平方根数量级的禁值限制所有候选表示集在各个可逆方向上的稠密等差窗口数。关于精确表示的结构结论以表示存在为前提。 | [论文](papers/cyclic-window-tests/dense-windows.pdf) · [形式化](papers/cyclic-window-tests/AlonResidual.lean) |
| 线性超梳的全长度严格对数凹性 | 回答 Galvin–Sharpe 问题 1.10(4)。对所有长度证明均匀线性超梳的强独立集计数严格对数凹，并给出可变主干权重下的开扇形根界。 | [论文](papers/hypercomb/hypercomb.pdf) · [形式化](papers/hypercomb/Hypercomb.lean) |
| GKP 三角形的四行判据 | 双边仿射二项变换只需检查前四个非平凡行。纯平移需要三行。两界都达到，并覆盖 Salas–Sokal 的问题 6.3–6.5。 | [论文](papers/gkp-transforms/four-rows.pdf) · [形式化](papers/gkp-transforms/GKP.lean) |
| 无穿孔圆盘簇多项式的负实根 | 对单位权重单层积曲线，弧多项式的每个复零点都严格为负实数。证明 Kang–Lee–Lim 修订版的圆盘猜想。Lean 证明正规化托勒密模型中的结论，几何对应引用已发表定理。 | [论文](papers/disk-lamination/disk-roots.pdf) · [根定理](papers/disk-lamination/NegativeRoots.lean) |
| 整数三步图的二距离着色 | 对互素步长 0 < r < s，精确分类步长集合 {r, s, r+s} 的二距离染色数。其 r = 1 特例回答原论文提出的一族问题。 | [论文](papers/triangular/paper.pdf) · [主定理](papers/triangular/Triangular.lean) |
| 四种最短可容许九元组的 Frobenius 数 | 对四族平移给出精确二次公式和两个初始例外。最终二次性及求值框架已有文献支持，本文的具体贡献是四族公式及全参数验证。 | [论文](papers/nonuplets/nonuplets.pdf) · [形式化](papers/nonuplets/Nonuplets.lean) |

每个项目目录包含 TeX 源码、Lean 版本、已有验证日志及文献或复验说明。Erdős 第 287 题的完整入口位于 [distribution](papers/erdos287-scales/distribution)。涉及查新的结论均限于各份记录所核对的公开文献。Erdős 第 7 题的奇覆盖研究仍在进行，完整必要条件尚待 Lean 核验。

## English index

The table links ten working papers and their Lean sources. They concern exceptional scales in Erdős problem 287, the fixed-field Merino–Welsh threshold, square-root-scale self-sum complements, a logarithmic bound for cyclic non-sumsets, dense windows in cyclic sumset roots, strict log-concavity of linear hypercombs, finite criteria for GKP transforms, negative real zeros in the unpunctured disk model, two-distance colorings of integer graphs, and Frobenius numbers of four nine-tuple families. The literature and verification notes in each package specify the scope of its result.
