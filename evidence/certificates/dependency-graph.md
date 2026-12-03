# Monsky 证明依赖图与逐项核对

箭头从前提指向结论。下表的“条件”指独立使用该组件时须传入的数学参数。最终题面留有原始的 IsLeast 前件。H1、H2 与 OMA.solution 没有额外假设。

| 解析稿节点 | 第四轮末的 Lean 状态 | 本轮入口及前提来源 |
|---|---|---|
| 三块系数、反向伴随 | 官方矩阵无条件，抽象块公式有条件 | NineBlocksConcrete 的 coeff_zero_of_le、coeff_recurrenceAt、coeff_phase 和初列等于 1 直接代入 officialSharp |
| 公共核、原像、核提升 | 原像与提升依赖公共核、对称性和 β 非退化 | Construct.baseOdd、nextCommon，Core.step、decomp。用已有线性原像的延拓提供全向量空间上的线性映射，方程仅在指定子空间上使用 |
| 有序核与首系数 | 次数索引已证，核的全尺度有序性缺失 | State.Odd 的 hit、cover，DegreeNext.hitNext、coverNext 和 Flags.Odd.detect。每个非零核向量的最高次都属于列表，每个列表次数有首一代表 |
| Q、β 的三角条件 | 矩阵恒等式有条件，具体全尺度实例缺失 | Core.Qlift、Flags.signRules、gamma_rule、Odd.gammaGood、Odd.nd |
| 奇层到偶层 | 条件式传递 | OldPairs.old_r、Extra.extraG、extraH → OddEven.oddEven。用 Odd.detect 从配对反推次数界和边界系数 |
| 偶层到奇层，旧核与中央块 | 条件式传递 | EvenState.Even.gamma0、Even.radNext，Central.oldNull、center |
| 偶层到奇层，外侧两项 | 只有条件引理 | Correction.correction_values → correction_equal → Cross.cross_pair，覆盖两个配对方向 |
| 对角 1、反转行后下方为 0 | 全尺度具体结构只有解析证明 | AddPairs → PairNext.pairNext → EvenOdd.evenOdd → AllStates.allStates。对任意互补截断，两边首系数之积给出边界值。严格低次时有一个系数为 0 |
| 预测行不可消 | 三个抽象块下界已证 | GoodPivots.Odd.goodRad、Even.goodRad、Odd.goodActive → Pivot.sharpBeta、sharpMid、sharpTop 的第一分量 |
| 达到预测行 | 抽象线性延拓已证 | 同三个 sharp 定理的第二分量。先选择表示所需泛函的低次数输出，再用公共像补出输入 |
| 四终端与原题精确次数 | CloseSeeds 有条件 | GoodPivots.allSharp → Bridge.word_index、seed_sharp、sharp_transport、seeds → 原 H2、H1 |
| 任意高位、零像、原三式 | R1.main 已证 H1 → H2 → 目标 | Solution.officialSharp → Monsky.Assembly.h2、h1 → OMA.solution |

## 归纳携带的数据

在尺度 p，使用 Fin p → ZMod 3。Common 记录三个算子的公共核、Q 的对称性及 X、Z、T、Y、J 的线性原像方程。β(x,y)=P(Yx,Wy)，双线性由 Y、W 和反向配对 P 的线性给出。加法传递在 AddPairs 中展开。

Odd 用三条断言代替显式基矩阵。hit 提供首一向量，cover 给出任意非零核向量的次数，pair 对一对互补截断中的任意向量给出配对值。Even 保留上一奇层和本层原像，共用前层次序。外侧抵消必须读取前两层的数据。不存在把任意特殊列都当作独立列的前提。

对 Q 取同一个 goodActive，分别应用 sharpMid 与 sharpTop 得到终端 4、7。对 β 取奇层和偶层的 goodRad 得到终端 2、6。低位在前的列表通过从尾端添加最高位来归纳。有限样本、自动机和最小支撑优化均不参与这个论证。

## 机器可读依赖

modules.tsv 列出模块名、相对路径及直接 import，顺序可用于重放。kernel-edges.tsv 记录从模块化 OMA.solution 追溯出的“使用者、被引用常量”两列，方向与上表相反。GraphAudit 利用 Lean 的 ConstantInfo.getUsedConstantsAsSet 遍历类型和证明值，仅保留名字含 Monsky 或 mo_317288 的依赖，不展开 Mathlib。图包含生成的构造子、消去子等，不把节点数当作证明数。GraphAudit 仅作外部报告，未被证明文件导入。
