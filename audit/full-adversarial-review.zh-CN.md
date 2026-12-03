# Monsky `mo-317288` 独立审稿

## 1. Verdict

**L5 confirmed + L6-ready**

核验日期为 2026 年 12 月 2 日，北京时间。黄金证明在固定环境中重新通过官方检查。原题翻译和零值约定通过审查，依赖审计及独立有限计算均通过。审稿使用本地分支 `review/monsky-mo-317288`。当前会话无法核实 Sol Max 运行档位。数学新颖性仍待领域专家外审和项目确认。

## 2. Checker reproduction

| 项目 | 本轮证据 |
|---|---|
| 黄金文件 | `/workspace/scratch/14763bea6f7c/campaign/oma/proofs/mo-317288.lean`，220,560 字节 |
| SHA-256 | `44b6c726a6ab5a1d1941e18648b7302dc78d603af43e9b912b157db23ed2ced9`。源文件、两份交付副本和本轮编译副本一致 |
| 原工作树 | 本地 `main` 无首个 commit，整题 proof 未跟踪。独立审稿快照 commit 为 `94365aad311f4ac9b7b98be39583c327b884cae2` |
| Lean 与 FormalConjectures | Lean 4.33.1，编译器 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`。FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474`。独立工作树重新构建题面模块，复用固定版本的 Mathlib 缓存 |
| Left to Solve | 本轮 checker 和目录数据的 Git blob 与官方 `main` 快照 `430e492d1fe388c2d9d4b291786bfd428e786a35` 一致。单独保存脚本哈希和官方树查询 |
| 实际入口 | `tools/oma.sh check mo-317288` 解析到 `tools/check.sh proofs/mo-317288.lean .oma/verdict.json`。又显式调用一次底层 checker |
| 两次 verdict | `type=proof`、`theorem=OMA.solution`、`verdict=accepted`、`errors=[]`、`prerequisite=statements/mo-317288.lean` |
| 目标及导入 | `type_of% @OMA.S_mo_317288.main`，唯一导入 `OMAStatements.S_mo_317288`。本地题面逐字节等于 GitHub blob `d0252323ece6eb775237a02e58fa1891bbb84574` |
| 公理 | `propext`、`Classical.choice`、`Quot.sound` |
| 单文件编译 | `lake env lean -o .lake/build/lib/lean/ReviewProof.olean ReviewProof.lean` 退出 0。五条警告涉及未用变量和 simp 参数 |

原工作区当时的 `.oma/verdict.json` 为题面编译回执，上一轮整题原始回执在 `round5/logs/verdict.json`。本轮第一次隔离调用缺少长尾目录数据，补齐官方快照的目录数据后通过。日志保留了该诊断及两份新回执。 [GitHub 上游题面](https://github.com/lefttosolve2/open-math-agents/blob/bb69dbd0a893b3768c6ae6853eed2dfdf7d0c224/statements/mo-317288.lean) · [官方目标](https://lefttosolve.com/p/mo-317288)

## 3. Statement fidelity

| 原题项 | 判定 | 核对 |
|---|---|---|
| Domain | PASS | 系数为 `ZMod 3`。`InDomain` 限制所有非零系数的下标为 \(3j+1\)。零多项式因支撑为空而属于定义域，有限 exact degree 又将其排除于候选输入 |
| \(A\) | PASS | 三初值一致。指数 \(3j+1\) 除以 3 得 \(j\)，乘 \(t^3,t^9\) 使下标增加 1、3。`Abasis (j+3)` 的第二项读 \(j+1\)，第一项的 \(2=-1\) 在 \(\mathbf F_3\) 中计算。两种移位保持模 3 支撑，逐项求和推出全多项式递推 |
| \(d_{\min}\) | PASS | `degSet k` 要求原多项式的 `degree=↑k`。结果从 \(\mathbb N\cup\{-\infty\}\) 保序嵌入 \(\mathbb Z\cup\{-\infty\}\)。合法 \(k\) 有 \(t^k\) 作候选，输出次数含底元素且其有限部分良序，因而最小值存在且唯一 |
| Zero | PASS | \(A(t)=0\)、\(A(t^{10}-t^7)=0\)、\(A(t^{28}+t^{19}-t^{16}+t^{13})=0\)。三个输入均具有指定的有限次数，三个 `WithBot.map` 都将 \(\bot\) 映到 \(\bot\) |
| \(n\) 的范围 | PASS | 原帖用整数 \(n\) 参数化三个模 81 剩余类，未单列量词。合法参数为 \(n\ge0\)。即便将习惯起点读为正整数，补入的 \(n=0\) 也是由定义直接成立的边界恒等式 |
| 三式 | PASS | 左侧依次为 \(81n+1,81n+10,81n+28\)，右侧共同读取 \(d_{\min}(9n+1)\)，乘数 9、常数 \(-11,7,16\) 及相等关系均一致 |

在扩充整数上乘正数和加有限整数都保持 \(-\infty\)。\(x\mapsto9x+c\) 在所有整数上向下无界，其单调延拓只能把底元素送到底元素。第三个零值的直接展开中，\(A(t^{28})=t^{13}\)，\(A(t^{19})=t^{10}+t^{13}\)，\(A(t^{16})=t^7-t^{13}\)，\(A(t^{13})=t^7-t^{10}\)，按见证系数相加为 \(3t^{13}=0\)。另写的 Lean 文件从官方定义独立证明了全多项式递推、合法 \(k\) 的最小值存在和三次底元素映射。 [MathOverflow 原帖](https://mathoverflow.net/questions/317288) · [修订记录](https://mathoverflow.net/posts/317288/revisions)

## 4. Proof attack

| 易出错位置 | 核验 |
|---|---|
| 递推到窗口 | 写 \(A(tf(t^3))=tB(f)(t^3)\)。\(B_0=0,B_1=1,B_2=x\)，\(B_{j+3}=xB_{j+1}-x^3B_j\) 严格降次。验证移位的特征 3 幂和反转伴随的块顺序。Lean 的 `coeff_recurrenceAt`、`coeff_phase` 直接连接官方 `Abasis`。有限程序从原递推另建矩阵，逐列比对块转移 |
| 核基完备性 | `step`（2530 行）对任意三块向量给出核成员资格的充要条件。\(\beta\) 非退化先迫使最高块为零，中块才进入 \(\operatorname{rad}Q\)，低块与提升相差整个旧核的元素。`decomp`、`coverNext`、`hitNext` 分别给出完整分解、首项覆盖和首一见证。两次转移所产生的三个首项区间严格分开 |
| 核心配对 | `Odd.pair`（2273–2274 行）与 `pairNext`（4958–4977 行）使用 \(i:\mathrm{Fin}(3^\ell)\) 和 \(\bar i=3^\ell-1-i\)。两输入在同一核中，次数界分别为 \(\deg_\ell i,\deg_\ell\bar i\)。若 \(\mu\) 为两侧边界系数的乘积，结论是 \((\beta,\alpha,\delta)=(\mu,-\mu,0)\)，还保持前像配对消失和 \(LX\) 条件。`pairNext` 的三支覆盖最高位的三个值，反转同时处理最高位和低位。偶层由 `Even.goodRad` 和 `Odd.goodActive` 读取首项，四终端由 `allSharp` 取出 |
| 外侧项 | `correction_values`（4519–4543 行）要求两侧都满足 \(Db=\Delta\operatorname{old}(v)\) 和 \(Q(b,K)=0\)。`correction_X` 对顶块读得负的边界系数，`correction_rep` 将修正中块压到边界以下。两项随后分别算得 \(\mu\)。反向用 `Fin.rev_rev` 和双线性。终端 4、7 的 \(Q\) 互为转置，\(Q\) 对称。故反对角线前是 \(0-0\)，在首一基的反对角线上是 \(1-1\) |
| H2 | 归一化输入是 \(e_J+V_J\)，其中 \(V_J\) 包含所有低于 \(J\) 的列。令 \(\pi_{\ge I}\) 保留输出从第 \(I\) 行起的坐标，须排除 \(\pi_{\ge I}B(e_J)\in\pi_{\ge I}B(V_J)\)。`sharpBeta`、`sharpMid`、`sharpTop` 对任意归一化向量拆块，用 \(\operatorname{im}B=\operatorname{im}D=\operatorname{im}E=K^\perp\) 和全核成员判据处理所有可变低块，再读非零边界系数。`unavoidable_lower` 对首项为 2 的输入也取逆归一化 |
| H1 | 线性泛函在严格低于测试次数的交空间取零，因而可在子空间和上定义后延拓。边界测试非零使表示向量的目标行确定非零。`pack` 保持指定块的首一最高项。`sharp_transport` 先证明 \(J<q\) 再零延拓。`primal_mem` 构造有限和 \(f=\sum_{k\le J}c_k t^{3k+1}\)，核实 `InDomain`、\(c_J=1\)、输入次数 \(3J+1\) 与输出次数 \(3I+1\)。`h1_of_primal` 给出实际的 `degSet` 成员 |
| 全次数与零输出 | `seeds_extend` 处理高位平移，`owners` 和最小有限输出次数的唯一归属排除例外列的有限输出。`assemble` 显式处理底元素。解析稿第 8 节通过全核次数集合到达全例外字的零值 |

设 \(p=3\cdot9^\ell\)、\(q=3p\)、\(i=\deg_\ell t\)、\(j=\deg_\ell\bar t\)。四终端在归一化坐标中对应如下。

| 终端 | 最后输入列 \(J\) | 最低输出行 \(I\) | 测试 |
|---:|---|---|---|
| 2 | \(2p+i\) | \(p-1-j\) | 奇窗口 \(\beta\) |
| 4 | \(q+p+i\) | \(q-1-p-j\) | 偶窗口 \(Q\)，中输入块 |
| 6 | \(2q+i\) | \(q-1-j\) | 偶窗口 \(\beta\) |
| 7 | \(2q+p+i\) | \(2q-1-p-j\) | 偶窗口 \(Q\)，高输入块 |

8 页稿件的 SHA-256 为 `76254f6777de789e4bf612e66a2f282363ca030db26d1446c97ff51387f4a812`。第 2–9 节核对了块转移、核的充要条件、互补次数、两条不等式、平移和终端 4、7 的证书维数。稿首的形式化进度说明记录的是成稿时的状态。第 9 节的附带维数断言在本轮所测范围内也通过。

源码四次写到 `OMA.S_mo_317288.main`，都在 `type_of%` 中。17 个 `@[simp]` 规则涉及本文件的反转、索引或块坐标。独立扫描没有找到禁止构造、实例声明、选项改写、执行指令或同名替换。独立 Lean 脚本确认存储类型结构相同，沿 `OMA.solution` 的证明项查到 28,277 个传递常量，所访问的定理正文均可读。H1、H2、核心配对和外侧修正项也单独遍历。遍历与 Lean 的公理报告只得三项标准公理，无官方占位证明依赖。线性右逆只在已证的像上选择，泛函延拓以已证的相容性为前提。

## 5. Independent computation

从原题重写 Python 实现。稀疏字典实现直接用 \(t\) 指数和系数 2，复核了前 121 列。主程序以两张位图表示 \(\mathbf F_3\) 向量，降序消元保留列运算的输入坐标，随后独立构造对所有早列取 0、对目标列取 1 的对偶证书。配对和修正项通过原递推的矩阵求原像，核及根基从消元重建。

| 字长 | 奇／偶窗口 | 四终端 H1/H2 | 反对角线前 | 反对角线 |
|---:|---:|---:|---:|---:|
| 0 | 3／9 | 4 | 0 | 1 |
| 1 | 27／81 | 12 | 3 | 3 |
| 2 | 243／729 | 36 | 36 | 9 |
| 3 | 2187／6561 | 108 | 351 | 27 |

\(0\le n\le728\) 的 2,187 条原题等式、全部 160 个种子的上下界和 430 对截断配对均通过。核对了归一化列 \(J=17\ldots25\) 与 \(32\ldots40\)。只消常规列时，\(J=21\) 的余式为 \(x^{14}+2x^5\)，\(J=36\) 的余式为 \(2x^{14}+x^8\)。最高项相反，余下 \(2x^5+x^8\) 还需继续消去。完全消元给出最小次数 14 和 \(-\infty\)。

## 6. Prior art

| 来源与日期 | 对应位置 | 与三式的关系 |
|---|---|---|
| Joël Bellaïche、Chandrashekhar Khare，附录与 Anna Medvedovsky 合作，*Level 1 Hecke algebras of modular forms modulo p*，2015 | 附录 Theorem 24、Corollary 25、Example 26、Proposition 31、Lemmas 33–35 | C。给出 Hecke 代数、适配基、单项式次数及幂零信息。Example 26 的 \(m(0,2)\) 已包含本轮 \(k=28\) 零值见证。一般适配基的算子移位未给出输入与输出两层次数截断的精确秩。 [附录](https://people.brandeis.edu/~jbellaic/preprint/Heckealgebra6.pdf) · [期刊记录](https://doi.org/10.1112/S0010437X1400774X) |
| Anna Medvedovsky，*Lower bounds on dimensions of mod-p Hecke algebras*（2015）和 *Nilpotence order growth of recursion operators in characteristic p*（2017-07-31） | 学位论文 §8.3、Theorem 8.1，后文 Theorem 1、§5 | C。给出幂零增长界和 Hecke 代数的维数。三式要求一次作用在固定最高项的仿射空间上达到的精确最小次数。 [学位论文](https://people.mpim-bonn.mpg.de/medved/Mathwriting/MedvedovskyDissertation.pdf) · [arXiv](https://arxiv.org/abs/1707.09846) |
| Anna Medvedovsky，*Modular forms modulo 3 of level 1*，公开稿早于本次审稿，稿内出版日未标 | Proposition 1、Proposition 11 附近的 \(T_2\) 递推、Theorem 12 | C。给出模 3 分次、该算子的递推和某些阿贝尔模形式的公式。未见固定输入次数的完整像空间截断结论。 [作者稿](https://people.mpim-bonn.mpg.de/medved/Mathwriting/ModFormsMod3.pdf) |
| Paul Monsky，*How explain these remarkable empirical observations about mod 3 modular forms of levels 1 and 5?*，2018-09-19 | LEVEL 1、Conjecture 1 | D。同一递推的 Hecke 形式。输入指数为 \(1\bmod3\) 时，\(T_2(f(\Delta))=\Delta (Af)(\Delta)\)，由三初值和共享递推可核。原帖研究核的次数，公开了 \(n<54\) 的核序列验证。 [MathOverflow #310964](https://mathoverflow.net/questions/310964/how-explain-these-remarkable-empirical-observations-about-mod-3-modular-forms-of) |
| Tim Hickey，原题所述程序，2018-12-10 前已有 | 原帖三个猜想之后 | D。原帖报告检至 \(n=100\)。未找到独立发布的程序或全称证明。 [MathOverflow #317288](https://mathoverflow.net/questions/317288) |
| Paul Monsky，*A characteristic 2 recurrence related to U₃, with a Hecke algebra application*（2016-03-12）和 *A question about the span of a sequence of polynomials satisfying a linear recurrence*（2019-04-28） | 前者 §2，后者两个例子及作者评论 | C。使用递推、度数和线性相关性研究 Hecke 算子。给出的具体例子在特征 2。2019 年帖子另提到特征 3 的其他级别。 [arXiv](https://arxiv.org/abs/1603.03910) · [MathOverflow #330240](https://mathoverflow.net/questions/330240/a-question-about-the-span-of-a-sequence-of-polynomials-satisfying-a-linear-recur) |

本轮未定位到 A 类已有精确证明或 B 类直接推论。\(A(t^{10})\) 的次数为 4，而 \(d_{\min}(10)=-\infty\)，说明单项式次数结果无法代替所需的截断秩。原帖时间线显示 2018 年当天的两条排版评论和一次 TeX 编辑，当前公开页面无答复。检索覆盖原题及相关作者帖、arXiv 标题与全文、作者及期刊目录、GitHub 代码、公开 Lean／Isabelle／Coq／HOL 索引和 Left to Solve 的公开记录。查询包括题号、题名、三式偏移、最小次数、首项过滤、Hecke nilpotence、adapted basis、Nicolas–Serre recursion、\(T_2\) 核。Google Scholar、Semantic Scholar、MathSciNet 和 zbMATH 部分直属结果页未返回可读正文，交叉核查使用可访问的作者稿、期刊和 MaRDI 索引。 [原帖时间线](https://mathoverflow.net/posts/317288/timeline) · [MaRDI 条目](https://portal.mardi4nfdi.de/wiki/Level_1_Hecke_algebras_of_modular_forms_modulo)

## 7. Submission readiness

**Proof submission technically eligible。** 两份整题回执列出的唯一 prerequisite 是 `statements/mo-317288.lean`。#120506 于北京时间 12 月 2 日 05:45:45 合并。GitHub 缺省分支代码索引也给出与本地一致的题面 blob。#181220 于 14:51:26 创建，目前仍开放，范围是一份 R1 reduction。隔离检查目录没有放入 R1，整题通过。 [题面 PR](https://github.com/lefttosolve2/open-math-agents/pull/120506) · [Reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/181220) · [提交协议](https://lefttosolve.com/join.txt)

未发现竞争中的整题 proof PR。GitHub 按精确题号检索，命中题面 PR 和 reduction PR。Left to Solve 按 `proofs/mo-317288.lean` 路径的队列快照在 18:16:31 返回空，缺省分支按文件名和 `OMA.solution` 检索返回 0。实时题页仍显示开放。最新树的两个大目录及精确文件直读遇到限流或超时，主线无整题 proof 的判断依据是可读索引和站点状态。提交时按协议重查即时路径和队列。本轮 GitHub 操作为只读。 [问题状态](https://lefttosolve.com/p/mo-317288)

## 8. Remaining path to L6

1. 由与本项目无关、熟悉特征 3 递推或模 \(p\) Hecke 代数的数学家独立复核原题、8 页稿和 Lean 关键引理，包括全核、外侧项及与旧文献的关系。向 Monsky 或领域专家核对未发表材料有帮助，项目规则未要求原题作者签字。
2. 获准提交后，以公开整题 PR 的 checker 回执进入确认流程。当前 Review queue 要求两名合格的独立贡献者确认，24 小时无异议，随后由维护者签核。普通确认者须有至少 60 天的 GitHub 账号，并在两个不同日期有项目合并记录，最早一次距今至少三天。维护者和列名可信审稿人也符合资格。 [Review queue](https://lefttosolve.com/review)
