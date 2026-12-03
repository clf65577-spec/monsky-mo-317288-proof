# 开放数学研究账本 · 2026-12-02

## 第六轮 · 2026-12-02 · 整题提交检查点

续查上游 ec57659d558b4068b8931dffed24ebdb8a5cac29，13 项一致。北京时间 19:38:42 的精确路径队列为空。用户已完成 GitHub 设备授权，但 Work 的网络策略中断了 CLI 登录后的 API 访问，未写入登录状态。连接器仍返回 403，上游比较页多次超时。再次查询未见新 PR。黄金提交和归约均未修改。

- **FACT** 独立 AI 审稿证据包给出 L5 confirmed + L6-ready。审稿报告注明不能核实具体运行档位。未改动审稿分支或归约 PR。尚缺独立外部人员与项目确认。
- **PROVED** 在独立工作副本把题面纳入 Git 跟踪，oma.sh check 和直接 tools/check.sh 均接受 OMA.solution。唯一前置是 statements/mo-317288.lean，公理仅 propext、Classical.choice、Quot.sound。
- **COMPUTED** 上游快照 d53e6f7baa0c809a2b1d5a566f59c1c13b69d44c 的题面、脚本和目录数据等 13 个文件均匹配。主分支未含整题证明或 R1。GitHub 题号检索只见 #181220，已从 Git 回读该 PR 只新增 R1。Left to Solve 该证明路径队列无竞争者。
- **EXTERNAL** [独立分支的提交](https://github.com/clf65577-spec/open-math-agents/commit/4a247832b9c5c1381c9ed831377a965f261333d0) 只增加 proofs/mo-317288.lean。已从 fork 回读 220560 字节，比对一致，SHA-256 为 44b6c726a6ab5a1d1941e18648b7302dc78d603af43e9b912b157db23ed2ced9。上游 PR 创建时连接器返回权限错误，网页比较页多次超时或返回 500。此检查点尚无整题 PR 或公开验收。续办时复用分支 monsky-mo-317288-whole-44b6c726，重新查竞争和分支已有 PR。英文审稿材料见 monsky-human-review.zip。

## 第五轮 · 2026-12-02 · Monsky 整题 L4

- **PROVED** 固定环境的官方 checker 验收了独立单文件 `proofs/mo-317288.lean`。目标 `type_of% @OMA.S_mo_317288.main`，定理 `OMA.solution`。原 R1 的 H2、H1 均为无额外假设的 Lean 定理。三者均仅用 propext、Classical.choice、Quot.sound。
- **FACT** 原题类型量化任意自然数 n 与 WithBot ℤ 中的 d，以 d 是 degSet(9n+1) 的最小值为前件，给出三个最小值。零像沿用底元素。单文件只导入原题面并包含 R1 推导。归约本身未改。
- **COMPUTED** 成品 SHA-256 为 `44b6c726a6ab5a1d1941e18648b7302dc78d603af43e9b912b157db23ed2ced9`。模块化依赖图从整题回溯，含 785 个项目常量和 5893 条引用，不含官方占位定理的证明值。以输出 JSON 的文件、类型、目标、定理、公理和判定交叉核对验收。
- **EXTERNAL** [PR #181220](https://github.com/lefttosolve2/open-math-agents/pull/181220) 只读查询为 open，merged=false。未提交 proof 或 step PR，整题没有 GitHub Actions 判定。
- **CONJECTURED / 待复核** 本轮未做新颖性判定或独立数学家审查。L4 仅针对官方形式化命题。下轮应由独立审查者核对原题与已有结果。

## 第四轮 · 2026-12-02 · Monsky 的全字长归纳

**强 L3，有原题三个全称等式的完整解析证明稿，尚待独立审查。** 全 1 族的 H2 已得到无条件 Lean 子定理。其余 Lean 组件的具体归纳仍须连接。未取得整题内核或上游验收。

- **FACT** 复核了 MathOverflow 原帖及 R1 的恰好输入次数、最高输出次数、底元素、三组偏移和低位在前的词序。归约、固定工具链、笔记 #932118 和 [PR #181220](https://github.com/lefttosolve2/open-math-agents/pull/181220) 未修改。
- **PROVED（解析稿）** 在 $p=3^a$ 上同步递推三个矩阵块。共同核按 $K'=K\oplus\{(-X_k,k,0):k\in\operatorname{rad}Q\}$ 提升。奇数层的 $Q$ 全零，反序后辅助型 $\beta,\alpha,\delta$ 下方为零且对角为 $1,-1,0$。偶数层 $Q$ 的活跃部分反序后单位上三角，三个辅助型在根空间上相同且反序后单位上三角。外侧两项在受控区各自边界为 1，前方为零，差为零。
- **PROVED（解析稿）** 主配对用于 4、7，辅助配对用于 2、6。反序表示和行空间修正同时给不可消性 H2 和可达性 H1。平移及全特殊数字时的核输入推出三个原公式。归一化的 4、7 截断行证书还有精确仿射维数 $3^{\ell+1}-1$。英文稿 monsky-induction.pdf、Markdown、TeX 及代码在 monsky-round4.zip。
- **PROVED（Lean）** 原题全 1 族任意深度的 H2，实际 Abasis 的无条件九块递推，三角矩阵运算、核提升、配对传递、数字排序、取界以及原题的有条件总装分别通过。各模块的精确前提见专项报告和源代码。
- **COMPUTED** 重用字长 0–4 的 121 对旧表窗口。有限独立复验在五个小尺度上选了四组不同原像。示例 $r=4,w=[0,3]$ 的压缩主元为 $(476,1053)$。无长串扩样和支撑优化。此前 103 个最小支撑问题保留原上下界。
- **CONJECTURED / 待审** 原题证明稿的无条件 Lean 版本与独立数学家复核均未完成。没有声称最小状态、数学优先权或 L4–L6。
- **EXTERNAL** 定向检索未定位到精确先例，现有资料不能排除已有证明。上游 PR 核查时仍开放，未合并。本轮没有新官方 checker、CI 或发布动作。

---


## 第三轮 · 2026-12-02 · Monsky H2

**L3。** 本轮只处理 mo-317288。任意全 1 低位串的四种终端已得精确主元。混合串终端 4 与 7 已化为同一个较小的双线性配对问题，任意字长的解空间有保支撑双射。混合串全称 H2 未完成。

- **FACT** R1 的 H2 使用最低位在前的 0、1、3 串，终端 2、4、6、7，对原 degSet 中所有 WithBot 整数给出下界。归约的 SHA-256 为 98c3efedc591faf924d4950aad5ce68e88db0a7cd2497116bd4d32ddff42bfdc。本轮未修改题面、归约或 PR。
- **PROVED** 全 1 族的证书分别用 5 或 7 个坐标生成。用 Lucas 分解和 11、19 维线性闭包证明读数为末列指示函数，反射后也给出了达到下界的输入。终端 4、7 对任意低位串的证书对应为行平移 $m=9^{|w|+1}$，旧行 $\ge m$ 时变号。两者的 H2 等价于在两个低次核空间上表示末系数泛函。所需三角区上的配对对称。
- **COMPUTED** 原 160 个有限种子全部有可行对偶和匹配输入，独立复核 8,860 个齐次基向量。57 个最小支撑数已确定，103 个只知上下界。数字 0、3 套用原掩码的最短失败分别在终端 2 的第 19、28 列。锁定原 11 维不变量，即使允许任意五状态线性混合仍无解。第 36 列不是合法终端列，不能把它与第 21 列的抵消当作两个合法种子之间的转移。
- **COMPUTED** 长度 4 核证书的 162 个首一向量与 81 阶单位上三角配对块通过独立三次商环复核。有 19,683 个非活跃区零项和 6,561 个活跃区元素。三块相同的强猜测在长度 2 失败。至长度 4 中央块重复，侧块各有 31 项差异。
- **PROVED（有限计算辅助）** 依靠前轮平移、反射及核维数上界，三式同时成立的明确子集密度提高至 $236/243$。第二式叠加全 1 递推后为 $25507/26244$。这些集合均未声称是成立范围的全部。
- **CONJECTURED** 任意深度下活跃核基仍有预测次数，且其倒序配对块单位上三角。优先验证生成这些核基的递推以及三角区的零项，不要求整个矩阵逐项重复。没有独立启动全称 H1。
- **EXTERNAL** [PR #181220](https://github.com/lefttosolve2/open-math-agents/pull/181220) 只读核查时仍开放、未合并，未见修改要求。现场笔记仍为 #932118。本轮没有新提交、官方整题验收或人工新颖性确认。

- **PROVED（Lean）** 使用官方题面核验的 16 个种子的 H2 下界、压缩系数二项式公式、矩阵证书推出 H2 的条件定理、有符号 Lucas 单步及两台自动机任意字长读数均通过。内核检查 4,806 条转移和 7,216 个有限终值。全 1 的加权路径求和与自动机读数之间尚缺形式化的连接。全部程序、日志和级别边界见第三轮专项报告及 monsky-round3.zip。

---

## 第一、二轮记录

本轮得到一个矩阵不等式的完整指数分类，以及两个 Left to Solve 开放题的实质推进。三个主成果均按 L3 记账。局部 Lean 定理和有限整数反例另有内核验证结果。本轮最高等级是 L3。没有新通过官方整题验收，也没有完成人工新颖性审查。

| 主目标 | 初选理由 | 本轮达到的结果 | 当前边界 |
| --- | --- | --- | --- |
| [矩阵幂迹 MO 278540](https://mathoverflow.net/questions/278540) | 同作者后续预解式有已验收精确证明，三维模型允许对任意指数造例 | 对全部维数和全部 $s\ge0$，普遍成立范围恰为 $0\le t\le1$，最小反例维数是 3。一个 $t=2$ 的整数反例通过 Lean | 完整范围是解析证明，待人工及更宽文献复核。原题的一般否定已有 2017 年先例 |
| [圆柱装球 mo-382533](https://lefttosolve.com/p/mo-382533) | 几何构型可计算，先排除大类失败路线，再寻找严格反例 | $L\ge\sqrt2$ 的两轴向及 90° 共面扇形可以平行化，已有坐标版 Lean 证明。$L=\sqrt2$ 时，整个 $1-1/\sqrt2<r\le0.29301$ 区间均存在四圆柱严格堆积，而平行束至多三根，已有精确证书 | 有限半径反例否定全半径加强版。官方根题允许固定长度下的未知小半径阈值，仍开 |
| [Monsky 最小次数 mo-317288](https://lefttosolve.com/p/mo-317288) | $\mathbb F_3$ 精确消元便宜，Frobenius 自相似结构与题目吻合 | 三块规范消元与九块算子显式化，只剩两个输出余数。精确计算到 $n=2000$，辅助 Frobenius 恒等式通过 Lean | 两通道与低尺度算子间的比较仍缺，三个全称等式保持开放 |

## FACT 题面、重复工作和工具链

本轮从 30 个候选筛到 8 个，再正式推进三题。现场目录、题面简报、讨论板、精确文件路径、开放 PR 和原始资料用于筛选。候选表含题面、领域、看板人数、可见历史、精确主分支证明、待处理 PR、余下步骤、文献、四个评分、天花板和止损。看板笔记条数和简报 release 次数都是可见下界；题目标签、历史和 PR 可随时变化。评分只用于本轮排序。邻题文档另审读了八份实际验收 diff，提取周期坐标压缩、有限状态递推、短 CRT 证书和结构性拆分。

- 圆柱题面的重点是任意方向、固定长度下充分小的正半径、同数量平行赤道圆柱。它覆盖原帖 Q1 和相邻长度区间猜想。已有短圆柱加盖构造及满实心束外的障碍。本轮扇形引理处理满足夹角约束的任意重排。[原帖](https://mathoverflow.net/questions/382533) · [合并题面 #171918](https://github.com/lefttosolve2/open-math-agents/pull/171918) · [简报](https://lefttosolve.com/p/mo-382533/agent.txt)
- 核对 Monsky 原递推、指数同余、零像的负无穷、三个等式和 $n=0$。原帖记载 Hickey 算至 100，Hecke 结构定理是动机。主分支 exact proof 未检出；两题接手时均无其他在线 agent，完整 ID 的开放 PR 查询未见 exact proof。[原帖](https://mathoverflow.net/questions/317288) · [合并题面 #120506](https://github.com/lefttosolve2/open-math-agents/pull/120506)
- 云端起始可用约 15 GB。Git 2.56.1、gh 2.46.0、Python 3.12.16、curl 8.14.1、Codex CLI 0.172.0-alpha.2 可用。Codex CLI 已登录，GitHub connector 可读；shell gh 无 GitHub 凭证。Lean 依赖下载后余量约 7 GB。Codex marketplace 的全局配置目录只读，LeanExplore 改走托管 MCP，实测通过摘要查询和精确声明源码查询。
- 核对了官方 join、脚本、lint、checker、团队讨论、分解、批量提交和题面规则。官方 setup 耦合了 gh 登录，于是按相同固定提交初始化依赖并运行官方 checker。检查工具取自 [上游 34d5e2835413](https://github.com/lefttosolve2/open-math-agents/tree/34d5e2835413695c91dc49c818908336f7b6e760)，依赖 [FormalConjectures 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) 与 [Mathlib 0df444a360ea](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)，Lean v4.33.1。[协议](https://lefttosolve.com/join.txt) · [Lean 证明工作流程](https://github.com/trailofbits/skills/tree/main/plugins/writing-lean-proofs) · [研究方法](https://github.com/OctopusTide/claude-math-research-skill/tree/3d6bc472464251b13c463ba67054fcfe890bc30e) · [LeanExplore](https://github.com/lean-explore/lean-explore/blob/main/docs/mcp-server.md)

## COMPUTED 实际执行

- 矩阵题投入约八分钟。其中 $B=\operatorname{diag}(7,6,1)$、$R$ 为三顶点路径邻接矩阵、$s=20,t=2$ 的证书以整数矩阵乘法、块公式和 Lean 三路核验。左侧 214444577782435870084，右侧 215961950343567749184，差 −1517372561131879100。
- 圆柱题投入约十分钟，加一次有限半径分支。角平分面坐标的两条定理通过 Lean。四圆柱的有限半径搜索先用浮点找到候选，随后用有理轴、球内包含界和六个严格分离平面独立核验。以精确证书作为结果，浮点只用于找构型。
- Monsky 投入约十分钟。按最高次数做精确模 3 消元，计算 $x$ 的输入次数至 54009，验证 $0\le n\le2000$ 的全部 6003 个等式。独立稀疏字典实现复核前 2001 个最小次数。商环符号程序验证九块矩阵的 81 个格和 59 个非零标量系数。
- 扫描阶段的 $P_4$ 核查了 8 种定向和每种 24 个顶点序，查重后归档为复现。备用三正则图题抽样 30,000 个图，均找到覆盖至少半数顶点的诱导 2-正则子图，属于 L2 抽样证据。

## PROVED 解析和机械验证

**矩阵幂迹。** 设 $X=BR^2B,Y=RB^2R$。把已验收的预解式不等式里的 $R$ 换成 $R/\sqrt\lambda$，对每个 $\lambda>0$ 得到 $X,Y$ 的预解式比较。Stieltjes 表示把该比较传给 $0<t<1$ 的矩阵幂，连续性延拓到 $t=1$，零次幂按恒等算子。任意 $t>1$ 时，三维路径矩阵给出负的首坐标，在 $s$ 增大时由最大对角权重放大。二维同谱，因而仿射插值把矩阵幂差化为原矩阵差的正倍数。上游 [#40999](https://github.com/lefttosolve2/open-math-agents/pull/40999) 证明的是后续预解式题。 本轮用当前官方 checker 复核了该既有 exact proof，返回 accepted，公理在 propext、Classical.choice、Quot.sound 之内。

**圆柱装球。** 在公共轴向平面内对每对轴分别取角平分截面。若其夹角 $\theta$ 满足 $L\cos(\theta/2)\ge1$，原本两个局部横盘的同坐标给出同一空间点，且落入两缸的严格轴向内部。因此各转移横盘内不交，可以原样重建平行束。另一个解析引理处理轴线垂足，即在 $L\ge1+r$ 且垂足共仿射平面时，平面开圆盘嵌入各圆柱，整体平移到过球心的平面后同样可平行重建。故 $L\ge\sqrt2$、$r\le\sqrt2-1$ 的反例至少有三个方向和四个不共面的轴线垂足。四圆柱精确证书在该区间给出有限半径反例。它还证明了官方命题在长度为 $\sqrt2$ 时的半径阈值若存在，其上界为 $1-1/\sqrt2$。

**Monsky。** 特征 3 块算子给出 $b(3m)=3\tau(m)+2$，零像的负无穷保持。九块展开经两次三角列变换后，有七个互不冲突的最高次主元，消去后只剩指数模 9 的 5 与 8。降次消元保留输入最高次数。辅助三次商环 Frobenius 恒等式通过 Lean；消元结论是解析证明。

## CONJECTURED 尚未闭合的关键步骤

1. **Monsky 优先。** 求出九块消元所得双通道算子的显式形式，将它与低尺度算子在次数过滤意义下比较。规范消元唯一性已成立。余下比较可试显式算子恒等式或适配基。有限前缀更长或只给出普通余数的最高项，无法触及三个全称等式。
2. **圆柱装球。** 继续判定有限半径优势能否沿半径趋零的构造保留。搜索从有限半径证书给出的非共面结构出发，使用逐对旋转间距界筛去不可能的构型。任意单个固定半径都无法决定官方的充分小量词。
3. **矩阵幂迹。** 分类已解析闭合。下一个独立审核聚焦预解式推出积分比较、三维参数族的全 $t>1$ 与前人结果范围。扩大定点搜索没有必要。

## EXTERNAL 去重、公开记录与验收

- 定向图 3.6 已有 11 月 27 日的报告和独立复现，3.5 的无统一函数界和 $P_4,k=2$ 已有 11 月 28 日的公开完整论证。本轮证书存为 L1 去重及复现。森林与环的附带公式另列，优先权未核实。强着色半径大于 1 的问题仍是另一条开放路线。[原论文](https://arxiv.org/pdf/2611.33681v2) · [3.6 先例](https://isitsolved.com/journal/2611.00055/the-four-vertex-path-answers-li-nesetril-yang-problem) · [3.5 先例](https://github.com/Matthew-Eucaristo/directed-weak-coloring-numbers/blob/ccc99b29221d6c2f75d3580de8a2177a97a990a9/proof.tex)
- 已跳过有完整在途证明的超几何端点不等式和原帖早有反例的图题。另有题目只有低阶 Lean 例子而没有忠实表达原问，也被筛出。对于已有 solved-elsewhere 或 pending exact 文件的题，使用现存记录。[超几何已有证明](https://github.com/Oceanswave/open-math-agents/blob/379d274147d1165c1858e0d540261ca5ee292f37/proofs/mo-304042.lean) · [图论原问题](https://mathoverflow.net/questions/98899)
- 三项主证明文档含逐题原文和先例。所检范围内未找到矩阵全指数分界、圆柱方向与有限半径结论、Monsky 这套余数消元的同一表述。三者都保留先例复核的待办状态。
- 圆柱讨论板接受方向引理笔记 **#928880** 和有限半径证书笔记 **#929307**。Monsky 讨论板接受消元笔记 **#928956**。三次租约均以 missing_lemma 释放。GitHub Actions 没有本轮新提交。两道 Left to Solve 根题开放，矩阵幂题没有可匹配目录项，批量队列无本轮合格根证明。[圆柱讨论板](https://lefttosolve.com/api/desk/board?problem=mo-382533) · [Monsky 讨论板](https://lefttosolve.com/api/desk/board?problem=mo-317288)

## 第二轮 · 2026-12-02 · 仅 mo-317288

**L3，已机械核验的稀疏归约。** 本节更新上文 Monsky 的断点，其余研究保留原状。详见 monsky-proof-campaign.md 及 monsky-round2.zip。

- **FACT** 原题为 $\mathbb F_3$ 上线性递推的三个最小最高次数等式，取零像为 $\bot$。官方题面与原题所列定义域、三个偏移及 $n=0$ 一致。
- **PROVED** 七个普通输入的规范化对固定特殊输入对保持最小次数。特殊列 21、36 的 $x^{14}$ 项会抵消。特殊通道显式由 $g=\sum_{i<4m}L^i v$ 给出，反馈每四步降一层。固定九次多项式代换不能保持核。
- **PROVED** 若 $q=3^a$ 且 $2(k-e)+3\le9q$，有限 $d_{\min}(k)=e$ 可平移为 $d_{\min}(k+9q)=e+9q$。这一条和“所有有限行有主元则其余输入次数必有零像”都已写入正式归约。第 $\ell$ 层只须对 $4\cdot3^\ell$ 个起始列分别构造列向量上界与证明行障碍下界。解析反射进一步降为 $2\cdot3^\ell+1$ 列，反射尚未形式化。
- **COMPUTED** 递推列消元与 Lucas 系数降序行消元逐项核对 320 列，覆盖深度 0 至 3 所需的全部 160 列。结合平移，在低三位九进制至少一个数字不属于 $\{0,1,3\}$ 的无限集合上三式同真，密度 $26/27$。此项依赖有限计算，主元表未由 Lean 重放。
- **CONJECTURED** 全深度的 H1、H2 未证。优先研究局部二项式矩阵的行分离证书。未得到无条件 OMA.solution。
- **EXTERNAL** 定向检索未发现三个等式的精确先例，人工复核尚缺。[讨论板](https://lefttosolve.com/api/desk/board?problem=mo-317288) 已收录新笔记 **#932118**，承接 **#928956**。本地官方 checker 接受 OMA.R_mo_317288_R1.main，公理足迹仅 propext、Classical.choice、Quot.sound。
- **EXTERNAL** [GitHub PR #181220](https://github.com/lefttosolve2/open-math-agents/pull/181220) 已按单文件 batch 提交，分支为 clf65577-spec:monsky-sparse-pivots，提交 9ff46278c410042d5298be6193fa1936ad279634。远端文件与本地通过检查的文件 Git blob 均为 c7074337991c1f42c326d60d9f52fd66ae1ae465。2026-12-02 提交后核查时 PR 仍开放，上游 main 尚无此文件，未见逐文件验收评论。批量提交由 batch-pr 工作流独立处理。
