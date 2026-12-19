# 49 点树：第三轮交叉复验材料

本目录中的 WJ49Sound.lean、WJ49Real.lean、WJ49Structure.lean 为第二轮图论作者的原文件；来自原回复中的 gzip/JSON 归档。没有沿用作者的 .olean。本轮在全新目录只复制这三份 .lean，按依赖顺序逐个编译。其余 .lean 为本轮新增补证，不回写原件。

## 问题与对应

Wen-li Wang、Akbar Jahanbani，*Sharp Bounds for the Degree-Ratio Sombor Index via Spectral Radii*，MATCH 98 (2027) 379–396，第 394–395 页，猜想 1：https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_379-396.pdf#page=17 。论文定义 Q=D+A，不是 D−A 或邻接矩阵；每条无向边 uv 的权重是 sqrt((d_u/d_v)^2+(d_v/d_u)^2)，不以带方向的边各计一次。该猜想的上界同时列出同阶路径与平衡蜘蛛。

- WJ.tree49 检查没有自环、每行邻接无重复、邻接对称、全部点从根可达，并计算恰好 48 条不同无向边。WJ.nativeWitness_isTree 进一步将该例送入 Mathlib 自带的 SimpleGraph.IsTree：在同一图上核对度数总和为 96，由握手公式数出 48 条边，应用连通且 |E|+1=|V| 的树判据。
- WJ.mat 在实欧氏空间上是对角度数加邻接矩阵；WJ.top_isGreatest 说明 Rayleigh 商的上确界确实是最大实特征值，WJ.radius_isGreatest 表明它也是实特征值绝对值的最大者。实对称矩阵的全体特征值为实数。WJ.edgeVal_eq 证明每条边的根式吻合原式。WJ.ratio 的分母是双向边权和的一半。
- WJ.strict49 在 49 点见证 T 上给出严格下界 1009/10000，在 k=2,…,48 的 47 个代表上给出同一严格上界。k=2 是路径（原公式单列），k=3 至 48 是 46 种中心度的蜘蛛。每个 k 有且仅有一种平衡臂长多重集：若 48=kq+r、0≤r<k，则 r 条长 q+1，另 k−r 条长 q。改变各臂次序或顶点编号不能被当成新的数值候选。
- WJ.IsRelabel.ratio_eq / WJ.strict49_relabel 将逐点计数相同的任意顶点置换桥接到相同的实数比值。普通简单图只要保持邻接双向蕴涵，WJ.IsRelabel.of_adj 即给出计数相等。不要求邻接表按相同顺序排列。

- WJ.balancedArms_complete：直接从公共中心及任意取名的各条臂出发，证明其与某个标准代表同构。WJ.nativeLists 只用 Mathlib 简单图的实际邻接关系，不把任何证书或已有同构作为前提。
- WJ.paper49：同一次定理陈述中给出 Mathlib 原生树谓词、见证树严格下界及任意标号下所有合法平衡臂（含路径）的严格上界。WJ.witnessBeatsEveryCandidate 给出二者直接比较。WJ.path49_anyLabelling 另将 Mathlib 自带的 49 点标准路径及任意同构重标号直接代入。最终公理清单均为 propext、Classical.choice、Quot.sound。

有限结论：反驳声称 n≥7 时总由最优平衡蜘蛛（并比较路径）达到极大值的全称断言；没有找出 49 点所有树中的最大值，没有证明 49 为最小反例规模，不主张文献首创。

## 复现

1. 在可用的干净 Mathlib v4.37.1 项目根下，准备完全匹配的官方 Lean 4.37.1 工具链与 Mathlib 缓存。
2. 编译输入放在本包所在目录；若这个目录在项目以外，先记录绝对路径，再从 Mathlib 项目下执行下列命令。Bash/Linux：

    lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Analysis.Matrix.Hermitian Mathlib.Analysis.InnerProductSpace.Rayleigh Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Hasse
    lake env bash /本包的绝对路径/rebuild.sh

3. 每个保存的原始构建日志旁有退出码。R3 编译环境为 Linux x86_64，Lean 4.37.1 (6be762c4573d467cf3159beda61a8e74cc269a36)，Mathlib v4.37.1 与其 lake-manifest.json 固定依赖。编译使用新目录中本次生成的模块及官方依赖，不使用 R2 生成的 olean。先用 sha256sum -c SHA256SUMS 校验原文再复跑，独立复现时保存到一个全新目录。
