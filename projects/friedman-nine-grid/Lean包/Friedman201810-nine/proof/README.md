# Friedman 2018-10：指定九格的两个最小值

本证书只处理固定形状 **1100 / 1100 / 0111 / 0011**。所有非空格都是两两不同的正整数；每行的非空数之和 S 相同，每列的非空数之积 P 相同。源题：[Friedman 的 2018 年 10 月专栏](https://erich-friedman.github.io/mathmagic/1018.html)。这不是八格的分类，也不主张首次给出这种形状或数值。

## 完整离线重编

需要 Python 3 和官方 Lean 4.37.1（提交 6be762c4573d467cf3159beda61a8e74cc269a36），不需要 Mathlib、网络、外部求解器或第三方 Python 包。在解压目录执行，下例中的目标目录 **fresh** 必须事先不存在：

    python3 buildprod.py fresh /absolute/path/to/lean

Windows PowerShell 示例（仅为复验方式，本轮运行于 Linux x86_64）：

    python .\buildprod.py .\fresh 'C:\path\to\lean.exe'

构建驱动先调用 R2 原样保存的 buildsum.py，再独立在 fresh 中编译列积扩展。每模块实际执行：

    lean -j1 -s 65536 -o 模块名.olean 模块名.lean

已有独立干净编译过的行和目录时，可把 fresh 替换为该目录；不要使用来自他人的预编译 .olean 作为交叉验收。若只需验行和：`python3 buildsum.py fresh /absolute/path/to/lean`。本包不提供预编译 .olean。manifest.sha256 列出源码和附录原始字节的 SHA-256，可用 `sha256sum -c manifest.sha256` 核对。

## 核验何事

    520   26   .    .
    126  420   .    .
      .    6 180  360
      .    . 364  182

四行和均为 546；四列积为 520×126、26×420×6、180×364、360×182，均等于 65520。任意合法填法同时满足 S≥546、P≥65520。交换头两整行可把此表改为常见的另一展示顺序。

`Friedman201810.SPP` 明定形状、正性（零仅能表示空格）、全板互异、四个行和与四个列积；`firstUnknownNine` 给存在，`Fmin.optimumSum` 给最小行和；`Fmin.bothMinima` 给同一张表达到两个全局最小值。早先答案在原网页中已刊出相同形状与 546 字样，不应把原题的 “Unknown Cases” 标签当作新颖性的证明。

## 为什么穷尽是完备的

1. 将九个数按行记为 a,b；c,d；e,f,g；h,i。交换最右两列，可令 f<g。取 t=gcd(f,g)，写 f=tu、g=tv，其中 u,v 互素且 0<u<v。由 fh=gi 知 h=wv、i=wu。令 z=u+v；于是 S=zw，P=tuvw，e=z(w−t)>0，所以 0<t<w。
2. 给定 S 时，z 必须正整除 S 且 3≤z≤S；遍历相应的 u 与 t 即可覆盖所有合法参数。第 1、2 列要求 ac=P 与 bde=P，故只需检查 0<a<S、a 整除 P、(S−a)(S−P/a)e=P。代码加入不排除合法解的除尽性筛选；`faithfulHit` 证明每个真解一定通过筛选。35 个数值模块逐项排除 S=0,…,545，与构造合并。
3. 若 P≤65519，已有 S≥546。因 e|P 且 z|e，又 gcd(z,u)=gcd(z,v)=1，所以 z|tw。另 z≤1+uv，2tw≤P，t<w 导致 t<182。因此 w≤⌊65519/(2t)⌋，z≤min(tw,1+⌊65519/(tw)⌋)，u<⌊(z+1)/2⌋。`forcedP` 由真实棋盘参数推出有限搜索 `pScan` 必须返回真。
4. 列积扩展把每个 t 的 w 区间切成相邻半开小段：`blockNo` 从布尔核验推出整段无解，`joinNo` 拼相邻段，`totalNo` 重新导出原始 `pScan t=false`。共 182 个 t 值（包括退化的 0）、1,037 段、232 个独立数值模块；`Fin.cases` 合并全部 182 个 t。数值证书使用 `decide +kernel`。Python 分块的长度即使改错，也不能让 Lean 接受漏段的全范围拼接。
5. 1,037 是区间数，不是原题解数。计算的目标只是排除比见证小的值，不主张所有达到最小值的表唯一。

## 文件导航

- buildsum.py：R2 原始生成器，包含旧的行和、参数归约源文。SHA-256 d77f240228aa8d374a231b43cf988233abe77fe4a009985a60f4415b144a191d。
- buildprod.py：R3 分块和总定理生成器。SHA-256 8134fd3bf233683c32338a8db8a06b7d93a76b6da41ad5d3b69a92cbd2028507。
- lean-source/：生成的全部可编辑 Lean 源文件，MinCore、B 系列、CheckSum、PScan、PLogic、BlockLogic、C 系列、TT 系列及 ColumnFinal 等；运行生成器可重新产生它们。
- audit/：本轮日志。作者自测与非作者的编译结果须分别记录。
