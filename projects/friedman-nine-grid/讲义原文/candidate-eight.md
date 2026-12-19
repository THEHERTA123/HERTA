# R4 组合补位：Friedman 的八格 #30
日期：2026-12-19（新加坡）。不是已完成的九格题，不是该题的推论。
原表：https://erich-friedman.github.io/mathmagic/1018.html （October 2018，页脚更新 2026-12-14）；作者的未解目录：https://erich-friedman.github.io/mathmagic/unsolved.html 第 30 项。掩模见原始 HTML：https://github.com/erich-friedman/erich-friedman.github.io/blob/master/mathmagic/1018.html#L334-L341
四行坐标：110／110／101／011。问题：是否存在八个全不相同的正整数填满这些位置，使四行之和相同且三列之积相同？原作者猜不存在。未声称先解不存在。
设四行依次为 (a,S−a,·)、(b,S−b,·)、(c,·,S−c)、(·,d,S−d)。公共积 P=(S−c)(S−d) 必满足 ab=P/c，(S−a)(S−b)=P/d。所以 S(a+b−S)=P/c−P/d；乘 cd，按 S 取余，得 S | cd(d−c)。交换前两列并交换最后两行，可令 c<d。
因此固定 c,d 后，只需遍历 cd(d−c) 的正因数 S>d，不是任意截断 S。设 X=P/c,Y=P/d；若两者为整数且 S | X−Y，再用 U=S+(X−Y)/S 检查多项式 x²−Ux+X 是否有两个合适整数根，最后检查八格互异。这些都是必要条件，重建后可直接复查三列和四行。
以 Python 3 对整个 1≤c<d≤100 子域检验：196 次非负判别式的平方检查，零见证。不能推断对所有 c,d 无解。另一个候选 #31 anti-Friedman 已剔除：2019-06 原作者月页 https://erich-friedman.github.io/mathmagic/0619.html 报道了 Tristan Rainbow 的 2026 年完整结果。
