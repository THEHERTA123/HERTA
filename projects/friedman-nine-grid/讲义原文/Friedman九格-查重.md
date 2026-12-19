# Friedman 2018-10 九格：旧表、复原与最优性必须分开

审查日期：2026-12-19（新加坡时间）。

**结论：已知同一形状及数值 546；未检得两项最优性的在先严格下界证明。** 不能把九格存在性写成首解，也不能将刊载错误归咎于原投稿人。

[月刊原题及答案](https://erich-friedman.github.io/mathmagic/1018.html)要求占用格放互异的正整数，每行之和相同，每列之积相同。[Unknown Cases 第一处九格图](https://github.com/erich-friedman/erich-friedman.github.io/blob/master/mathmagic/1018.html#L342-L349)掩模为 1100/1100/0111/0011。它与[同页署名 GS 的条目](https://github.com/erich-friedman/erich-friedman.github.io/blob/master/mathmagic/1018.html#L125-L130)逐格相同；GS 是该页致谢列出的 George Sicherman。

## 直接审核原表
网页刊出的四行依次是 (126,420)、(420,26)、(6,100,360)、(364,182)，旁注 546/52920。第二个 420 与第一行重复；行和为 546、446、466、546；列积为 52,920、65,520、36,400、65,520，并非公共积。在保留另七格并要求每行和 546 的条件下，将第二行首数改为 520，第三行中数改为 180。九数此时互异，每列积都是 65,520。可从旧表复原，不推出这两项参数都是最小值。

## 优先权分层
1. 同形图和 546 有明确刊载先例。[2020-08-12 快照](https://raw.githubusercontent.com/erich-friedman/erich-friedman.github.io/1de092987635/mathmagic/1018.html)已有问号但无 GS 表；[2023-05-10 提交](https://github.com/erich-friedman/erich-friedman.github.io/commit/f626cc289189)已有该表。
2. 刊出的 52,920 不是有效填表的公共积。已核 R3 所查六版未刊出改正值 65,520，不能据此认定从未有人算过。
3. 要证明最优性，须排除**所有**合法填法中较小的行和或者列积；现成表只给可达到值。R3 留存的 Fmin.bothMinima 对全部合法填法给两项下界，并给出同一构造。未检得在先严格下界论证。本题不涉及未解清单 #30 的八格。

## 检索记录与盲区
R4 重新获取原网页的存档源码（HTTP 200），直接核对刊表五处数值及文字；另搜 `"65520" "546" sum product polyomino Friedman George Sicherman`，无关数表不能作先解。R3 搜过作者与昵称、掩模、完整数值组合、修订史六个版本。未公开原始投稿、图像文字、失效旧站和私人往来可能遗漏。不能确认网页错字产生环节。