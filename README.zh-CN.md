# HERTA 数学证明与讲义合集

本仓库整理数学问题的形式化证明、讲义原文、复验日志、可编辑源文件和排版后的 PDF。每个成果只保留一个规范的项目目录，排版后的文档统一放在 [`pdf/`](pdf/) 中，避免同一成果被重复上传。

## 成果目录

| 成果 | 项目源文件 | PDF |
|---|---|---|
| A193574 第 4 问：最小非整除因子与约数和 | [`projects/a193574-divisor-sum`](projects/a193574-divisor-sum) | [`PDF`](pdf/A193574第4问-当n大于等于2时最小非整除因子大于n则等于约数和.pdf) |
| Friedman 九格和积形 | [`projects/friedman-nine-grid`](projects/friedman-nine-grid) | [`最小行和 546`](pdf/Friedman九格和积形-最小行和546.pdf)、[`最小列积 65520`](pdf/Friedman九格和积形-最小列积65520.pdf) |
| Wang–Jahanbani 猜想：49 点树 | [`projects/wang-jahanbani-49-tree`](projects/wang-jahanbani-49-tree) | [`PDF`](pdf/Wang-Jahanbani猜想1-49点树使q除以DRSO严格超过所有同阶平衡蜘蛛及路径.pdf) |
| 六角格 12456 最少格数 | [`projects/hex-grid-12456`](projects/hex-grid-12456) | [`PDF`](pdf/六角格12456最少格数.pdf) |
| 孙猜想 2 最小反例 | [`projects/sun-conjecture-2`](projects/sun-conjecture-2) | [`PDF`](pdf/孙猜想2最小反例.pdf) |
| 无三角图的支配数、匹配数与最小度 | [`triangle-free-domination-lean`](triangle-free-domination-lean) | [`PDF`](pdf/无三角图支配数不等式.pdf) |

题目清单位于 [`catalog/中文题目清单.md`](catalog/中文题目清单.md) 和 [`catalog/中文题目清单.json`](catalog/中文题目清单.json)。

## 复验说明

每个项目都尽量保留原始源文件、Lean 包信息和已有复验日志。日志与 PDF 记录的是原成果提供时的状态，本仓库没有把它们表述为一次新的独立数学复验。需要复验时，请按照对应项目中的 README、工具链文件和日志操作。

## 目录结构

- `projects/`：本次从成果合集解压整理出的五个项目源包。
- `triangle-free-domination-lean/`：仓库原有项目。它与压缩包中的同一成果重复，因此保留原目录，不再上传第二份源包。
- `pdf/`：每个成果只保留一份最终 PDF。
- `catalog/`：压缩包中提供的中文题目索引。
- [`docs/BRANCHING.md`](docs/BRANCHING.md)：分支管理约定。

解压后未再上传源 ZIP，也移除了项目目录内与 `pdf/` 重复的 PDF 副本。可编辑源文件和已有日志均予以保留。

## 分支

- `main`：稳定发布分支。
- `results/math-collection`：本批成果的整理、检查和评审分支，完成后合并到 `main`。

新增成果时，请把源文件放入 `projects/`，把最终 PDF 放入 `pdf/`，同步更新中英文 README，并从独立的功能分支提交。

## English

- [English README](README.md)
