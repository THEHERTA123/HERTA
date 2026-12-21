# HERTA 数学证明与讲义合集

本仓库整理数学问题的形式化证明、讲义原文、复验日志、可编辑源文件和排版后的 PDF。每个成果只保留一个规范项目目录，PDF 统一放在 `pdf/` 中。

## 分支

- `main`：整理后的完整成果汇总分支。
- 中英文双语问题分支：`A193574第4问-最小非整除因子与约数和-a193574-divisor-sum`、`Friedman九格和积形-最小行和546与列积65520-friedman-nine-grid`、`Wang-Jahanbani猜想1-49点树-wang-jahanbani-49-tree`、`六角格12456-hex-grid-12456`、`孙猜想2-sun-conjecture-2`、`无三角图支配数不等式-triangle-free-domination`、`Erdos-Straus猜想-调制器与Lean工具-erdos-straus-modulator-tools`。
- 每个问题分支都指向同一份整理后的完整成果，打开某个问题分支时仍能看到对应源文件、日志、题目清单和 PDF。分支名同时保留中文题名和英文标识，便于中英文检索。
- 详细约定见 [`docs/BRANCHING.md`](docs/BRANCHING.md)。

## 成果目录

| 成果 | 项目源文件 | PDF |
|---|---|---|
| A193574 第 4 问：最小非整除因子与约数和 | [`projects/a193574-divisor-sum`](projects/a193574-divisor-sum) | [`PDF`](pdf/A193574第4问-当n大于等于2时最小非整除因子大于n则等于约数和.pdf) |
| Friedman 九格和积形 | [`projects/friedman-nine-grid`](projects/friedman-nine-grid) | [`最小行和 546`](pdf/Friedman九格和积形-最小行和546.pdf)、[`最小列积 65520`](pdf/Friedman九格和积形-最小列积65520.pdf) |
| Wang–Jahanbani 猜想：49 点树 | [`projects/wang-jahanbani-49-tree`](projects/wang-jahanbani-49-tree) | [`PDF`](pdf/Wang-Jahanbani猜想1-49点树使q除以DRSO严格超过所有同阶平衡蜘蛛及路径.pdf) |
| 六角格 12456 最少格数 | [`projects/hex-grid-12456`](projects/hex-grid-12456) | [`PDF`](pdf/六角格12456最少格数.pdf) |
| 孙猜想 2 最小反例 | [`projects/sun-conjecture-2`](projects/sun-conjecture-2) | [`PDF`](pdf/孙猜想2最小反例.pdf) |
| 无三角图的支配数、匹配数与最小度 | [`triangle-free-domination-lean`](triangle-free-domination-lean) | [`PDF`](pdf/无三角图支配数不等式.pdf) |
| Erdős–Straus 调制器与 Lean 工具 | [`projects/erdos-straus-modulator-tools-lean`](projects/erdos-straus-modulator-tools-lean) | 无 PDF |

题目清单位于 [`catalog/中文题目清单.md`](catalog/中文题目清单.md) 和 [`catalog/中文题目清单.json`](catalog/中文题目清单.json)。

## Erdős–Straus 项目状态

新增的 Erdős–Straus 项目形式化了条件证书、有限搜索、因子分配分类和固定模板阻碍定理。它没有证明 Erdős–Straus 猜想，也没有找到该猜想的反例。

当前唯一核心缺口是没有证明每个 `p ≡ 1 (mod 24)` 的素数都能找到适用的自适应参数。项目记录了有限范围零漏项搜索和密度一中间结果，同时明确这些结果不能替代对所有整数的全称证明。详细说明见 [`projects/erdos-straus-modulator-tools-lean/PROJECT_SUMMARY.md`](projects/erdos-straus-modulator-tools-lean/PROJECT_SUMMARY.md)。

项目使用 Lean 4.37.1、Mathlib、Python 3 搜索脚本、PowerShell、独立有限范围复核和 SHA-256 完整性清单。

## 复验说明

每个项目都保留原始源文件、Lean 包信息和已有复验日志。日志与 PDF 记录的是原成果提供时的状态，本仓库没有把它们表述为一次新的独立数学复验。

## 去重规则

解压后不再上传源 ZIP，也移除了项目目录内与 `pdf/` 重复的 PDF 副本。可编辑源文件和已有日志均予以保留。

## English

- [English README](README.md)
