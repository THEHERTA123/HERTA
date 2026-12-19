# HERTA Mathematical Proof Collection

This repository collects formalized mathematical results, lecture notes, verification logs, editable sources, and rendered PDFs. The material is organized so that each result has one canonical project directory, while rendered documents are kept once in [`pdf/`](pdf/).

## Contents

| Result | Project source | PDF output |
|---|---|---|
| A193574 fourth question — least non-divisor and divisor sum | [`projects/a193574-divisor-sum`](projects/a193574-divisor-sum) | [`A193574...pdf`](pdf/A193574第4问-当n大于等于2时最小非整除因子大于n则等于约数和.pdf) |
| Friedman 9-cell sum/product shape | [`projects/friedman-nine-grid`](projects/friedman-nine-grid) | [`行和 546`](pdf/Friedman九格和积形-最小行和546.pdf), [`列积 65520`](pdf/Friedman九格和积形-最小列积65520.pdf) |
| Wang–Jahanbani conjecture, 49-vertex tree | [`projects/wang-jahanbani-49-tree`](projects/wang-jahanbani-49-tree) | [`PDF`](pdf/Wang-Jahanbani猜想1-49点树使q除以DRSO严格超过所有同阶平衡蜘蛛及路径.pdf) |
| Hexagonal grid 12456 minimum | [`projects/hex-grid-12456`](projects/hex-grid-12456) | [`PDF`](pdf/六角格12456最少格数.pdf) |
| Sun conjecture 2, smallest counterexample | [`projects/sun-conjecture-2`](projects/sun-conjecture-2) | [`PDF`](pdf/孙猜想2最小反例.pdf) |
| Domination and matching in triangle-free graphs | [`triangle-free-domination-lean`](triangle-free-domination-lean) | [`PDF`](pdf/无三角图支配数不等式.pdf) |

The Chinese problem catalog is available in [`catalog/中文题目清单.md`](catalog/中文题目清单.md) and [`catalog/中文题目清单.json`](catalog/中文题目清单.json).

## Verification and reproducibility

Each project keeps the source material and any supplied verification logs. Lean projects include their toolchain or package metadata where it was present in the source collection. A log or a rendered PDF records the state of the supplied materials. It should not be read as a new independent verification by this repository.

## Repository organization

- `projects/` contains the five newly extracted source packages.
- `triangle-free-domination-lean/` preserves the existing repository project and avoids re-uploading the same source package.
- `pdf/` contains one copy of each rendered PDF.
- `catalog/` contains the supplied problem index.
- [`docs/BRANCHING.md`](docs/BRANCHING.md) documents the branch workflow.

Source ZIP files and duplicate PDF copies were omitted after extraction. This keeps one canonical copy of each result while retaining the editable sources and supplied logs.

## Branches

- `main` is the stable, published collection.
- `results/math-collection` is the feature branch used to assemble and review this batch before merging.

For a new result, add its source under `projects/`, put each final PDF in `pdf/`, update both README files, and open a focused feature branch.

## Language

- [简体中文 README](README.zh-CN.md)
