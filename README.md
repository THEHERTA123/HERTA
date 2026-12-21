# HERTA Mathematical Proof Collection

This repository collects formalized mathematical results, lecture notes, verification logs, editable sources, and rendered PDFs. Each result has one canonical project directory, while rendered documents are kept once in [`pdf/`](pdf/).

## Branches

- `main` is the clean aggregate collection.
- Bilingual problem-named branches provide focused entry points. See [`docs/BRANCHING.md`](docs/BRANCHING.md).

The problem branches use the format `中文题名-english-name` so they are searchable in both languages.

## Contents

| Result | Project source | PDF output |
|---|---|---|
| A193574 fourth question — least non-divisor and divisor sum | [`projects/a193574-divisor-sum`](projects/a193574-divisor-sum) | [`PDF`](pdf/A193574第4问-当n大于等于2时最小非整除因子大于n则等于约数和.pdf) |
| Friedman 9-cell sum/product shape | [`projects/friedman-nine-grid`](projects/friedman-nine-grid) | [`row sum 546`](pdf/Friedman九格和积形-最小行和546.pdf), [`column product 65520`](pdf/Friedman九格和积形-最小列积65520.pdf) |
| Wang–Jahanbani conjecture, 49-vertex tree | [`projects/wang-jahanbani-49-tree`](projects/wang-jahanbani-49-tree) | [`PDF`](pdf/Wang-Jahanbani猜想1-49点树使q除以DRSO严格超过所有同阶平衡蜘蛛及路径.pdf) |
| Hexagonal grid 12456 minimum | [`projects/hex-grid-12456`](projects/hex-grid-12456) | [`PDF`](pdf/六角格12456最少格数.pdf) |
| Sun conjecture 2, smallest counterexample | [`projects/sun-conjecture-2`](projects/sun-conjecture-2) | [`PDF`](pdf/孙猜想2最小反例.pdf) |
| Domination and matching in triangle-free graphs | [`triangle-free-domination-lean`](triangle-free-domination-lean) | [`PDF`](pdf/无三角图支配数不等式.pdf) |
| Erdős–Straus modulator and Lean tools | [`projects/erdos-straus-modulator-tools-lean`](projects/erdos-straus-modulator-tools-lean) | No PDF |

The Chinese problem catalog is available in [`catalog/中文题目清单.md`](catalog/中文题目清单.md) and [`catalog/中文题目清单.json`](catalog/中文题目清单.json).

## Erdős–Straus project status

The new Erdős–Straus package formalizes conditional certificates, finite searches, factor-allocation classifications, and fixed-template obstruction theorems. It does not prove the Erdős–Straus conjecture and it does not provide a counterexample.

The unresolved universal step is the existence of suitable adaptive parameters for every prime `p ≡ 1 mod 24`. The package records zero-miss finite searches and a density-one intermediate route, while explicitly keeping those results separate from an all-primes proof. The project summary is available in [`projects/erdos-straus-modulator-tools-lean/PROJECT_SUMMARY.md`](projects/erdos-straus-modulator-tools-lean/PROJECT_SUMMARY.md).

The project uses Lean 4.37.1, Mathlib, Python 3 search scripts, PowerShell, independent finite checks, and SHA-256 manifests.

## Verification and reproducibility

Each project keeps the supplied source material and verification logs. A log or a rendered PDF records the state of the supplied materials. It should not be read as a new independent verification by this repository.

## Organization and duplicate policy

- `projects/` contains the extracted source packages.
- `triangle-free-domination-lean/` preserves the existing repository project.
- `pdf/` contains one copy of each rendered PDF.
- `catalog/` contains the supplied problem index.

Source ZIP files and duplicate PDF copies were omitted after extraction. Editable sources and supplied logs were retained.

## Language

- [简体中文 README](README.zh-CN.md)
