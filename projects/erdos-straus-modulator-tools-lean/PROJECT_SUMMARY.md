# Erdős–Straus 调制器工具项目说明

## 项目目标

本项目研究 Erdős–Straus 猜想

```text
对每个 n ≥ 2，是否存在正整数 x、y、z，使 4/n = 1/x + 1/y + 1/z？
```

## 已解决或已验证的内容

- 用 Lean 4.37.1 形式化了因子分裂恒等式、调制器证书、移动位移证书和若干因子分配证书。
- 形式化了固定参数下的精确整除条件。对于固定 `(n,a,u,s)`，见证存在等价于 `s ∣ an+u` 且 `4au ∣ s+1`。
- 形式化了 `p+4` 因子族、互补因子族、双调制器证书和固定模板阻碍定理。
- 对固定 `q` 的两类因子分配进行了分类，并给出相应的模条件。
- 通过有限搜索和独立复核，在记录的范围内没有发现 Erdős–Straus 猜想的反例。
- 对固定模板策略给出了严格阻碍，说明任何有限的预选模板表都不能覆盖全部目标素数。
- 给出了一个密度一中间结果。它覆盖相对密度为一的目标素数集合，但仍允许稀疏例外集。

## 尚未解决的内容

- 没有证明 Erdős–Straus 猜想的全称命题。
- 没有找到 Erdős–Straus 猜想的真实反例。
- 尚未证明每个 `p ≡ 1 (mod 24)` 的素数都能自适应地找到满足正性和整除条件的参数。
- 有限搜索、零漏项实验、密度一结果和条件证书都不能替代对所有整数的证明。

## 使用的工具

- Lean 4.37.1
- Mathlib，作为 Lean 形式化和代数证明库
- Python 3 搜索脚本，用于有限范围搜索、因子分配分类和反例核查
- PowerShell，用于编译、批量运行和日志整理
- 独立运行环境复核搜索计数和零漏项结果
- SHA-256，用于记录源码和打包内容的完整性

## 可复核入口

- `ErdosStrausTools.lean`，形式化定理和证书
- `counterexample_search.py`，有限范围反例核查
- `dual_one_factor_search.py`，双因子搜索
- `moving_shift_search.py`，移动位移搜索
- `factor_allocation_classification.py`，因子分配分类
- `compile.log`，Lean 编译和定理依赖日志
- `反例核查-2026-12-21.md`，反例核查记录
- `调制器增强张量-全称缺口报告.md`，未解决缺口报告

## English summary

This package formalizes conditional certificates and obstruction results for the Erdős–Straus conjecture. It does not contain a proof of the conjecture and it does not contain a counterexample. The remaining universal gap is the existence of suitable adaptive parameters for every prime `p ≡ 1 mod 24`. Lean 4.37.1, Mathlib, Python search scripts, PowerShell automation, independent finite checks, and SHA-256 manifests are included for reproducibility.
