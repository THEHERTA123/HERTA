# Domination and Matching in Triangle-Free Graphs

A complete Lean 4 formalization of the main inequality proposed in [MathOverflow #519804](https://mathoverflow.net/q/519804).

## Theorem

For every finite, connected, triangle-free simple graph $G$ with at least three vertices,

$$
\gamma(G) \leq \nu(G)-\delta(G)+2.
$$

Where:
- $\gamma(G)$ is the domination number.
- $\nu(G)$ is the matching number.
- $\delta(G)$ is the minimum degree.

## Formal Verification

- Lean 4.37.1
- Standard library only
- No `sorry`, `admit`, `native_decide`, or custom axioms
- Fully verified by the Lean kernel

## Reproduction

```bash
lean MO519804Final.lean
```

## 中文简介

本项目使用 Lean 4 完整形式化证明了有限连通无三角简单图中支配数、匹配数与最小度之间的不等式，回答了 MathOverflow 第 519804 号问题。

全部证明都已通过 Lean 内核验证，无未完成的证明或自设公理。
