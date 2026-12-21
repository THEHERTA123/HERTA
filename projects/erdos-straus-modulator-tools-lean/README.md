# Erdős–Straus Arithmetic Tools

## 项目状态

本项目整理了围绕 Erdős–Straus 猜想的移动位移、调制器和因子分配工具，并用 Lean 4.37.1 验证了所有已交付的条件定理。

**最终结论**

- 没有得到 Erdős–Straus 猜想的全称证明。
- 没有找到 Erdős–Straus 猜想的反例。
- 已得到大量有限范围零漏项证据、精确条件证书、固定模板阻碍和密度一中间结果。
- 有限搜索、密度一结论和条件证书都没有被表述为全称证明。

当前工程已经停止继续攻关。这个 README 是当前成果和未解决缺口的最终记录。

## English summary

This package contains Lean 4.37.1 formalizations of exact certificates and obstruction lemmas for the Erdős–Straus conjecture.

The conjecture has **not** been proved here, and no counterexample has been found. The package contains verified conditional identities, independent finite searches, a fixed-`q` factor-allocation classification, a density-one intermediate route, and a rigorous obstruction to finite fixed-template strategies.

Finite computation and density-one coverage are recorded as evidence. They are not presented as a proof for every integer.

## Mathematical target

For every integer `n >= 2`, the conjecture asks for positive integers `x`, `y`, and `z` such that

```text
4/n = 1/x + 1/y + 1/z.
```

The difficult prime class in this project is

```text
p == 1 mod 24.
```

Composite inputs can be reduced to prime or divisor cases in several standard ways. The remaining universal step for the prime class is still open in this project.

## Lean formalization

The main source is `ErdosStrausTools.lean`.

### Exact certificate theorems

The source contains the following verified theorem families.

- `factor_identity` proves the factor-splitting identity behind the three-term Egyptian fraction.
- `modulator_certificate` and `modulator_certificate_nat` prove the two-parameter modulator certificate.
- `modulator_witness_iff` gives the exact divisibility search equivalence.
- `pplus4_factor_certificate` and `complementary_factor_certificate` formalize two classical factor families.
- `linear_family_certificate` proves the linear parameter family from its single positive equation.
- `dual_modulator_certificate` formalizes the dual-coordinate decomposition.
- `moving_shift_certificate` and `moving_shift_certificate_nat` prove the prime-dependent shift identity from

  ```text
  4*K = p+q
  N = p*K
  D*E = N^2
  q*y = N+D
  q*z = N+E.
  ```

- `moving_shift_one_factor_certificate` and its natural-number version formalize the branch

  ```text
  d*t = K
  q*a = K+d.
  ```

- `moving_shift_k2_factor_certificate` and its natural-number version formalize the allocation

  ```text
  d*e = K^2
  q*y = p*K+d
  q*z = p*K+p^2*e.
  ```

- `moving_shift_p_factor_k2_certificate` and its natural-number version formalize the allocation

  ```text
  D = p*d
  E = p*e
  d*e = K^2.
  ```

### Fixed-q classification and obstruction theorems

Writing

```text
d/K = r/s
K = m*r*s
```

with `r` and `s` coprime gives two exponent allocations.

- `fixed_q_allocation_A_identity` formalizes the exact rational identity whose residue factor is `4*m*s^2+1`.
- `fixed_q_allocation_B_identity` formalizes the exact rational identity whose residue factor is `r+s`.
- `fixed_template_residue_obstruction` proves that `p == 1 mod q` together with `r+s < q` rules out both `q | r+s` and `q | r+p*s`.
- `fixed_modulator_obstruction` rules out a fixed certificate when the target prime lies in the obstructing residue class.
- `subgroup_product_obstruction` gives a generic multiplicative-subgroup failure certificate.
- `exponent_box_saturation` formalizes the cyclic exponent-box saturation mechanism.
- `diagonal_box_gap_example` is a Lean-checked counterexample to an over-broad external diagonal-box claim audited in the research report.

These theorems are conditional. They prove the certificate after suitable parameters are supplied. They do not prove that suitable parameters exist for every target prime.

## Main finite results

The most extensive finite experiment is

```powershell
python dual_one_factor_search.py --bound 100000000 --q-bound 107
```

The local run and the independent Dot run agreed on the following output.

| Item | Result |
|---|---:|
| Target primes with `p <= 10^8` | `719781` |
| Misses with `q <= 107` | `0` |
| `K2` branch hits | `2824` |
| `general-p` branch hits | `529856` |
| `twisted` branch hits | `166110` |
| `untwisted` branch hits | `20991` |

This is a finite result. It does not prove that one of the branches exists for every prime.

Other independently matched finite checks include the following.

- Moving-shift search through `p <= 10^7` checked `82887` target primes with zero misses.
- Moving-shift search through `p <= 2*10^7` checked `158595` target primes with zero misses.
- All integer shifts `q == 3 mod 4` with `q <= 107` also gave zero misses through `p <= 2*10^7`.
- The unique `p <= 2*10^7` value missed by every tested `q <= 103` was `p=8803369`, which is covered by `q=107`.
- The affine monomial audit returned `hits=0` for the tested restricted ansatz.
- The enlarged affine `t`-family audit checked `363600` parameter combinations and returned `hits=0` locally and through Dot.

## Fixed-q factor classification

For a prime `p == 1 mod 24`, a prime `q == 3 mod 4`, and

```text
K = (p+q)/4,
N = p*K,
D*E = N^2,
```

we can reduce the two relevant exponent allocations to exact residue conditions.

### Allocation A

```text
D = d
E = p^2*e
d*e = K^2
```

If `d/K = r/s` and `K=m*r*s`, the condition reduces to

```text
q | 4*m*s^2 + 1.
```

### Allocation B

```text
D = p*d
E = p*e
 d*e = K^2
```

The condition reduces to

```text
q | r+s.
```

The earlier `general-p` branch is Allocation B with `r=1`. The classification script

```text
factor_allocation_classification.py
```

checked `485060` factor allocations for the `76` target primes below `5000`. The local and Dot runs both returned

```text
{'status': 'ok', 'scope': 'finite algebra audit only'}
```

## Density-one intermediate result

Fix a prime `q == 3 mod 4`. Let `ell` run through auxiliary primes satisfying

```text
ell == -1 mod q.
```

If

```text
p == -q mod ell,
```

then `ell` divides `K=(p+q)/4`. Taking `r=ell` and `s=1` gives

```text
q | r+s.
```

Standard prime-distribution arguments over finite sets of such `ell` imply that this B-type construction covers relative density one among the target primes. The argument still allows a sparse exceptional set. It does not establish coverage of every target prime and it is not presented as a Lean theorem.

## Strict obstructions and pressure points

### Finite fixed-template strategies

For a fixed template `(q,r,s)`, if

```text
p == 1 mod q
r+s < q,
```

then both relevant divisibility conditions fail. The local obstruction is fully formalized by `fixed_template_residue_obstruction`.

Using simultaneous congruence classes and an external prime-distribution theorem, any finite preselected template list can be avoided by infinitely many target primes. This rules out finite fixed-template coverage. It does not produce a counterexample to Erdős–Straus, because `q`, `r`, and `s` may grow with `p`.

### One quadratic nonresidue is insufficient

The fixed example

```text
p = 73
q = 31
K = 26 = 2*13
13^15 == -1 mod 31
```

has no hit in either Allocation A or Allocation B after checking every positive divisor of `K^2`. This disproves the weaker proposal that one quadratic nonresidue factor of `K` is enough to force a certificate.

This is not a counterexample to the original conjecture. The same `p=73` has a certificate with `q=7`.

## Lean reproducibility

The project uses Lean 4.37.1. A built Mathlib cache is needed for the command below.

```powershell
$paths = Get-ChildItem -LiteralPath D:\数学证明\open-problems\batch2\A193574\.lake\packages -Directory |
  ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' } |
  Where-Object { Test-Path $_ }
$env:LEAN_PATH = ($paths -join ';')
D:\数学证明\lean.cmd D:\数学证明\open-problems\erdos-straus-tools\ErdosStrausTools.lean
```

The final local compile exited with code `0`.

The compile log is `compile.log`. It contains the `#print axioms` output for the formalized theorems. The latest source hash is recorded in `PACKAGE-SHA256.txt`.

The source contains no `sorry`, `admit`, `native_decide`, or user-defined `axiom`. The printed dependencies for the rational certificates are limited to `propext`, `Classical.choice`, and `Quot.sound`. The exact search equivalence theorem is axiom-free, and the subgroup obstruction uses only `propext`.

## Independent Dot verification

Dot ran four rounds of GPT-6.2 Astra Ultra review.

- The algebra of the moving-shift branches was independently checked.
- The fixed-q classification was independently checked against direct factor enumeration.
- The finite search counts and zero-miss results were independently compared with local logs.
- The fixed-template obstruction and the density-one route were independently reviewed.

The independent record is `dot-independent-check-2026-12-21.md`.

The Dot copy used for the final review did not contain a Lean executable or the Mathlib cache in its authorized isolated root. Therefore the final source compilation evidence comes from the local Lean 4.37.1 run. Dot independently ran the Python checks and inspected the source and theorem declarations.

## Package contents

The archive is

```text
D:\数学证明\open-problems\Erdos-Straus-Modulator-Tools-Lean.zip
```

The final archive contains `44` entries. It includes all three requested categories.

### Lean source and project metadata

- `ErdosStrausTools.lean`
- `lakefile.toml`
- `lake-manifest.json`
- `lean-toolchain`

### Verification logs and scripts

- `compile.log`
- `dual-one-factor-1e8-local.log`
- `dual-one-factor-1e8-check.log`
- `dual-one-factor-2e7-local.log`
- `dual-one-factor-2e7-check.log`
- `moving-shift-2e7-local.log`
- `moving-shift-2e7-check.log`
- `moving-shift-all-q-2e7-local.log`
- `moving-shift-all-q-2e7-check.log`
- `affine-monomial-100x400-local.log`
- `affine-monomial-100x400-check.log`
- `affine-t-fast-100x400-local.log`
- `affine-t-fast-100x400-check.log`
- `factor-allocation-classification-local.log`
- `counterexample_search.py`
- `dual_one_factor_search.py`
- `moving_shift_search.py`
- `moving_shift_all_q_2e7.py`
- `moving_shift_all_q_probe.py`
- `affine_monomial_search.py`
- `affine_t_fast_search.py`
- `factor_allocation_classification.py`

### Explanatory documents

- `反例核查-2026-12-21.md`
- `调制器增强张量-全称缺口报告.md`
- `dot-independent-check-2026-12-21.md`
- `PACKAGE-SHA256.txt`
- `README.md`

The archive excludes `.lake` caches, `__pycache__`, and temporary Dot scratch directories.

## Hashes

The current Lean source SHA256 is

```text
0F92A138487504FD60A8C245038CBFF9453A6BD590D9436D84F54BFA58E74506
```

The archive SHA256 is reported outside this README and can be recomputed with `Get-FileHash` after extracting the delivery package. The package manifest intentionally does not embed the archive hash.

The archive hash is reported outside `PACKAGE-SHA256.txt` because embedding the archive hash inside the archive would make the archive self-referential.

## Final unresolved gap

The exact unresolved statement is

```text
For every prime p == 1 mod 24,
there exist q,m,r,s satisfying the moving-shift positivity and divisibility conditions,
and Allocation A or Allocation B holds.
```

No theorem in this package proves that statement. Any future claim of a complete Erdős–Straus proof must supply this missing all-primes existence argument and pass an independent Lean or equivalent checker.


