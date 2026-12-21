# Dot 独立核查记录

Dot 使用只读 Python 进程独立运行了以下检查，均退出码为 `0`。

1. 运行 `moving_shift_search.py --bound 10000000 --q-bound 107`。
   结果为 `82887` 个目标素数，`misses=[]`。
2. 独立搜索 `p=3830401` 和 `p=8803369` 的最小可用位移。
   两者均得到 `q=107`，且三分母分别为
   `957627,25675951644002,34327097442` 和
   `2200869,181085300330,3293760527702370`。
3. 独立编译 `ErdosStrausTools.lean`。
   退出码为 `0`。`moving_shift_certificate` 的 `#print axioms` 只有
   `propext`、`Classical.choice` 和 `Quot.sound`。
4. 独立检查固定位移和二次特征路线的反例。
   `p=73,c=43`、`p=193,c=11,19,47`、`p=1129,c=3,7` 的两类因子对集合都为空。
5. 独立编译 `diagonal_box_gap_example`。
   该定理证明 `u∈{0,1,2}`、`v∈{1,2,3}` 时不可能有 `u+v ≡ 0 (mod 6)`，对应外部格命题的明确反例。
6. 独立编译 `ed2_certificate` 及 `p=5569` 的实例。
7. 独立编译 `fixed_shift_divisor_certificate` 和
   `fixed_shift_twisted_divisor_certificate`，以及 `p=97`、`p=193` 的实例。
8. 独立统计 `p<=1000000` 的单因子与完整两因子覆盖，得到 `9722/9732`
   与 `9732/9732`，并复核十个单因子漏项列表。

这些记录验证了代码、证书和反例判断的一致性。它们没有验证一个覆盖所有素数的选择定理，因为当前仍没有这样的定理。

## Latest independent verification

- Lean source after the natural-input additions compiled locally and through Dot with exit code `0`.
- `fixed_shift_divisor_certificate_nat` and `fixed_shift_twisted_divisor_certificate_nat` were checked on the `p=97` and `p=193` examples.
- The local and Dot runs of `moving_shift_search.py --bound 20000000 --q-bound 107` agreed on `158595` target primes and zero misses.
- The new finite log is `moving-shift-2e7-check.log`.
- This remains bounded evidence. No universal proof of Erdős–Straus has been obtained.

- The current source hash is `0F92A138487504FD60A8C245038CBFF9453A6BD590D9436D84F54BFA58E74506`.
- The historical local and Dot compilation of the earlier source exited with code `0`. The current source was compiled locally with exit code `0`; the fresh Dot copy audit could not start Lean because no Lean executable was available in that isolated root.

## Affine parameterization audit

The same corrected `affine_monomial_search.py` was run locally and through Dot. It searched `0<=c<=30`, `0<=d<=120`, with `p=24*t+1`, `q=c*p+d`, and monomial complementary factors `D=p^i*K^j`, `E=p^(2-i)*K^(2-j)`. The integer-polynomial quotient test returned `hits=0` on both sides.

An earlier Dot probe had a false positive due to rational polynomial division being treated as integer divisibility. The corrected run agrees with the local result. No universal construction was claimed from the false probe.

- Enlarged affine audit `--c-max 100 --d-max 400`: local and Dot both returned `hits=0`.
- Combined log: `affine-monomial-100x400-check.log`.

- All integer shifts `q ≡ 3 mod 4`, `q <= 107`, were checked to `p <= 20000000`.
- Local and Dot agreed on `158595` primes and zero misses. The maximum first-hit shift was `107`.
- Combined log: `moving-shift-all-q-2e7-check.log`.

- The unique prime missed by all `q<=103` in the `p<=20000000` scan is `8803369`.
- Dot and local verification agree that `q=107` supplies the certificate.
- Combined record: `locate-q107-case-check.log`.

- Full affine t-family audit `q=4*a*t+4*B-1`, `a<=100`, `B<=400`: 363600 combinations, `hits=0` on both sides.
- Fast script: `affine_t_fast_search.py`.
- Combined log: `affine-t-fast-100x400-check.log`.

## New one-factor certificate

The source now includes `moving_shift_one_factor_certificate` and its natural-input form. The certificate uses `d*t=K` and `q*a=K+d`, and yields denominators `K`, `p*a`, and `p*a*t`. The large sample `p=8803369,q=107,K=2200869,d=121,t=18189,a=20570` was checked in Lean locally and through Dot with exit code `0`.

## Four-branch one-factor search through 10^8

Local and Dot independently ran `dual_one_factor_search.py --bound 100000000 --q-bound 107`. Both returned exit code `0`, checked `719781` target primes, and found zero misses. Branch counts were `K2=2824`, `general-p=529856`, `twisted=166110`, and `untwisted=20991`. The combined log is `dual-one-factor-1e8-check.log`.

The new Lean theorem `moving_shift_k2_factor_certificate_nat` was compiled locally and through Dot and checked on the `p=944329` certificate.

## Public-status audit

The recent arXiv preprint `2602.11774` is titled as a solution, but its public text ends with the statement that the proposed congruence families still need to be shown to form a covering system. It is therefore a candidate route, not an independently complete universal proof. The current MathWorld overview still describes the Erdős-Straus statement as a conjecture and distinguishes finite-depth sieve bounds from a proof.

## New exponent-one K^2 branch

The source now also contains `moving_shift_p_factor_k2_certificate` and its natural-number form. These state the direct allocation `D=p*d`, `E=p*e` with `d*e=K^2`, `q*y=p*K+p*d`, and `q*z=p*K+p*e`. This is an independent Lean interface for the exponent-one allocation. It does not add a fifth search branch because the existing `general-p` branch is a specialization of the same allocation with `e=K*t`.

Two fresh Astra reviewers checked the algebra and the documentation. The algebra review found the new branch correct and confirmed that it does not assert universal existence. The compile reviewer could not start Lean in the isolated Dot copy because that copy had no `lean` executable and the Mathlib cache was outside its authorized root. The main project was compiled locally with Lean 4.37.1 and Mathlib, exit code `0`, and the local log contains the new `#print axioms` entries. Thus the Dot result is an independent source audit, while the actual Lean compile evidence for this edit is local.


## Fixed-q allocation classification

The local script `factor_allocation_classification.py` and the independent Dot copy both returned exit code `0` with `prime_bound=5000`, `target_primes=76`, and `allocation_checks=485060`. This checks the two reduced congruence conditions for the exponent allocations in a finite range. It does not establish that any allocation exists for every prime.


## Fixed-template obstruction

The current Lean source includes `fixed_template_residue_obstruction`. Local Lean compilation exited `0`, and the theorem has no user-defined axioms. It formalizes the local divisibility obstruction when `p = 1 + b*q` and `r+s<q`. The infinite family statement for finite template menus still depends on an external prime-distribution theorem and is not claimed as Lean-formalized.

## Third-round theoretical obstruction

The two independent Astra reviews also checked the finite-template route. For a fixed `q,r,s`, if `p = 1 + b*q` and `r+s<q`, then both residue conditions are impossible. Choosing `p` in the corresponding simultaneous congruence class gives this obstruction for any finite fixed template list. This uses an external prime-distribution step for the phrase “infinitely many p”, so the project records it as a mathematical obstruction audit and formally verifies only the local divisibility lemma.

## Fourth-round density result

Two fresh Astra reviews independently checked the following intermediate statement. For a fixed prime `q == 3 mod 4`, any auxiliary prime `ell == -1 mod q` with `p == -q mod ell` divides `K=(p+q)/4`, and the choice `r=ell,s=1` gives a B certificate. Using standard prime-distribution arguments over larger finite sets of `ell` yields relative density one among target primes, while leaving a possible sparse exceptional set. This is an analytic result recorded as a route, not a Lean theorem.

They also checked the counterexample `p=73,q=31,K=26`, where `13^15 == -1 mod 31` but exhaustive `K^2` factor inspection gives no A or B hit. This rejects the weaker claim that one quadratic nonresidue factor is sufficient.
