import Mathlib.Tactic
namespace ErdosStrausTools

/-- Exact factor-splitting identity behind the three-term Egyptian fraction. -/
theorem factor_identity
    (p x d M u v y z : ℚ)
    (hp : 0 < p) (hx : 0 < x) (hd : 0 < d)
    (hu : 0 < u) (hv : 0 < v) (hy : 0 < y) (hz : 0 < z)
    (hdx : d = 4 * x - p) (hM : M = p * x)
    (huv : u * v = M ^ 2)
    (huy : u + M = d * y) (hvz : v + M = d * z) :
    4 / p = 1 / x + 1 / y + 1 / z := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hprod : (d * y - M) * (d * z - M) = M ^ 2 := by
    nlinarith [huv, huy, hvz]
  have hrel : d * y * z = M * (y + z) := by
    nlinarith [hprod]
  field_simp [hp0, hx0, hy0, hz0]
  have hrel' := hrel
  rw [hdx, hM] at hrel'
  nlinarith [hrel']

/-- Exponent-box saturation in a cyclic subgroup. -/
theorem exponent_box_saturation
    {G : Type*} [Group G] (g : G) (m E r : ℕ)
    (hm : 0 < m) (hord : g ^ m = 1) (hr : r < m)
    (hbound : m ≤ E + 1) :
    ∃ a ≤ E, g ^ a = g ^ r := by
  refine ⟨r % m, ?_, ?_⟩
  · have hmod : r % m < m := Nat.mod_lt _ hm
    omega
  · have hdecomp : r % m + m * (r / m) = r := Nat.mod_add_div r m
    rw [← hdecomp]
    simp [pow_add, pow_mul, hord]

/-- Exact center transport. The equations R*y'=r*y and R*z'=r*z encode
integer divisibility while the theorem itself is stated over rationals. -/
theorem center_transport
    (p x d M u v y z s r R x' d' M' u' v' y' z' : ℚ)
    (hp : 0 < p) (hx : 0 < x) (hd : 0 < d)
    (hu : 0 < u) (hv : 0 < v) (hy : 0 < y) (hz : 0 < z)
    (hs : 0 ≤ s) (hy' : 0 < y') (hz' : 0 < z')
    (hdx : d = 4 * x - p) (hM : M = p * x)
    (huv : u * v = M ^ 2)
    (huy : u + M = d * y) (hvz : v + M = d * z)
    (hr : r = 1 + s * d) (hR : R = 1 + 4 * s * x)
    (hx' : x' = r * x) (hd' : d' = d * R) (hM' : M' = r * M)
    (hu' : u' = r * u) (hv' : v' = r * v)
    (hytrans : R * y' = r * y) (hztrans : R * z' = r * z) :
    u' * v' = M' ^ 2 ∧
    u' + M' = d' * y' ∧
    v' + M' = d' * z' ∧
    4 / p = 1 / x' + 1 / y' + 1 / z' := by
  have hrpos : 0 < r := by nlinarith [hr, hs, hd]
  have hRpos : 0 < R := by nlinarith [hR, hs, hx]
  have hdx' : d' = 4 * x' - p := by
    rw [hd', hR, hx', hr]
    nlinarith [hdx]
  have hMxp : M' = p * x' := by
    calc
      M' = r * M := hM'
      _ = r * (p * x) := by rw [hM]
      _ = p * (r * x) := by ring
      _ = p * x' := by rw [hx']
  have huv' : u' * v' = M' ^ 2 := by
    calc
      u' * v' = (r * u) * (r * v) := by rw [hu', hv']
      _ = r ^ 2 * (u * v) := by ring
      _ = r ^ 2 * M ^ 2 := by rw [huv]
      _ = (r * M) ^ 2 := by ring
      _ = M' ^ 2 := by rw [hM']
  have huy' : u' + M' = d' * y' := by
    calc
      u' + M' = r * (u + M) := by rw [hu', hM']; ring
      _ = r * (d * y) := by rw [huy]
      _ = d * (R * y') := by rw [hytrans]; ring
      _ = d' * y' := by rw [hd']; ring
  have hvz' : v' + M' = d' * z' := by
    calc
      v' + M' = r * (v + M) := by rw [hv', hM']; ring
      _ = r * (d * z) := by rw [hvz]
      _ = d * (R * z') := by rw [hztrans]; ring
      _ = d' * z' := by rw [hd']; ring
  refine ⟨huv', huy', hvz', ?_⟩
  exact factor_identity p x' d' M' u' v' y' z'
    hp (by rw [hx']; positivity) (by rw [hd']; positivity)
    (by rw [hu']; positivity) (by rw [hv']; positivity) hy' hz'
    hdx' hMxp huv' huy' hvz'

/-- Modulator-enhanced certificate. If s divides a*n+u and s is -1 modulo 4*a*u,
then the displayed three denominators give an exact decomposition. -/
theorem modulator_certificate
    (n a u s v t : ℚ)
    (hn : 0 < n) (ha : 0 < a) (hu : 0 < u) (hspos : 0 < s)
    (hv : 0 < v) (ht : 0 < t)
    (hW : a * n + u = s * v)
    (hshift : s + 1 = 4 * a * u * t) :
    4 / n =
      1 / (u * v * t) +
      1 / (a * n * u * t) +
      1 / (a * n * v * t) := by
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hauvt0 : a * n * u * v * t ≠ 0 := by positivity
  have hsum : a * n + u + v = 4 * a * u * v * t := by
    calc
      a * n + u + v = s * v + v := by rw [hW]
      _ = (s + 1) * v := by ring
      _ = (4 * a * u * t) * v := by rw [hshift]
      _ = 4 * a * u * v * t := by ring
  field_simp [hn0]
  nlinarith [hsum]

/- A p+4 factor gives a concrete modulator certificate.  If
   p + 4 = c * (4*a - 1), then the choice
   s = 4*a - 1, u = t = 1, v = a*c - 1
   satisfies the modulator equations. -/
theorem pplus4_factor_certificate
    (p a c : ℚ)
    (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (hspos : 0 < 4 * a - 1) (hvpos : 0 < a * c - 1)
    (hfactor : p + 4 = c * (4 * a - 1)) :
    4 / p =
      1 / (a * c - 1) +
      1 / (a * p) +
      1 / (a * p * (a * c - 1)) := by
  have hpform : p = c * (4 * a - 1) - 4 := by
    linarith [hfactor]
  have hW : a * p + 1 = (4 * a - 1) * (a * c - 1) := by
    rw [hpform]
    ring
  have hcert := modulator_certificate p a 1 (4 * a - 1) (a * c - 1) 1
    hp ha (by norm_num) hspos hvpos (by norm_num) hW (by ring)
  convert hcert using 1 <;> ring

/- The complementary-factor family with v = 1.  The factor identity
   a*p + 1 = u*(4*a*t - 1) makes s = a*p + u equal to 4*a*u*t - 1. -/
theorem complementary_factor_certificate
    (p a u t : ℚ)
    (hp : 0 < p) (ha : 0 < a) (hu : 0 < u) (ht : 0 < t)
    (hspos : 0 < a * p + u)
    (hfactor : a * p + 1 = u * (4 * a * t - 1)) :
    4 / p =
      1 / (u * t) +
      1 / (a * p * u * t) +
      1 / (a * p * t) := by
  have hshift : a * p + u + 1 = 4 * a * u * t := by
    nlinarith [hfactor]
  have hcert := modulator_certificate p a u (a * p + u) 1 t
    hp ha hu hspos (by norm_num) ht (by ring) hshift
  convert hcert using 1 <;> ring

/- The same certificate with genuinely integral parameters. -/
theorem modulator_certificate_nat
    (n a u s v t : ℕ)
    (hn : 0 < n) (ha : 0 < a) (hu : 0 < u) (hspos : 0 < s)
    (hv : 0 < v) (ht : 0 < t)
    (hW : a * n + u = s * v)
    (hshift : s + 1 = 4 * a * u * t) :
    4 / (n : ℚ) =
      1 / (u * v * t : ℚ) +
      1 / (a * n * u * t : ℚ) +
      1 / (a * n * v * t : ℚ) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have hsq : (0 : ℚ) < s := by exact_mod_cast hspos
  have hvq : (0 : ℚ) < v := by exact_mod_cast hv
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  have hWq : (a : ℚ) * n + u = s * v := by exact_mod_cast hW
  have hshiftq : (s : ℚ) + 1 = 4 * a * u * t := by exact_mod_cast hshift
  exact modulator_certificate (n : ℚ) (a : ℚ) (u : ℚ) (s : ℚ) (v : ℚ) (t : ℚ)
    hnq haq huq hsq hvq htq hWq hshiftq

/- The exact integer search condition for a fixed (n,a,u,s). -/
theorem modulator_witness_iff
    (n a u s : ℕ) :
    (∃ v t : ℕ, a * n + u = s * v ∧ s + 1 = 4 * a * u * t) ↔
      (s ∣ a * n + u ∧ 4 * a * u ∣ s + 1) := by
  constructor
  · rintro ⟨v, t, hW, hshift⟩
    exact ⟨⟨v, hW⟩, ⟨t, hshift⟩⟩
  · rintro ⟨⟨v, hW⟩, ⟨t, hshift⟩⟩
    exact ⟨v, t, hW, hshift⟩

/- The dual quadratic coordinate of a modulator witness.  The relation
   a*c=u+v turns the linear divisor equation into s*c=n+4*t*u^2. -/
theorem modulator_dual_identity
    (n a u s v t c : ℚ)
    (ha : 0 < a)
    (hW : a * n + u = s * v)
    (hshift : s + 1 = 4 * a * u * t)
    (hc : a * c = u + v) :
    s * c = n + 4 * t * u ^ 2 := by
  have hmul : a * (s * c) = a * (n + 4 * t * u ^ 2) := by
    calc
      a * (s * c) = s * (a * c) := by ring
      _ = s * (u + v) := by rw [hc]
      _ = s * u + s * v := by ring
      _ = s * u + (a * n + u) := by rw [hW]
      _ = a * n + (s + 1) * u := by ring
      _ = a * n + (4 * a * u * t) * u := by rw [hshift]
      _ = a * (n + 4 * t * u ^ 2) := by ring
  nlinarith [hmul]

/- Generic tensor failure certificate.  If every available residue lies in a
   subgroup H that omits the target residue, no product allocation can hit
   the target. -/
theorem subgroup_product_obstruction
    {G : Type*} [Group G] (H : Subgroup G) (target : G)
    (htarget : target ∉ H) (xs : List G)
    (hxs : ∀ g ∈ xs, g ∈ H) :
    xs.prod ≠ target := by
  have hmem : xs.prod ∈ H := by
    induction xs with
    | nil => simpa using H.one_mem
    | cons g xs ih =>
      have hg : g ∈ H := hxs g (by simp)
      have hrest : ∀ x ∈ xs, x ∈ H := by
        intro x hx
        exact hxs x (by simp [hx])
      have htail : xs.prod ∈ H := ih hrest
      simpa using H.mul_mem hg htail
  intro hprod
  apply htarget
  rw [← hprod]
  exact hmem

/- Direct certificate in the dual quadratic coordinates. -/
theorem dual_modulator_certificate
    (n a u s v t c : ℚ)
    (hn : 0 < n) (ha : 0 < a) (hu : 0 < u) (hspos : 0 < s)
    (hv : 0 < v) (ht : 0 < t) (hc : 0 < c)
    (hsc : s * c = n + 4 * t * u ^ 2)
    (hsa : s + 1 = 4 * t * u * a)
    (hnc : n + c = 4 * t * u * v) :
    4 / n =
      1 / (u * v * t) +
      1 / (a * n * u * t) +
      1 / (a * n * v * t) := by
  have hW : a * n + u = s * v := by
    have hmul : 4 * t * u * (a * n + u) = 4 * t * u * (s * v) := by
      calc
        4 * t * u * (a * n + u) = (s + 1) * n + 4 * t * u ^ 2 := by
          rw [hsa]
          ring
        _ = s * n + s * c := by rw [hsc]; ring
        _ = s * (n + c) := by ring
        _ = 4 * t * u * (s * v) := by rw [hnc]; ring
    nlinarith [hmul]
  have hsa' : s + 1 = 4 * a * u * t := by
    rw [hsa]
    ring
  have hcert := modulator_certificate n a u s v t
    hn ha hu hspos hv ht hW hsa'
  exact hcert

/- A linear parameter family.  The single equation
   a*n + u + v = 4*a*u*v*t
   produces a complete certificate by taking s = 4*a*u*t - 1. -/
theorem linear_family_certificate
    (n a u v t : ℚ)
    (hn : 0 < n) (ha : 0 < a) (hu : 0 < u)
    (hv : 0 < v) (ht : 0 < t)
    (hlin : a * n + u + v = 4 * a * u * v * t) :
    4 / n =
      1 / (u * v * t) +
      1 / (a * n * u * t) +
      1 / (a * n * v * t) := by
  let s : ℚ := 4 * a * u * t - 1
  have hs : 0 < s := by
    dsimp [s]
    nlinarith
  have hW : a * n + u = s * v := by
    dsimp [s]
    nlinarith [hlin]
  have hshift : s + 1 = 4 * a * u * t := by
    dsimp [s]
    ring
  exact modulator_certificate n a u s v t hn ha hu hs hv ht hW hshift

/- A prime-dependent moving-shift certificate.  Put K=(p+q)/4 and N=p*K.
   If D*E=N^2 and q*y=N+D, q*z=N+E, then the two complementary factors
   give 1/y+1/z=q/N.  Together with 4*K=p+q this yields the full identity.
   The theorem is deliberately stated as a certificate theorem.  It does not
   assert that an admissible q and D exist for every p. -/
theorem moving_shift_certificate
    (p q K N D E y z : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K) (hN : 0 < N)
    (hD : 0 < D) (hE : 0 < E)
    (h4K : 4 * K = p + q) (hNdef : N = p * K)
    (hprod : D * E = N ^ 2)
    (hqy : q * y = N + D) (hqz : q * z = N + E) :
    4 / p = 1 / K + 1 / y + 1 / z := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hK0 : K ≠ 0 := ne_of_gt hK
  have hN0 : N ≠ 0 := ne_of_gt hN
  have hypos : 0 < y := by
    nlinarith [hqy]
  have hzpos : 0 < z := by
    nlinarith [hqz]
  have hy0 : y ≠ 0 := ne_of_gt hypos
  have hz0 : z ≠ 0 := ne_of_gt hzpos
  have hqprod : q ^ 2 * y * z = N * (2 * N + D + E) := by
    calc
      q ^ 2 * y * z = (q * y) * (q * z) := by ring
      _ = (N + D) * (N + E) := by rw [hqy, hqz]
      _ = N * (2 * N + D + E) := by nlinarith [hprod]
  have hqsum : q * (y + z) = 2 * N + D + E := by
    nlinarith [hqy, hqz]
  have hqsum' : q * y + q * z = 2 * N + D + E := by
    nlinarith [hqsum]
  have hzero : q * (q * y * z - N * (y + z)) = 0 := by
    calc
      q * (q * y * z - N * (y + z)) = q ^ 2 * y * z - N * (q * y + q * z) := by ring
      _ = N * (2 * N + D + E) - N * (2 * N + D + E) := by rw [hqprod, hqsum']
      _ = 0 := by ring
  have hkey : q * y * z = N * (y + z) := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hq0)
  have hrecip : 1 / y + 1 / z = q / N := by
    field_simp [hy0, hz0, hN0]
    nlinarith [hkey]
  have hdiff : 4 / p - 1 / K = q / N := by
    field_simp [hp0, hK0, hN0]
    nlinarith [h4K, hNdef]
  nlinarith [hrecip, hdiff]

/- Natural-number input form of the moving-shift certificate.  This is the
   interface used when a search returns an integral factor certificate. -/
theorem moving_shift_certificate_nat
    (p q K N D E y z : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K) (hN : 0 < N)
    (hD : 0 < D) (hE : 0 < E)
    (h4K : 4 * K = p + q) (hNdef : N = p * K)
    (hprod : D * E = N ^ 2)
    (hqy : q * y = N + D) (hqz : q * z = N + E) :
    4 / (p : ℚ) = 1 / (K : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hEq : (0 : ℚ) < E := by exact_mod_cast hE
  have h4Kq : (4 : ℚ) * K = p + q := by exact_mod_cast h4K
  have hNdefq : (N : ℚ) = p * K := by exact_mod_cast hNdef
  have hprodq : (D : ℚ) * E = N ^ 2 := by exact_mod_cast hprod
  have hqyq : (q : ℚ) * y = N + D := by exact_mod_cast hqy
  have hqzq : (q : ℚ) * z = N + E := by exact_mod_cast hqz
  exact moving_shift_certificate (p : ℚ) (q : ℚ) (K : ℚ) (N : ℚ)
    (D : ℚ) (E : ℚ) (y : ℚ) (z : ℚ)
    hpq hqq hKq hNq hDq hEq h4Kq hNdefq hprodq hqyq hqzq

/- A general one-factor specialization of the moving-shift certificate.
   If d divides K and q divides K+d, the complementary factors can be taken
   as p*d and p*K*t.  This strictly contains the two earlier special cases
   where the quotient condition was tied to d+1 or p+d. -/
theorem moving_shift_one_factor_certificate
    (p q K a d t : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K)
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < t)
    (h4K : 4 * K = p + q) (hdt : d * t = K)
    (hqa : q * a = K + d) :
    4 / p = 1 / K + 1 / (p * a) + 1 / (p * a * t) := by
  have hN : 0 < p * K := by positivity
  have hD : 0 < p * d := by positivity
  have hE : 0 < p * K * t := by positivity
  have hNdef : p * K = p * K := rfl
  have hprod : (p * d) * (p * K * t) = (p * K) ^ 2 := by
    calc
      (p * d) * (p * K * t) = p ^ 2 * K * (d * t) := by ring
      _ = p ^ 2 * K ^ 2 := by rw [hdt]; ring
      _ = (p * K) ^ 2 := by ring
  have hqy : q * (p * a) = p * K + p * d := by
    calc
      q * (p * a) = p * (q * a) := by ring
      _ = p * (K + d) := by rw [hqa]
      _ = p * K + p * d := by ring
  have hqz : q * (p * a * t) = p * K + p * K * t := by
    calc
      q * (p * a * t) = p * t * (q * a) := by ring
      _ = p * t * (K + d) := by rw [hqa]
      _ = p * K + p * K * t := by
        rw [← hdt]
        ring
  have hcert := moving_shift_certificate p q K (p * K) (p * d)
    (p * K * t) (p * a) (p * a * t)
    hp hq hK hN hD hE h4K hNdef hprod hqy hqz
  simpa using hcert

theorem moving_shift_one_factor_certificate_nat
    (p q K a d t : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K)
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < t)
    (h4K : 4 * K = p + q) (hdt : d * t = K)
    (hqa : q * a = K + d) :
    4 / (p : ℚ) = 1 / (K : ℚ) +
      1 / (p * a : ℚ) + 1 / (p * a * t : ℚ) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  have h4Kq : (4 : ℚ) * K = p + q := by exact_mod_cast h4K
  have hdtq : (d : ℚ) * t = K := by exact_mod_cast hdt
  have hqaq : (q : ℚ) * a = K + d := by exact_mod_cast hqa
  have hcert := moving_shift_one_factor_certificate
    (p : ℚ) (q : ℚ) (K : ℚ) (a : ℚ) (d : ℚ) (t : ℚ)
    hpq hqq hKq haq hdq htq h4Kq hdtq hqaq
  convert hcert using 1 <;> norm_num [Nat.cast_mul, Nat.cast_add]

/- The complementary K^2-factor branch.  Here d*e=K^2 and the two
   divisibility equations are checked directly.  It captures certificates
   whose first complementary factor contains no factor p. -/
theorem moving_shift_k2_factor_certificate
    (p q K d e y z : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K)
    (hd : 0 < d) (he : 0 < e) (hy : 0 < y) (hz : 0 < z)
    (h4K : 4 * K = p + q) (hprod : d * e = K ^ 2)
    (hqy : q * y = p * K + d)
    (hqz : q * z = p * K + p ^ 2 * e) :
    4 / p = 1 / K + 1 / y + 1 / z := by
  have hN : 0 < p * K := by positivity
  have hE : 0 < p ^ 2 * e := by positivity
  have hNdef : p * K = p * K := rfl
  have hprod' : d * (p ^ 2 * e) = (p * K) ^ 2 := by
    calc
      d * (p ^ 2 * e) = p ^ 2 * (d * e) := by ring
      _ = p ^ 2 * K ^ 2 := by rw [hprod]
      _ = (p * K) ^ 2 := by ring
  have hcert := moving_shift_certificate p q K (p * K) d (p ^ 2 * e) y z
    hp hq hK hN hd hE h4K hNdef hprod' hqy hqz
  exact hcert

theorem moving_shift_k2_factor_certificate_nat
    (p q K d e y z : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K)
    (hd : 0 < d) (he : 0 < e) (hy : 0 < y) (hz : 0 < z)
    (h4K : 4 * K = p + q) (hprod : d * e = K ^ 2)
    (hqy : q * y = p * K + d)
    (hqz : q * z = p * K + p ^ 2 * e) :
    4 / (p : ℚ) = 1 / (K : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have heq : (0 : ℚ) < e := by exact_mod_cast he
  have hyq : (0 : ℚ) < y := by exact_mod_cast hy
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz
  have h4Kq : (4 : ℚ) * K = p + q := by exact_mod_cast h4K
  have hprodq : (d : ℚ) * e = K ^ 2 := by exact_mod_cast hprod
  have hqyq : (q : ℚ) * y = p * K + d := by exact_mod_cast hqy
  have hqzq : (q : ℚ) * z = p * K + p ^ 2 * e := by exact_mod_cast hqz
  exact moving_shift_k2_factor_certificate
    (p : ℚ) (q : ℚ) (K : ℚ) (d : ℚ) (e : ℚ) (y : ℚ) (z : ℚ)
    hpq hqq hKq hdq heq hyq hzq h4Kq hprodq hqyq hqzq

/- The p-factor K^2 branch.  When both complementary factors carry one
   factor p, the remaining factors multiply to K^2.  This records the
   exponent-one allocation separately from the branch above. -/
theorem moving_shift_p_factor_k2_certificate
    (p q K d e y z : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K)
    (hd : 0 < d) (he : 0 < e) (hy : 0 < y) (hz : 0 < z)
    (h4K : 4 * K = p + q) (hprod : d * e = K ^ 2)
    (hqy : q * y = p * K + p * d)
    (hqz : q * z = p * K + p * e) :
    4 / p = 1 / K + 1 / y + 1 / z := by
  have hN : 0 < p * K := by positivity
  have hD : 0 < p * d := by positivity
  have hE : 0 < p * e := by positivity
  have hNdef : p * K = p * K := rfl
  have hprod' : (p * d) * (p * e) = (p * K) ^ 2 := by
    calc
      (p * d) * (p * e) = p ^ 2 * (d * e) := by ring
      _ = p ^ 2 * K ^ 2 := by rw [hprod]
      _ = (p * K) ^ 2 := by ring
  have hcert := moving_shift_certificate p q K (p * K) (p * d) (p * e) y z
    hp hq hK hN hD hE h4K hNdef hprod' hqy hqz
  exact hcert

theorem moving_shift_p_factor_k2_certificate_nat
    (p q K d e y z : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K)
    (hd : 0 < d) (he : 0 < e) (hy : 0 < y) (hz : 0 < z)
    (h4K : 4 * K = p + q) (hprod : d * e = K ^ 2)
    (hqy : q * y = p * K + p * d)
    (hqz : q * z = p * K + p * e) :
    4 / (p : ℚ) = 1 / (K : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have heq : (0 : ℚ) < e := by exact_mod_cast he
  have hyq : (0 : ℚ) < y := by exact_mod_cast hy
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz
  have h4Kq : (4 : ℚ) * K = p + q := by exact_mod_cast h4K
  have hprodq : (d : ℚ) * e = K ^ 2 := by exact_mod_cast hprod
  have hqyq : (q : ℚ) * y = p * K + p * d := by exact_mod_cast hqy
  have hqzq : (q : ℚ) * z = p * K + p * e := by exact_mod_cast hqz
  exact moving_shift_p_factor_k2_certificate
    (p : ℚ) (q : ℚ) (K : ℚ) (d : ℚ) (e : ℚ) (y : ℚ) (z : ℚ)
    hpq hqq hKq hdq heq hyq hzq h4Kq hprodq hqyq hqzq

/- Exact algebra behind the fixed-q reduction.  If d/K=r/s and K=m*r*s,
   the first exponent allocation has its q-residue controlled by
   4*m*s^2+1.  This is an identity over the rationals. -/
theorem fixed_q_allocation_A_identity
    (p q K m r s : ℚ)
    (hs : s ≠ 0) (h4K : 4 * K = p + q) (hK : K = m * r * s) :
    p * K + K * r / s =
      K * r * (4 * m * s ^ 2 + 1) / s - q * K := by
  subst K
  have hp : p = 4 * (m * r * s) - q := by linarith [h4K]
  field_simp [hs]
  rw [hp]
  ring

/- The second exponent allocation has its q-residue controlled by r+s. -/
theorem fixed_q_allocation_B_identity
    (p K m r s : ℚ)
    (hs : s ≠ 0) (hK : K = m * r * s) :
    p * K + p * (K * r / s) = p * K * (r + s) / s := by
  field_simp [hs]
  ring

/- A finite fixed-template obstruction.  If p is 1 modulo q and the two
   positive factors r,s satisfy r+s<q, neither B's residue r+s nor the
   equivalent A residue r+p*s can be divisible by q.  The theorem is
   intentionally local and does not invoke any infinitude theorem. -/
theorem fixed_template_residue_obstruction
    (p q r s b : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hp : p = 1 + b * q)
    (hsmall : r + s < q) :
    ¬ q ∣ r + s ∧ ¬ q ∣ r + p * s := by
  have hpos : 0 < r + s := by omega
  have hfirst : ¬ q ∣ r + s := by
    intro hdiv
    have hle : q ≤ r + s := Nat.le_of_dvd hpos hdiv
    omega
  have hsecond : ¬ q ∣ r + p * s := by
    intro hdiv
    have hqextra : q ∣ (b * q) * s := by
      refine ⟨b * s, ?_⟩
      ring
    have hsum : q ∣ r + s := by
      apply (Nat.dvd_add_iff_left hqextra).2
      simpa [hp, Nat.mul_add, Nat.add_mul, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using hdiv
    exact hfirst hsum
  exact ⟨hfirst, hsecond⟩

/- The ED2-style certificate used in the external parameterization literature.
   The factor equation is the only nontrivial arithmetic input. -/
theorem ed2_certificate
    (p b c delta A : ℚ)
    (hp : 0 < p) (hb : 0 < b) (hc : 0 < c)
    (hdelta : 0 < delta) (hA : 0 < A)
    (hfactor : (4 * b - 1) * (4 * c - 1) = 4 * p * delta + 1)
    (hquot : A * delta = b * c) :
    4 / p = 1 / A + 1 / (b * p) + 1 / (c * p) := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hdelta0 : delta ≠ 0 := ne_of_gt hdelta
  have hlin : p * delta + b + c = 4 * b * c := by
    nlinarith [hfactor]
  field_simp [hp0, hb0, hc0, hA0, hdelta0]
  nlinarith [hquot, hlin]

/- A one-factor version of the moving-shift certificate.  If a divisor d of
   K=(p+q)/4 satisfies d+1=q*a, then t=K/d gives an explicit decomposition.
   This is a sufficient condition, not an assertion that such d always exists. -/
theorem fixed_shift_divisor_certificate
    (p q K a d t : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K)
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < t)
    (h4K : 4 * K = p + q) (hdt : d * t = K)
    (hqa : q * a = d + 1) :
    4 / p = 1 / K + 1 / (a * p * t) + 1 / (a * p * d * t) := by
  let s : ℚ := 4 * a * t - 1
  have hs : 0 < s := by
    dsimp [s]
    nlinarith
  have hW : a * p + 1 = s * d := by
    dsimp [s]
    nlinarith [h4K, hdt, hqa]
  have hshift : s + 1 = 4 * a * 1 * t := by
    dsimp [s]
    ring
  have hcert := modulator_certificate p a 1 s d t
    hp ha (by norm_num) hs hd ht hW hshift
  simpa [one_mul, hdt] using hcert

/- The twisted one-factor branch.  Here the congruence is p+d=q*a, and the
   third denominator no longer contains p. -/
theorem fixed_shift_twisted_divisor_certificate
    (p q K a d t : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K)
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < t)
    (h4K : 4 * K = p + q) (hdt : d * t = K)
    (hqa : q * a = p + d) :
    4 / p = 1 / K + 1 / (a * p * t) + 1 / (a * d * t) := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hK0 : K ≠ 0 := ne_of_gt hK
  have hdt0 : d * t ≠ 0 := mul_ne_zero (ne_of_gt hd) (ne_of_gt ht)
  have hmain : 4 / p - 1 / K = 1 / (a * p * t) + 1 / (a * d * t) := by
    field_simp [hp0, hK0, ne_of_gt ha, ne_of_gt hd, ne_of_gt ht]
    have hqform : 4 * K - p = q := by linarith [h4K]
    have htd : t * d = K := by nlinarith [hdt]
    rw [hqform, hqa]
    calc
      (p + d) * t * d = (p + d) * (t * d) := by ring
      _ = (p + d) * K := by rw [htd]
      _ = K * (d + p) := by ring
  nlinarith [hmain]

/- Integral-input forms of the two fixed-shift certificates.  These are the
   forms used by the executable searches, so the Lean statements expose the
   exact natural-number side conditions without requiring a cast at the call
   site. -/
theorem fixed_shift_divisor_certificate_nat
    (p q K a d t : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K)
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < t)
    (h4K : 4 * K = p + q) (hdt : d * t = K)
    (hqa : q * a = d + 1) :
    4 / (p : ℚ) =
      1 / (K : ℚ) +
      1 / (a * p * t : ℚ) +
      1 / (a * p * d * t : ℚ) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  have h4Kq : (4 : ℚ) * K = p + q := by exact_mod_cast h4K
  have hdtq : (d : ℚ) * t = K := by exact_mod_cast hdt
  have hqaq : (q : ℚ) * a = d + 1 := by exact_mod_cast hqa
  have hcert := fixed_shift_divisor_certificate
    (p : ℚ) (q : ℚ) (K : ℚ) (a : ℚ) (d : ℚ) (t : ℚ)
    hpq hqq hKq haq hdq htq h4Kq hdtq hqaq
  convert hcert using 1 <;> norm_num [Nat.cast_mul, Nat.cast_add]

theorem fixed_shift_twisted_divisor_certificate_nat
    (p q K a d t : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hK : 0 < K)
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < t)
    (h4K : 4 * K = p + q) (hdt : d * t = K)
    (hqa : q * a = p + d) :
    4 / (p : ℚ) =
      1 / (K : ℚ) +
      1 / (a * p * t : ℚ) +
      1 / (a * d * t : ℚ) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  have h4Kq : (4 : ℚ) * K = p + q := by exact_mod_cast h4K
  have hdtq : (d : ℚ) * t = K := by exact_mod_cast hdt
  have hqaq : (q : ℚ) * a = p + d := by exact_mod_cast hqa
  have hcert := fixed_shift_twisted_divisor_certificate
    (p : ℚ) (q : ℚ) (K : ℚ) (a : ℚ) (d : ℚ) (t : ℚ)
    hpq hqq hKq haq hdq htq h4Kq hdtq hqaq
  convert hcert using 1 <;> norm_num [Nat.cast_mul, Nat.cast_add]

/- A fixed certificate cannot work at a prime congruent to 1 modulo its
   divisor s.  This is a small obstruction to any proof based on a finite
   stock of preselected divisors. -/
theorem fixed_modulator_obstruction
    (a u s t p v : ℕ)
    (ha : 0 < a) (hu : 0 < u) (ht : 0 < t)
    (hshift : s + 1 = 4 * a * u * t)
    (hpmod : Nat.ModEq s p 1)
    (hcert : a * p + u = s * v) :
    False := by
  have ha_le : a ≤ a * u := Nat.le_mul_of_pos_right a hu
  have hu_le : u ≤ a * u := Nat.le_mul_of_pos_left u ha
  have hsum : a + u ≤ 2 * (a * u) := by
    calc
      a + u ≤ a * u + a * u := Nat.add_le_add ha_le hu_le
      _ = 2 * (a * u) := by ring
  have hprod : a * u ≤ a * u * t := Nat.le_mul_of_pos_right (a * u) ht
  have hprod2 : 2 * (a * u) ≤ 2 * (a * u * t) :=
    Nat.mul_le_mul_left 2 hprod
  have haupos : 0 < a * u := Nat.mul_pos ha hu
  have hquad : 2 * (a * u) + 2 ≤ 4 * (a * u) := by
    omega
  have hstep : 2 * (a * u) + 2 ≤ 2 * (a * u * t) + 2 :=
    Nat.add_le_add_right hprod2 2
  have hautpos : 0 < a * u * t := Nat.mul_pos haupos ht
  have hquad' : 2 * (a * u * t) + 2 ≤ 4 * (a * u * t) := by
    omega
  have hbound : a + u + 2 ≤ 4 * (a * u * t) := by
    exact (Nat.add_le_add_right hsum 2).trans (hstep.trans hquad')
  have hsform : 4 * (a * u * t) = s + 1 := by
    simpa [Nat.mul_assoc] using hshift.symm
  have hlt : a + u < s := by
    apply Nat.lt_of_succ_le
    simpa [Nat.succ_eq_add_one, hsform] using hbound
  have hdvd : s ∣ a * p + u := by
    refine ⟨v, ?_⟩
    simpa [Nat.mul_comm] using hcert
  have hzero : (a * p + u) % s = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmod : Nat.ModEq s (a * p + u) (a + u) := by
    have haa : Nat.ModEq s a a := Nat.ModEq.refl a
    have huu : Nat.ModEq s u u := Nat.ModEq.refl u
    have hpa : Nat.ModEq s (p * a) (1 * a) := hpmod.mul haa
    have hpa' : Nat.ModEq s (a * p) (a * 1) := by
      simpa [Nat.mul_comm] using hpa
    simpa using hpa'.add huu
  change (a * p + u) % s = (a + u) % s at hmod
  have hsmall : (a + u) % s = a + u := Nat.mod_eq_of_lt hlt
  omega

example :
    4 / (601 : ℚ) =
      1 / (14 * 11 - 1) +
      1 / (14 * 601) +
      1 / (14 * 601 * (14 * 11 - 1)) := by
  apply pplus4_factor_certificate (p := 601) (a := 14) (c := 11) <;> norm_num

example :
    4 / (409 : ℚ) =
      1 / ((13 : ℚ) * 8) +
      1 / (2 * 409 * 13 * 8) +
      1 / (2 * 409 * 8) := by
  apply complementary_factor_certificate (p := 409) (a := 2) (u := 13) (t := 8) <;> norm_num

example :
    4 / (409 : ℚ) =
      1 / ((13 : ℚ) * 1 * 8) +
      1 / (2 * 409 * 13 * 8) +
      1 / (2 * 409 * 1 * 8) := by
  apply modulator_certificate_nat 409 2 13 831 1 8 <;> norm_num

example :
    4 / (5569 : ℚ) =
      1 / ((1 : ℚ) * 237 * 6) +
      1 / (2 * 5569 * 1 * 6) +
      1 / (2 * 5569 * 237 * 6) := by
  apply modulator_certificate_nat 5569 2 1 47 237 6 <;> norm_num

example :
    4 / (9601 : ℚ) =
      1 / ((1 : ℚ) * 173 * 14) +
      1 / (2 * 9601 * 1 * 14) +
      1 / (2 * 9601 * 173 * 14) := by
  apply modulator_certificate_nat 9601 2 1 111 173 14 <;> norm_num

example :
    4 / (83449 : ℚ) =
      1 / ((1 : ℚ) * 394 * 53) +
      1 / (5 * 83449 * 1 * 53) +
      1 / (5 * 83449 * 394 * 53) := by
  apply modulator_certificate_nat 83449 5 1 1059 394 53 <;> norm_num

example :
    4 / (97 : ℚ) =
      1 / ((5 : ℚ) * 1 * 5) +
      1 / (2 * 97 * 5 * 5) +
      1 / (2 * 97 * 1 * 5) := by
  apply linear_family_certificate (n := 97) (a := 2) (u := 5) (v := 1) (t := 5)
    <;> norm_num

example :
    4 / (5101441 : ℚ) =
      1 / ((1 : ℚ) * 643425 * 2) +
      1 / (14 * 5101441 * 1 * 2) +
      1 / (14 * 5101441 * 643425 * 2) := by
  apply modulator_certificate_nat 5101441 14 1 111 643425 2 <;> norm_num

example :
    4 / (3830401 : ℚ) =
      1 / (957627 : ℚ) +
      1 / (25675951644002 : ℚ) +
      1 / (34327097442 : ℚ) := by
  apply moving_shift_certificate 3830401 107 957627 3668095418427
    2743658730489787 4904007867 25675951644002 34327097442 <;> norm_num

example :
    4 / (8803369 : ℚ) =
      1 / (2200869 : ℚ) +
      1 / (181085300330 : ℚ) +
      1 / (3293760527702370 : ℚ) := by
  apply moving_shift_certificate 8803369 107 2200869 19375061927661
    1065207649 352413001402225929 181085300330 3293760527702370 <;> norm_num

example :
    4 / (5569 : ℚ) =
      1 / (1422 : ℚ) + 1 / (12 * 5569 : ℚ) + 1 / (2844 * 5569 : ℚ) := by
  apply ed2_certificate 5569 12 2844 24 1422 <;> norm_num

example :
    4 / (97 : ℚ) =
      1 / (25 : ℚ) + 1 / (2 * 97 * 5 : ℚ) + 1 / (2 * 97 * 5 * 5 : ℚ) := by
  apply fixed_shift_divisor_certificate 97 3 25 2 5 5 <;> norm_num

example :
    4 / (193 : ℚ) =
      1 / (50 : ℚ) + 1 / (29 * 193 * 5 : ℚ) + 1 / (29 * 10 * 5 : ℚ) := by
  apply fixed_shift_twisted_divisor_certificate 193 7 50 29 10 5 <;> norm_num

example :
    4 / (97 : ℚ) =
      1 / (25 : ℚ) + 1 / (2 * 97 * 5 : ℚ) + 1 / (2 * 97 * 5 * 5 : ℚ) := by
  apply fixed_shift_divisor_certificate_nat 97 3 25 2 5 5 <;> norm_num

example :
    4 / (193 : ℚ) =
      1 / (50 : ℚ) + 1 / (29 * 193 * 5 : ℚ) + 1 / (29 * 10 * 5 : ℚ) := by
  apply fixed_shift_twisted_divisor_certificate_nat 193 7 50 29 10 5 <;> norm_num

example :
    4 / (3830401 : ℚ) =
      1 / (957627 : ℚ) +
      1 / (25675951644002 : ℚ) +
      1 / (34327097442 : ℚ) := by
  apply moving_shift_certificate_nat 3830401 107 957627 3668095418427
    2743658730489787 4904007867 25675951644002 34327097442 <;> norm_num

example :
    4 / (8803369 : ℚ) =
      1 / (2200869 : ℚ) +
      1 / (8803369 * 20570 : ℚ) +
      1 / (8803369 * 20570 * 18189 : ℚ) := by
  apply moving_shift_one_factor_certificate_nat 8803369 107 2200869 20570 121 18189 <;>
    norm_num

example :
    4 / (944329 : ℚ) =
      1 / (236094 : ℚ) +
      1 / (4743668991 : ℚ) +
      1 / (520563300901766 : ℚ) := by
  apply moving_shift_k2_factor_certificate_nat 944329 47 236094
    2031651 27436 4743668991 520563300901766 <;> norm_num

/- A finite counterexample to an over-broad diagonal-box lemma appearing in
   an external proposed Erdos-Straus route.  With g=6 and b'=c'=1, the lattice
   condition is u+v = 0 modulo 6, while alpha=gcd(6,2)=2 and d'=3.  The box
   [0,3) x [1,4) has both side lengths d'=3 but contains no lattice point. -/
theorem diagonal_box_gap_example :
    ∀ u v : ℕ, u < 3 → 1 ≤ v → v < 4 → (u + v) % 6 ≠ 0 := by
  intro u v hu hv₁ hv₄ hzero
  omega

#print axioms factor_identity
#print axioms exponent_box_saturation
#print axioms center_transport
#print axioms modulator_certificate
#print axioms pplus4_factor_certificate
#print axioms complementary_factor_certificate
#print axioms modulator_certificate_nat
#print axioms modulator_witness_iff
#print axioms modulator_dual_identity
#print axioms subgroup_product_obstruction
#print axioms dual_modulator_certificate
#print axioms fixed_modulator_obstruction
#print axioms linear_family_certificate
#print axioms moving_shift_certificate
#print axioms moving_shift_certificate_nat
#print axioms moving_shift_one_factor_certificate
#print axioms moving_shift_one_factor_certificate_nat
#print axioms moving_shift_k2_factor_certificate
#print axioms moving_shift_k2_factor_certificate_nat
#print axioms moving_shift_p_factor_k2_certificate
#print axioms moving_shift_p_factor_k2_certificate_nat
#print axioms fixed_q_allocation_A_identity
#print axioms fixed_q_allocation_B_identity
#print axioms fixed_template_residue_obstruction
#print axioms ed2_certificate
#print axioms fixed_shift_divisor_certificate
#print axioms fixed_shift_twisted_divisor_certificate
#print axioms fixed_shift_divisor_certificate_nat
#print axioms fixed_shift_twisted_divisor_certificate_nat
#print axioms diagonal_box_gap_example

end ErdosStrausTools






