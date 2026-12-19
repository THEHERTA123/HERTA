import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Push

open Finset ArithmeticFunction
namespace Hoft
abbrev S := ArithmeticFunction.sigma 1

-- This is the characterizing (least-element) definition of the OEIS term.
def Term (n a : ℕ) : Prop :=
  a ∣ S n ∧ ¬ a ∣ n ∧ ∀ b, b ∣ S n → ¬ b ∣ n → a ≤ b

private theorem geoSmall {p : ℕ} (hp : p.Prime) (j : ℕ) :
    S (p ^ j) < 2 * p ^ j := by
  rw [sigma_one_apply_prime_pow hp]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h : 2 * p ^ j ≤ p ^ (j+1) := by
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hp.two_le
    omega

private theorem geoCoprime {p : ℕ} (hp : p.Prime) (j : ℕ) :
    p.Coprime (S (p ^ j)) := by
  rw [hp.coprime_iff_not_dvd, sigma_one_apply_prime_pow hp]
  induction j with
  | zero => simpa using hp.not_dvd_one
  | succ j ih =>
    rw [Finset.sum_range_succ]
    exact fun h => ih ((Nat.dvd_add_iff_left (dvd_pow_self p (by omega : j+1 ≠ 0))).mpr h)

private theorem prime_missing {n a : ℕ} (hn : 2 ≤ n) (H : Term n a) (ha : n < a) :
    ∃ p, p.Prime ∧ n < p ∧ p ∣ S n := by
  have hn0 : n ≠ 0 := by omega
  have ha0 : 0 < a := by omega
  have bad := H.2.1
  rw [Nat.dvd_iff_prime_pow_dvd_dvd n a] at bad
  push Not at bad
  obtain ⟨p, k, hp, hpa, hpn⟩ := bad
  let v := n.factorization p
  let z := n / p^v
  have hv : v < k := by
    simpa [v, hp.pow_dvd_iff_le_factorization hn0] using hpn
  have pd : p^(v+1) ∣ a := (pow_dvd_pow p hv).trans hpa
  have pn : ¬p^(v+1) ∣ n := by
    rw [hp.pow_dvd_iff_le_factorization hn0]; dsimp [v]; omega
  have aeq : a = p^(v+1) := le_antisymm (H.2.2 _ (pd.trans H.1) pn) (Nat.le_of_dvd ha0 pd)
  have hs : p^(v+1) ∣ S n := pd.trans H.1
  have fac : p^v*z = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpvpos : 0 < p^v := pow_pos hp.pos v
  have hz : z < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p^v)
    calc
      p^v*z = n := fac
      _ < a := ha
      _ = p^v*p := aeq.trans (pow_succ _ _)
  by_cases hv0 : v = 0
  · refine ⟨p,hp,?_,?_⟩
    · simpa [aeq,hv0] using ha
    · simpa [hv0] using hs
  · exfalso
    have hc : (p^v).Coprime z := (Nat.coprime_ordCompl hp hn0).pow_left _
    have sf : S n = S (p^v) * S z := by
      calc
       S n = S (p^v*z) := congrArg S fac.symm
       _ = _ := isMultiplicative_sigma.map_mul_of_coprime hc
    rw [sf] at hs
    have cop := (geoCoprime hp v).pow_left (v+1)
    have hzdiv : p^(v+1) ∣ S z := cop.dvd_of_dvd_mul_left hs
    have hzpos : 0 < z := Nat.ordCompl_pos p hn0
    have hzpos' : 0 < S z := sigma_pos 1 z (by omega)
    have low : p^2 ≤ S z :=
      le_trans (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ v+1)) (Nat.le_of_dvd hzpos' hzdiv)
    have up : S z ≤ z^2 := sigma_le_pow_succ 1 z
    have : z ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hz (by decide)
    omega

theorem conjecture4 {n a : ℕ} (hn : 2 ≤ n) (h : Term n a) (ha : n < a) :
    a = S n := by
  obtain ⟨p,hp,hnp,hd⟩ := prime_missing hn h ha
  have hn0 : n ≠ 0 := by omega
  have eqn := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hn0
  rw [eqn,hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨q,hq,hdq⟩ := hd
  have hqprime := Nat.prime_of_mem_primeFactors hq
  let t := q^(n.factorization q)
  have hq' : p ∣ S t := by
    simpa [t,sigma_one_apply_prime_pow hqprime] using hdq
  have htpos : 0 < t := Nat.ordProj_pos n q
  have hst : S t < 2*t := geoSmall hqprime _
  have hpst : p ≤ S t := Nat.le_of_dvd (sigma_pos 1 t htpos.ne') hq'
  have htn : t ∣ n := Nat.ordProj_dvd n q
  have et : t = n := (Nat.eq_of_dvd_of_lt_two_mul hn0 htn (by omega)).symm
  rw [et] at hst hq'
  have shp : S n = p :=
    Nat.eq_of_dvd_of_lt_two_mul (sigma_pos 1 n hn0).ne' hq' (by omega)
  have da : a ∣ p := by simpa [shp] using h.1
  rcases (Nat.dvd_prime hp).mp da with h1|h2
  · omega
  · exact h2.trans shp.symm
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, d ∣ S n ∧ ¬d ∣ n then Nat.find h else 0

theorem candidate_exists {n : ℕ} (hn : 2 ≤ n) : ∃ d : ℕ, d ∣ S n ∧ ¬ d ∣ n := by
  have one : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
  have pos : 1 ≤ ∑ i ∈ n.properDivisors, i :=
    Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) one
  have lt : n < S n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  exact ⟨S n, dvd_rfl, fun hd => (Nat.not_le_of_lt lt) (Nat.le_of_dvd (by omega) hd)⟩

theorem term_a {n : ℕ} (hn : 2 ≤ n) : Term n (a n) := by
  classical
  have H := candidate_exists hn
  rw [show a n = Nat.find H by simp [a,H]]
  exact ⟨(Nat.find_spec H).1,(Nat.find_spec H).2, fun b h1 h2 => Nat.find_min' H ⟨h1,h2⟩⟩

theorem hoft_four {n : ℕ} (hn : 2 ≤ n) (h : n < a n) : a n = S n :=
  conjecture4 hn (term_a hn) h

#print axioms term_a
#print axioms hoft_four
end Hoft
