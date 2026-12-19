import Hoft

namespace HoftAudit

-- Standalone OEIS specification, using the finite set of positive divisors
-- and their sum, not the abbreviation Hoft.S.
def sigma (n : ℕ) : ℕ := n.divisors.sum id

def OriginalTerm (n k : ℕ) : Prop :=
  0 < k ∧ k ∣ sigma n ∧ ¬ k ∣ n ∧
    ∀ j, 0 < j → j ∣ sigma n → ¬ j ∣ n → k ≤ j

theorem equals_sigma (n : ℕ) : Hoft.S n = sigma n := by
  simpa [sigma] using ArithmeticFunction.sigma_one_apply n

theorem original_term (n : ℕ) (hn : 2 ≤ n) : OriginalTerm n (Hoft.a n) := by
  obtain ⟨D, N, M⟩ := Hoft.term_a hn
  have hs : 0 < Hoft.S n := ArithmeticFunction.sigma_pos 1 n (by omega)
  have pos : 0 < Hoft.a n := Nat.pos_of_dvd_of_pos D hs
  exact ⟨pos, (equals_sigma n) ▸ D, N,
    fun j _ dj nj => M j ((equals_sigma n).symm ▸ dj) nj⟩

-- The hypotheses are exactly the original definition and its fourth question.
theorem fourth_oeis (n k : ℕ) (hn : 2 ≤ n) (hk : OriginalTerm n k) (lt : n < k) :
    k = sigma n := by
  obtain ⟨_, kd, kn, km⟩ := hk
  obtain ⟨ap, ad, an, am⟩ := original_term n hn
  have h : k = Hoft.a n := Nat.le_antisymm (km _ ap ad an) (am _ (by omega) kd kn)
  subst k
  exact (Hoft.hoft_four hn lt).trans (equals_sigma n)

#print axioms original_term
#print axioms fourth_oeis
end HoftAudit
