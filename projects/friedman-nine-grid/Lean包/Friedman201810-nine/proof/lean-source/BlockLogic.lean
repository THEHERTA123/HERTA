import PLogic
namespace Fmin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def point (t w : Nat) : Bool :=
  t < w && (List.range ((min (t*w) (1+65519/(t*w)))+1)).any fun z =>
    2 < z && t*w%z == 0 && 546 ≤ z*w &&
      (List.range ((z+1)/2)).any fun u =>
        u>0 && t*u*(z-u)*w ≤ 65519 && bad (z*w) z u t
def testBlock (t lo len : Nat) : Bool :=
  (List.range len).any (fun i => point t (lo+i))
def No (t lo hi : Nat) : Prop :=
  ∀ w, lo ≤ w → w < hi → point t w = false
theorem blockNo (t lo len : Nat) (h : testBlock t lo len = false) : No t lo (lo+len) := by
  intro w a b
  cases e : point t w with
  | false => rfl
  | true =>
    have hb : testBlock t lo len = true := by
      apply List.any_eq_true.mpr
      exact ⟨w-lo,List.mem_range.mpr (by omega),by simpa [show lo+(w-lo)=w by omega] using e⟩
    simp_all
theorem joinNo {t a b c : Nat} (p : No t a b) (q : No t b c) : No t a c := by
  intro w lo hi
  by_cases hw : w < b
  · exact p w lo hw
  · exact q w (by omega) hi
theorem totalNo (t : Nat) (p : No t 0 (65519/(2*t)+1)) : pScan t = false := by
  cases e : pScan t with
  | false => rfl
  | true =>
    obtain ⟨w,hw,h⟩ := List.any_eq_true.mp (show (List.range (65519/(2*t)+1)).any (point t) = true from e)
    have hp := p w (Nat.zero_le _) (List.mem_range.mp hw)
    simp_all
end Fmin
