import Std
namespace WJ
def closeLengths (l : List Nat) := ∀ a ∈ l, ∀ b ∈ l, a ≤ b+1
private theorem ub (l : List Nat) (k : Nat) (h : ∀ b ∈ l, b ≤ k) :
    l.sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₀ := h a (by simp)
    have hh := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
private theorem lb (l : List Nat) (k : Nat) (h : ∀ b ∈ l, k ≤ b) :
    l.length*k ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₀ := h a (by simp)
    have hh := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
private theorem nextMem (x : Nat) (a b : List Nat)
    (ca : closeLengths (x::a)) (cb : closeLengths b)
    (hl : (x::a).length=b.length) (hs : (x::a).sum=b.sum) : x ∈ b := by
  apply Classical.byContradiction; intro no
  by_cases hh : ∃ z ∈ b, x < z
  · obtain ⟨z,hz,xz⟩ := hh
    have allb (j : Nat) (hj : j ∈ b) : x+1 ≤ j := by
      have h := cb z hz j hj
      by_cases e : j = x
      · exact False.elim (no (e ▸ hj))
      · omega
    have A := ub a (x+1) (fun j hj => ca j (by simp [hj]) x (by simp))
    have B := lb b (x+1) allb
    rw [←hl,List.length_cons,Nat.add_mul,Nat.one_mul] at B
    simp only [List.sum_cons] at hs; omega
  · have allb (j : Nat) (hj : j ∈ b) : j < x := by
      have h : ¬x < j := fun e => hh ⟨j,hj,e⟩
      have n : j≠x := fun e => no (e ▸ hj)
      omega
    have xp : 0<x := by
      cases b with
      | nil => simp at hl
      | cons j ls => have := allb j (by simp); omega
    have B := ub b (x-1) (fun j hj => by have := allb j hj; omega)
    have A := lb a (x-1) (fun j hj => by have := ca x (by simp) j (by simp [hj]); omega)
    rw [←hl,List.length_cons,Nat.add_mul,Nat.one_mul] at B
    simp only [List.sum_cons] at hs; omega
theorem balancedLengths_perm (a b : List Nat) (ca : closeLengths a) (cb : closeLengths b)
    (hl : a.length=b.length) (hs : a.sum=b.sum) : a.Perm b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    have h := nextMem x a b ca cb hl hs
    have e := List.perm_cons_erase h
    have p := e.length_eq
    have q := e.sum_nat
    simp only [List.length_cons] at hl p
    simp only [List.sum_cons] at hs q
    have t := ih (b.erase x) (fun i hi j hj => ca i (by simp [hi]) j (by simp [hj]))
      (fun i hi j hj => cb i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj))
      (by omega) (by omega)
    exact (t.cons x).trans e.symm
#print axioms balancedLengths_perm
end WJ
