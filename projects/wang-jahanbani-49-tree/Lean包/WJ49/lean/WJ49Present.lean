import WJ49Arms
import WJ49Sound
namespace WJ
abbrev ArmSlot := Option (Nat × Nat)
abbrev J49 := Fin 49
def slots : List Nat → List (Nat × Nat)
| [] => []
| l::ls => (List.range l).map (fun j => (0,j)) ++ (slots ls).map (fun (i,j) => (i+1,j))
def vertices (ls : List Nat) : List ArmSlot := none :: (slots ls).map some
theorem slotsLength (ls : List Nat) : (slots ls).length=ls.sum := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp [slots,ih]
theorem slotsMem (ls : List Nat) (i j : Nat) : (i,j) ∈ slots ls ↔ j < ls.getD i 0 := by
  induction ls generalizing i with
  | nil => simp [slots,List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp [slots,List.getD]
    | succ i => simpa [slots,List.getD] using ih i
def linked : ArmSlot → ArmSlot → Bool
| none,none => false
| none,some (_,j) | some (_,j),none => j==0
| some (i,j),some (i',j') => i==i' && (j+1==j' || j'+1==j)
structure ArmPair (a b : List Nat) where
  f : Nat → Nat
  g : Nat → Nat
  gf : ∀ i, g (f i)=i
  fg : ∀ i, f (g i)=i
  widths : ∀ i, b.getD (f i) 0 = a.getD i 0
def liftIndex (f : Nat → Nat) : Nat → Nat | 0 => 0 | i+1 => f i+1
def swap01 : Nat → Nat | 0 => 1 | 1 => 0 | i+2 => i+2
theorem armPairOfPerm {a b : List Nat} (hp : a.Perm b) : Nonempty (ArmPair a b) := by
  induction hp with
  | nil => exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩
  | cons x p ih =>
    obtain ⟨s⟩ := ih
    refine ⟨⟨liftIndex s.f,liftIndex s.g,?_,?_,?_⟩⟩
    · intro i; cases i <;> simp [liftIndex,s.gf]
    · intro i; cases i <;> simp [liftIndex,s.fg]
    · intro i; cases i with
      | zero => rfl
      | succ i => exact s.widths i
  | swap x y a =>
    refine ⟨⟨swap01,swap01,?_,?_,?_⟩⟩ <;> intro i <;>
      (cases i with | zero => rfl | succ i => cases i <;> rfl)
  | trans p q ih jh =>
    obtain ⟨s⟩ := ih; obtain ⟨t⟩ := jh
    exact ⟨⟨t.f ∘ s.f,s.g ∘ t.g,by simp [Function.comp_def,s.gf,t.gf],
      by simp [Function.comp_def,s.fg,t.fg],fun i => (t.widths (s.f i)).trans (s.widths i)⟩⟩
def renSlot (f : Nat → Nat) : ArmSlot → ArmSlot
| none => none
| some (i,j) => some (f i,j)
theorem renSlots {a b : List Nat} (s : ArmPair a b) (v : ArmSlot) :
    renSlot s.f v ∈ vertices b ↔ v ∈ vertices a := by
  rcases v with _|⟨i,j⟩
  · simp [renSlot,vertices]
  · simp [renSlot,vertices,slotsMem]; change (j < b.getD (s.f i) 0) ↔ j < a.getD i 0; rw [s.widths]
theorem renLinked {a b : List Nat} (s : ArmPair a b) (v w : ArmSlot) :
    linked (renSlot s.f v) (renSlot s.f w) = linked v w := by
  have E (i j : Nat) : (s.f i == s.f j) = (i==j) := by
    by_cases h : i=j
    · simp [h]
    · have hj : s.f i ≠ s.f j := fun t => h (by simpa [s.gf] using congrArg s.g t)
      rw [beq_eq_false_iff_ne.mpr hj,beq_eq_false_iff_ne.mpr h]
  rcases v with _|⟨i,j⟩ <;> rcases w with _|⟨k,l⟩ <;> simp [linked,renSlot,E]
-- A rooted collection of vertex-labelled paths, described by their actual arm index and depth.
-- The permutation says that the root and the vertices at each position cover the 49 labels.
structure ArmPresentation (G : Graph) (len : List Nat) (code : J49 → ArmSlot) : Prop where
  cover : ((List.finRange 49).map code).Perm (vertices len)
  one : ∀ i j, code i=code j → i=j
  edges : ∀ i j, (j.val ∈ G i.val) ↔ linked (code i) (code j) = true
def naturalLen (k : Nat) := (List.range k).map fun i => (47-i)/k+1
def naturalCode (k : Nat) (i : J49) : ArmSlot := if i.val=0 then none else some ((i.val-1)%k,(i.val-1)/k)
def goodK (k' : Fin 47) : Prop :=  let k := k'.val+2
    let len := naturalLen k
    let c := naturalCode k
    len.length=k ∧ len.sum=48 ∧ (∀ a ∈ len, ∀ b ∈ len, a≤b+1) ∧
    ((List.finRange 49).map c).Perm (vertices len) ∧
    (∀ i j : J49, c i=c j → i=j) ∧
    (∀ i j : J49,(j.val ∈ spider k i.val) ↔ linked (c i) (c j)=true)
instance (k : Fin 47) : Decidable (goodK k) := by unfold goodK; infer_instance
end WJ
