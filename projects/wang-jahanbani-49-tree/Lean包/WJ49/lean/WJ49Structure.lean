import WJ49Real
set_option maxRecDepth 10000
namespace WJ
noncomputable section
open Matrix WithLp
private theorem absTotal (l : List Nat) (f : Nat → ℝ) (M : ℝ)
    (h : ∀ j ∈ l, |f j| ≤ M) : |total l f| ≤ (l.length : ℝ)*M := by
  induction l with
  | nil => simp [total]
  | cons i t ih =>
    have I := ih (fun j hj => h j (by simp [hj]))
    have J := h i (by simp)
    rw [total]
    calc
      _ ≤ |f i| + |total t f| := abs_add_le _ _
      _ ≤ _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith
theorem eigen_nonneg (G : Graph) (hg : Closed G) {z : ℝ} (he : Eigen G z) : 0 ≤ z := by
  obtain ⟨f,⟨t,ht,hft⟩,eq⟩ := he
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun i : I => |f i.val|) Finset.univ_nonempty
  have hi' (j : Nat) (hj : j ∈ vs) : |f j| ≤ |f i.val| :=
    hi ⟨j,List.mem_range.mp hj⟩ (Finset.mem_univ _)
  have pos : 0 < |f i.val| := (abs_pos.mpr hft).trans_le (hi' t ht)
  have mem : i.val ∈ vs := List.mem_range.mpr i.isLt
  have H := absTotal (G i.val) f |f i.val| (fun j hj => hi' j (hg _ mem _ hj))
  have eqi := eq i.val mem
  change (degree G i.val : ℝ)*f i.val + total (G i.val) f = z*f i.val at eqi
  have ee : total (G i.val) f = (z - (degree G i.val : ℝ))*f i.val := by linarith
  rw [ee,abs_mul] at H
  change |z-(degree G i.val : ℝ)| * |f i.val| ≤ (degree G i.val : ℝ) * |f i.val| at H
  have Z := abs_le.mp ((mul_le_mul_iff_of_pos_right pos).mp H)
  linarith
theorem radius_isGreatest (G : Graph) (hg : Closed G) (hs : Sym G) :
    IsGreatest ((fun z : ℝ => |z|) '' {z : ℝ | Module.End.HasEigenvalue (mat G).toEuclideanLin z}) (topQ G) := by
  obtain ⟨mem,hi⟩ := top_isGreatest G hs
  refine ⟨⟨topQ G,mem,abs_of_nonneg (eigen_nonneg G hg (eigenOf G hg mem))⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change |z| ≤ topQ G
  rw [abs_of_nonneg (eigen_nonneg G hg (eigenOf G hg hz))]
  exact hi hz
#print axioms radius_isGreatest
end
end WJ
namespace WJ
open Relation
def Adj49 (G : Graph) (i j : I) : Prop := j.val ∈ G i.val
def onceEdges (G : Graph) : List (Nat × Nat) :=
  vs.flatMap fun i => ((G i).filter (fun j => decide (i<j))).map (fun j => (i,j))
private theorem tProbe : ∀ i : I,
     (T i.val).Nodup ∧ i.val ∉ T i.val ∧
     (∀ j : I, Adj49 T i j ↔ Adj49 T j i) ∧
     (i.val ≠ 0 → ∃ j : I, j.val < i.val ∧ Adj49 T j i) := by
  unfold Adj49; decide +kernel
theorem tree49 :
    (∀ i : I, (T i.val).Nodup ∧ ¬ Adj49 T i i) ∧
    (∀ i j : I, Adj49 T i j ↔ Adj49 T j i) ∧
    (∀ i : I, ReflTransGen (Adj49 T) 0 i) ∧
    (onceEdges T).Nodup ∧ (onceEdges T).length + 1 = 49 := by
  refine ⟨fun i => ⟨(tProbe i).1,(tProbe i).2.1⟩,fun i => (tProbe i).2.2.1,?_,by decide +kernel,by decide +kernel⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : i.val = 0
    · have e : i = 0 := Fin.ext h
      subst i; exact ReflTransGen.refl
    · obtain ⟨j,less,edge⟩ := (tProbe i).2.2.2 h
      exact (ih j less).tail edge
#print axioms tree49
end WJ
namespace WJ
def arms49 (k : Nat) := (List.range k).map fun i =>
  (List.range ((47-i)/k+1)).map fun t => i+1+t*k
def linkArm (xs : List Nat) := (0::xs).zip xs
def Canonical (k : Nat) : Prop :=
  let P := arms49 k
  P.length = k ∧
  P.flatten.Perm ((List.range 48).map (·+1)) ∧
  (P.flatMap linkArm).Perm (onceEdges (spider k)) ∧
  (∀ p ∈ P, 0 < p.length) ∧
  (∀ p ∈ P, ∀ q ∈ P, p.length ≤ q.length+1)
set_option maxHeartbeats 0 in
theorem balanced49 : ∀ k : Fin 47, Canonical (k.val+2) := by
  unfold Canonical; decide +kernel
#print axioms balanced49
end WJ
namespace WJ
theorem simple49 : ∀ k : Fin 48, ∀ i : I,
    ((family k) i.val).Nodup ∧ i.val ∉ (family k) i.val := by decide +kernel
#print axioms simple49
end WJ
