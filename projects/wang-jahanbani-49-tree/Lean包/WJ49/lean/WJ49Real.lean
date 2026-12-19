import WJ49Sound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Rayleigh
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
namespace WJ
noncomputable section
open Matrix WithLp
open scoped BigOperators RealInnerProductSpace
abbrev I := Fin 49
abbrev E := EuclideanSpace ℝ I
def mat (G : Graph) : Matrix I I ℝ :=
  Matrix.diagonal (fun i : I => (degree G i.val : ℝ)) +
    Matrix.of (fun i j : I => ((G i.val).count j.val : ℝ))
def index2 (G : Graph) : ℝ := orderedWeight G (edgeVal Real.sqrt)
def extV (y : I → ℝ) (n : Nat) : ℝ := if h : n < 49 then y ⟨n,h⟩ else 0
private theorem totApp (l t : List Nat) (f : Nat → ℝ) :
    total (l++t) f = total l f + total t f := by
  induction l with
  | nil => simp [total]
  | cons i l ih => simp [total,ih,add_assoc]
private theorem totRange (n : Nat) (f : Nat → ℝ) :
    total (List.range n) f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [List.range_succ,totApp,Finset.sum_range_succ,ih,total]
theorem totalVS (f : Nat → ℝ) : total vs f = ∑ i : I, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  exact totRange 49 f
private theorem countSum (l : List Nat) (f : Nat → ℝ) (h : ∀ t ∈ l,t <49) :
    ∑ j : I, (l.count j.val : ℝ)*f j.val = total l f := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    let i' : I := ⟨i,h i (by simp)⟩
    have H (j : I) : (((i::l).count j.val : Nat) : ℝ)*f j.val =
        (l.count j.val : ℝ)*f j.val + if i'=j then f j.val else 0 := by
      by_cases e : i' = j
      · subst j; simp [List.count_cons,i',add_mul]
      · have u : i ≠ j.val := fun he => e (Fin.ext he)
        simp [List.count_cons,u,e]
    simp only [H, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,ite_true]
    rw [ih (fun t ht => h t (by simp [ht]))]
    simp [total,i',add_comm]
def Closed (G : Graph) := ∀ i ∈ vs, ∀ j ∈ G i, j ∈ vs
def Sym (G : Graph) := ∀ i j : I, (G i.val).count j.val = (G j.val).count i.val
theorem applyMat (G : Graph) (hg : Closed G) (f : Nat → ℝ) (i : I) :
    (mat G *ᵥ fun j : I => f j.val) i = Q G f i.val := by
  have hbound : ∀ t ∈ G i.val,t<49 := fun t ht => List.mem_range.mp (hg i (List.mem_range.mpr i.isLt) t ht)
  simp only [mat, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  change _ + ∑ j : I, ((G i.val).count j.val : ℝ)*f j.val = _
  rw [countSum _ _ hbound]
  rfl
theorem herm (G : Graph) (h : Sym G) : (mat G).IsHermitian := by
  apply Matrix.IsHermitian.add
  · exact Matrix.isHermitian_diagonal _
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [h i j]
end
end WJ
namespace WJ
noncomputable section
open Matrix WithLp
open scoped RealInnerProductSpace
def rq (G : Graph) (x : E) : ℝ := inner ℝ ((mat G).toEuclideanLin x) x / ‖x‖^2
def topQ (G : Graph) : ℝ := ⨆ (x : {x : E // x ≠ 0}), rq G x.val
private theorem rayBound (G : Graph) : BddAbove (Set.range fun x : {x : E // x ≠ 0} => rq G x.val) := by
  refine ⟨‖(mat G).toEuclideanLin.toContinuousLinearMap‖,?_⟩
  rintro _ ⟨v,rfl⟩
  exact (le_abs_self _).trans ((mat G).toEuclideanLin.toContinuousLinearMap.rayleighQuotient_le_norm v.val)
private theorem massEq (f : Nat → ℝ) :
    mass f = ‖(toLp 2 (fun i : I => f i.val) : E)‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact totalVS _
private theorem applyE (G : Graph) (hg : Closed G) (f : Nat → ℝ) (i : I) :
    (mat G).toEuclideanLin (toLp 2 (fun j : I => f j.val)) i = Q G f i := by
  exact applyMat G hg f i
private theorem energyEq (G : Graph) (hg : Closed G) (f : Nat → ℝ) :
    energy G f = inner ℝ ((mat G).toEuclideanLin (toLp 2 (fun j : I => f j.val)))
      (toLp 2 (fun j : I => f j.val) : E) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change total vs _ = ∑ i : I, f i.val * star ((mat G).toEuclideanLin (toLp 2 (fun j : I => f j.val)) i)
  simp only [star_trivial,applyE G hg, totalVS]
theorem eigenOf (G : Graph) (hg : Closed G) {z : ℝ} (H : Module.End.HasEigenvalue (mat G).toEuclideanLin z) : Eigen G z := by
  obtain ⟨u,eu,nonzero⟩ := H.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at eu
  let f := extV (fun j : I => u j)
  have reprU : toLp 2 (fun j : I => f j.val) = u := by ext i; simp [f,extV]
  have nz : ∃ i : I, u i ≠ 0 := by
    by_contra! ho
    exact nonzero (by ext i; simpa using ho i)
  obtain ⟨i,hi⟩ := nz
  refine ⟨f,⟨i.val,List.mem_range.mpr i.isLt,by simpa [f,extV] using hi⟩,?_⟩
  intro j hj
  let j' : I := ⟨j,List.mem_range.mp hj⟩
  have k := congrArg (fun v : E => v j') eu
  rw [←applyE G hg f j',reprU]
  simpa [f,extV,j',List.mem_range.mp hj] using k
theorem eigenTop (G : Graph) (hg : Closed G) (hs : Sym G) : Eigen G (topQ G) := by
  exact eigenOf G hg ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (herm G hs)).hasEigenvalue_iSup_of_finiteDimensional)
private theorem witnessBound (G : Graph) (hg : Closed G) (f : Nat → ℝ) (hm : 0 < mass f) :
    energy G f / mass f ≤ topQ G := by
  let u : E := toLp 2 (fun j : I => f j.val)
  have hn : u ≠ 0 := by
    intro e; rw [massEq] at hm; change 0 < ‖u‖^2 at hm
    simp [e] at hm
  have h := le_ciSup (rayBound G) (⟨u,hn⟩ : {x : E // x ≠ 0})
  change inner ℝ ((mat G).toEuclideanLin u) u / ‖u‖^2 ≤ topQ G at h
  rw [energyEq G hg f, massEq f]
  exact h
end
end WJ
namespace WJ
noncomputable section
open Matrix WithLp
open scoped RealInnerProductSpace
theorem top_isGreatest (G : Graph) (hs : Sym G) :
    IsGreatest {t : ℝ | Module.End.HasEigenvalue (mat G).toEuclideanLin t} (topQ G) := by
  refine ⟨(Matrix.isSymmetric_toEuclideanLin_iff.mpr (herm G hs)).hasEigenvalue_iSup_of_finiteDimensional,?_⟩
  intro t ht
  obtain ⟨u,eu,hn⟩ := ht.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at eu
  have H := le_ciSup (rayBound G) (⟨u,hn⟩ : {x : E // x ≠ 0})
  change inner ℝ ((mat G).toEuclideanLin u) u / ‖u‖^2 ≤ topQ G at H
  rw [eu,real_inner_smul_left,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))] at H
  exact H
theorem edgeVal_eq (d e : Nat) (hd : 0 < d) (he : 0 < e) :
    edgeVal Real.sqrt d e = Real.sqrt (((d:ℝ)/e)^2 + ((e:ℝ)/d)^2) := by
  have d0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e0 : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
  apply (sq_eq_sq₀ (by unfold edgeVal; positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  unfold edgeVal
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
#print axioms top_isGreatest
#print axioms edgeVal_eq
end
end WJ
namespace WJ
noncomputable section
open Matrix WithLp
abbrev family (k : Fin 48) : Graph := if k.val = 47 then T else spider (k.val+2)
set_option maxHeartbeats 0 in
private theorem verified : ∀ k : Fin 48, let G := family k
    vs.all (fun i => (G i).all (fun j => decide (j<49))) = true ∧
    vs.all (fun i => (G i).all (fun j => decide ((G i).count j = (G j).count i))) = true ∧
    1 ∈ G 0 ∧ 0 < degree G 0 ∧ 0 < degree G 1 := by decide +kernel
private theorem closedF (k : Fin 48) : Closed (family k) := by
  intro i hi j hj
  exact List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (verified k).1 i hi) j hj))
private theorem symF (k : Fin 48) : Sym (family k) := by
  let G := family k
  have e (i j : I) (h : j.val ∈ G i.val) : (G i.val).count j.val = (G j.val).count i.val :=
    of_decide_eq_true <| List.all_eq_true.mp
      (List.all_eq_true.mp (verified k).2.1 i.val (List.mem_range.mpr i.isLt)) j.val h
  intro i j
  change (G i.val).count j.val = (G j.val).count i.val
  by_cases h : j.val ∈ G i.val
  · exact e i j h
  by_cases h' : i.val ∈ G j.val
  · exact (e j i h').symm
  simp [List.count_eq_zero_of_not_mem h, List.count_eq_zero_of_not_mem h']
private theorem posTot (l : List Nat) (f : Nat → ℝ) (nn : ∀ j, 0 ≤ f j) :
    0 ≤ total l f ∧ ((∃ j ∈ l, 0 < f j) → 0 < total l f) := by
  induction l with
  | nil => simp [total]
  | cons i t ih =>
    refine ⟨add_nonneg (nn i) ih.1,?_⟩
    rintro ⟨j,hj,hp⟩
    rcases List.mem_cons.mp hj with e|m
    · subst j; exact add_pos_of_pos_of_nonneg hp ih.1
    · exact add_pos_of_nonneg_of_pos (nn i) (ih.2 ⟨j,m,hp⟩)
private theorem indexPos (k : Fin 48) : 0 < index2 (family k) := by
  let G := family k
  have nn (i j : Nat) : 0 ≤ edgeVal Real.sqrt (degree G i) (degree G j) := by
    unfold edgeVal; positivity
  have hp : 0 < edgeVal Real.sqrt (degree G 0) (degree G 1) := by
    have dp : 0 < (degree G 0 : ℝ) := Nat.cast_pos.mpr (verified k).2.2.2.1
    have ep : 0 < (degree G 1 : ℝ) := Nat.cast_pos.mpr (verified k).2.2.2.2
    unfold edgeVal; positivity
  apply (posTot vs _ (fun i => (posTot (G i) _ (nn i)).1)).2
  exact ⟨0,by decide,(posTot (G 0) _ (nn 0)).2 ⟨1,(verified k).2.2.1,hp⟩⟩

def ratio (G : Graph) := topQ G / (index2 G/2)
theorem strict49 (k : Fin 47) :
    ratio (spider (k.val+2)) < 1009/10000 ∧ 1009/10000 < ratio T := by
  let j : Fin 48 := ⟨k.val,by omega⟩
  have ej : family j = spider (k.val+2) := by simp [family,j,show k.val≠47 by omega]
  have eT : family 47 = T := rfl
  obtain ⟨lower,upper⟩ := root49 Real.sqrt (fun t h => ⟨Real.sqrt_nonneg t,Real.sq_sqrt h⟩)
  have ev := eigenTop (family j) (closedF j) (symF j)
  rw [ej] at ev
  have bound := upper k _ ev
  have p1 := indexPos j
  have p2 := indexPos 47
  rw [ej] at p1
  rw [eT] at p2
  obtain ⟨y,hm,h⟩ := lower
  have H := witnessBound (family 47) (closedF 47) y hm
  rw [eT] at H
  have U := (div_le_iff₀ hm).mp H
  change 1009*index2 T*mass y < 2*10000*energy T y at h
  change 2*10000*topQ (spider (k.val+2)) < 1009*index2 (spider (k.val+2)) at bound
  have L : 1009*index2 T < 20000*topQ T := by
    apply (mul_lt_mul_iff_of_pos_right hm).mp
    nlinarith only [h, U]
  constructor
  · apply (div_lt_iff₀ (half_pos p1)).mpr
    linarith
  · apply (lt_div_iff₀ (half_pos p2)).mpr
    linarith
#print axioms strict49
end
end WJ
