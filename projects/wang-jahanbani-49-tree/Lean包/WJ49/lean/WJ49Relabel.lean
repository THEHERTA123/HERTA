import WJ49Structure

set_option linter.unusedSimpArgs false
namespace WJ
noncomputable section
open Matrix WithLp
open scoped BigOperators RealInnerProductSpace

/-- In an undirected simple graph the counts are 0 or 1, so this is precisely
preservation and reflection of adjacency under a bijection; it even allows
adjacency lists in different orders. -/
def IsRelabel (G H : Graph) (e : I ≃ I) : Prop :=
  ∀ i j : I, (G i.val).count j.val = (H (e i).val).count (e j).val

theorem IsRelabel.of_adj {G H : Graph} (e : I ≃ I)
    (ng : ∀ i : I, (G i.val).Nodup) (nh : ∀ i : I, (H i.val).Nodup)
    (h : ∀ i j : I, Adj49 G i j ↔ Adj49 H (e i) (e j)) : IsRelabel G H e := by
  intro i j
  simp only [List.nodup_iff_count_eq_ite.mp (ng i), List.nodup_iff_count_eq_ite.mp (nh (e i))]
  by_cases a : Adj49 G i j <;> simp_all [Adj49]

theorem IsRelabel.rev {G H : Graph} {e : I ≃ I} (h : IsRelabel G H e) :
    IsRelabel H G e.symm := by
  intro i j
  simpa using (h (e.symm i) (e.symm j)).symm

private theorem countSum' (l : List Nat) (f : Nat → ℝ) (h : ∀ t ∈ l,t <49) :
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

private theorem totalOne (l : List Nat) : total l (fun _ => (1:ℝ)) = l.length := by
  induction l with
  | nil => simp [total]
  | cons i l ih => simp [total,ih,add_comm]

private theorem degreeCount (G : Graph) (hg : Closed G) (i : I) :
    (degree G i.val : ℝ) = ∑ j : I, ((G i.val).count j.val : ℝ) := by
  have h := countSum' (G i.val) (fun _ => (1:ℝ))
    (fun t ht => List.mem_range.mp (hg _ (List.mem_range.mpr i.isLt) _ ht))
  simpa [totalOne,degree] using h.symm

theorem IsRelabel.degree_eq {G H : Graph} {e : I ≃ I} (h : IsRelabel G H e)
    (hg : Closed G) (hh : Closed H) (i : I) : degree G i.val = degree H (e i).val := by
  have hd : (degree G i.val : ℝ) = degree H (e i).val := by
    rw [degreeCount G hg,degreeCount H hh, ←e.sum_comp (fun j : I => ((H (e i).val).count j.val : ℝ))]
    exact Finset.sum_congr rfl (fun j _ => by rw [h i j])
  exact_mod_cast hd

private theorem matEntry (G : Graph) (i j : I) : mat G i j =
    (if i=j then (degree G i.val : ℝ) else 0) + ((G i.val).count j.val : ℝ) := by
  by_cases h : i=j <;> simp [mat, Matrix.diagonal, h]

private theorem IsRelabel.entry {G H : Graph} {e : I ≃ I} (h : IsRelabel G H e)
    (hg : Closed G) (hh : Closed H) (i j : I) : mat G i j = mat H (e i) (e j) := by
  simp [matEntry,h.degree_eq hg hh,h i j]

private theorem indexFinite (G : Graph) (hg : Closed G) : index2 G =
    ∑ i : I, ∑ j : I, ((G i.val).count j.val : ℝ) *
      edgeVal Real.sqrt (degree G i.val) (degree G j.val) := by
  unfold index2 orderedWeight
  rw [totalVS]
  apply Finset.sum_congr rfl
  intro i _
  exact (countSum' (G i.val) _ (fun t ht => List.mem_range.mp
    (hg _ (List.mem_range.mpr i.isLt) _ ht))).symm

theorem IsRelabel.index2_eq {G H : Graph} {e : I ≃ I} (h : IsRelabel G H e)
    (hg : Closed G) (hh : Closed H) : index2 G = index2 H := by
  rw [indexFinite G hg,indexFinite H hh,
    ←e.sum_comp (fun i : I => ∑ j : I, ((H i.val).count j.val : ℝ) *
      edgeVal Real.sqrt (degree H i.val) (degree H j.val))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp (fun j : I => ((H (e i).val).count j.val : ℝ) *
    edgeVal Real.sqrt (degree H (e i).val) (degree H j.val))]
  apply Finset.sum_congr rfl
  intro j _
  rw [h i j,h.degree_eq hg hh i,h.degree_eq hg hh j]

private theorem IsRelabel.ev {G H : Graph} {e : I ≃ I} (h : IsRelabel G H e)
    (hg : Closed G) (hh : Closed H) {z : ℝ}
    (hz : Module.End.HasEigenvalue (mat G).toEuclideanLin z) :
    Module.End.HasEigenvalue (mat H).toEuclideanLin z := by
  obtain ⟨v,he,hn⟩ := hz.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at he
  let u : E := toLp 2 (fun j : I => v (e.symm j))
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=u)
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    ext i
    obtain ⟨a,rfl⟩ := e.surjective i
    change (∑ j : I, mat H (e a) j * v (e.symm j)) = z * v (e.symm (e a))
    rw [←e.sum_comp (fun j : I => mat H (e a) j * v (e.symm j))]
    simp only [e.symm_apply_apply,←h.entry hg hh]
    exact congrArg (fun w : E => w a) he
  · intro hu
    apply hn
    ext i
    simpa [u] using congrArg (fun w : E => w (e i)) hu

theorem IsRelabel.ratio_eq {G H : Graph} {e : I ≃ I} (h : IsRelabel G H e)
    (hg : Closed G) (hh : Closed H) (sg : Sym G) (sh : Sym H) : ratio G = ratio H := by
  have g := top_isGreatest G sg
  have b := top_isGreatest H sh
  have top : topQ G = topQ H :=
    le_antisymm (b.2 (h.ev hg hh g.1)) (g.2 (h.rev.ev hh hg b.1))
  rw [ratio,ratio,top,h.index2_eq hg hh]

/- No representative-specific, experimentally chosen vertex labels occur
on the compared graph. Closure and symmetry are just its finite
undirected-graph type conditions. -/
set_option maxHeartbeats 0 in
theorem strict49_relabel {G : Graph} (k : Fin 47) (e : I ≃ I)
    (h : IsRelabel (spider (k.val+2)) G e) (hg : Closed G) (sg : Sym G) :
    ratio G < 1009/10000 ∧ 1009/10000 < ratio T := by
  have V : ∀ r : Fin 47, vs.all (fun i => (spider (r.val+2) i).all (fun j => decide (j<49))) = true := by
    decide +kernel
  have hc : Closed (spider (k.val+2)) := by
    intro i hi j hj
    exact List.mem_range.mpr (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (V k) i hi) j hj))
  have hs : Sym (spider (k.val+2)) := by
    intro i j
    rw [h i j,h j i,sg (e i) (e j)]
  rw [←h.ratio_eq hc hg hs sg]
  exact strict49 k
#print axioms IsRelabel.ratio_eq
#print axioms strict49_relabel
end
end WJ
