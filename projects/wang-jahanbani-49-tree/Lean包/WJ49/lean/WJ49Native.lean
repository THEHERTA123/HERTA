import WJ49NativeTree
import WJ49Relabel

namespace WJ
noncomputable section
open Classical

/-- Ordered list of the actual neighbors of each vertex in the given
Mathlib graph. On the 49 labels this is computed from G.Adj alone. -/
noncomputable def nativeLists (G : SimpleGraph I) : Graph := fun n =>
  if h : n < 49 then ((List.finRange 49).filter fun j : I =>
    decide (G.Adj ⟨n,h⟩ j)).map Fin.val else []

theorem nativeLists_adj (G : SimpleGraph I) (i j : I) :
    Adj49 (nativeLists G) i j ↔ G.Adj i j := by
  simp [Adj49,nativeLists,i.isLt,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨a,ha,he⟩; exact (Fin.ext he : a=j) ▸ ha
  · intro h; exact ⟨j,h,rfl⟩

theorem nativeLists_nodup (G : SimpleGraph I) (i : I) :
    ((nativeLists G) i.val).Nodup := by
  simp only [nativeLists,i.isLt,dite_eq_left]
  apply List.Nodup.map Fin.val_injective
  exact (List.nodup_finRange 49).filter _

theorem nativeLists_closed (G : SimpleGraph I) : Closed (nativeLists G) := by
  intro i hi j hj
  have lt : i<49 := List.mem_range.mp hi
  simp only [nativeLists,lt,dite_eq_left,List.mem_map] at hj
  obtain ⟨x,_,rfl⟩ := hj
  exact List.mem_range.mpr x.isLt

private theorem simpleSym {G : Graph} (nd : ∀ i : I, (G i.val).Nodup)
    (h : ∀ i j : I, Adj49 G i j ↔ Adj49 G j i) : Sym G := by
  intro i j
  rw [List.nodup_iff_count_eq_ite.mp (nd i) _,List.nodup_iff_count_eq_ite.mp (nd j) _]
  by_cases a : Adj49 G i j <;> simp_all [Adj49]

theorem nativeLists_sym (G : SimpleGraph I) : Sym (nativeLists G) := by
  apply simpleSym (nativeLists_nodup G)
  intro i j
  rw [nativeLists_adj,nativeLists_adj]
  exact G.adj_comm _ _

def nativeRatio (G : SimpleGraph I) : ℝ := ratio (nativeLists G)

private theorem witness_closed : Closed T := by
  have h : vs.all (fun i => (T i).all (fun j => decide (j < 49))) = true := by decide +kernel
  intro i hi j hj
  exact List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj))

theorem native_ratio_witness : nativeRatio nativeWitness = ratio T := by
  have iden : IsRelabel T (nativeLists nativeWitness) (Equiv.refl I) :=
    IsRelabel.of_adj _ (fun i => (tree49.1 i).1) (nativeLists_nodup _) (fun i j => (nativeLists_adj nativeWitness i j).symm)
  exact (iden.ratio_eq witness_closed (nativeLists_closed _) (simpleSym (fun i => (tree49.1 i).1) tree49.2.1)
    (nativeLists_sym _)).symm
#print axioms native_ratio_witness
end
end WJ
