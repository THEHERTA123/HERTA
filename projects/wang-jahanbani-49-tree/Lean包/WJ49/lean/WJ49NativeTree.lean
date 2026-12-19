import WJ49Structure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
namespace WJ

def nativeWitness : SimpleGraph I where
  Adj := Adj49 T
  symm := ⟨fun i j hij => (tree49.2.1 i j).mp hij⟩
  loopless := ⟨fun i => (tree49.1 i).2⟩

instance : DecidableRel nativeWitness.Adj := fun i j =>
  inferInstanceAs (Decidable (j.val ∈ T i.val))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem nativeSum : ∑ i : I, nativeWitness.degree i = 96 := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

theorem nativeWitness_isTree : nativeWitness.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · apply (nativeWitness.connected_iff_exists_forall_reachable).mpr
    exact ⟨0, fun i => (nativeWitness.reachable_iff_reflTransGen 0 i).mpr (tree49.2.2.1 i)⟩
  · have h := nativeWitness.sum_degrees_eq_twice_card_edges
    rw [nativeSum] at h
    rw [Nat.card_eq_fintype_card, ← nativeWitness.edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
#print axioms nativeWitness_isTree
end WJ
