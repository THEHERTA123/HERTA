import WJ49All
import Mathlib.Combinatorics.SimpleGraph.Hasse
namespace WJ
noncomputable section
private def pathCode49 (i : I) : ArmSlot :=
  if i.val=24 then none else if i.val<24 then some (0,23-i.val) else some (1,i.val-25)

set_option maxHeartbeats 0 in
theorem path49_includes : NativeBalancedOrPath (SimpleGraph.pathGraph 49) := by
  refine ⟨[24,24],pathCode49,by decide,by decide,by simp [closeLengths],?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i j
    change Adj49 (nativeLists (SimpleGraph.pathGraph 49)) i j ↔ linked (pathCode49 i) (pathCode49 j) = true
    rw [nativeLists_adj, SimpleGraph.pathGraph_adj]
    have C : ∀ a b : I, (a.val+1=b.val ∨ b.val+1=a.val) ↔
        linked (pathCode49 a) (pathCode49 b)=true := by decide +kernel
    exact C i j

theorem nativeRatio_congr {G H : SimpleGraph I} (e : G ≃g H) :
    nativeRatio G = nativeRatio H := by
  apply IsRelabel.ratio_eq (e:=e.toEquiv) _ (nativeLists_closed _) (nativeLists_closed _)
    (nativeLists_sym _) (nativeLists_sym _)
  apply IsRelabel.of_adj e.toEquiv (nativeLists_nodup _) (nativeLists_nodup _)
  intro i j
  rw [nativeLists_adj,nativeLists_adj]
  exact e.map_rel_iff.symm

theorem path49_anyLabelling {G : SimpleGraph I} (e : G ≃g SimpleGraph.pathGraph 49) :
    nativeRatio G < nativeRatio nativeWitness := by
  rw [nativeRatio_congr e]
  exact witnessBeatsEveryCandidate _ path49_includes
#print axioms path49_anyLabelling
end
end WJ
