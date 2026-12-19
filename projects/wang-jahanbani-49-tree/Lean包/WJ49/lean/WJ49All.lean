import WJ49Native
import WJ49ArmsComplete
namespace WJ
noncomputable section

/-- This is a description by the actual common center and actual arms,
not a requirement that the competitor be isomorphic to a certified representative.
Two arms account for the path case of the original formula. -/
def NativeBalancedOrPath (G : SimpleGraph I) : Prop := BalancedArms49 (nativeLists G)

theorem paper49 :
    nativeWitness.IsTree ∧
    1009/10000 < nativeRatio nativeWitness ∧
    ∀ G : SimpleGraph I, NativeBalancedOrPath G → nativeRatio G < 1009/10000 := by
  refine ⟨nativeWitness_isTree, ?_, ?_⟩
  · rw [native_ratio_witness]; exact (strict49 0).2
  intro G hG
  obtain ⟨k,f,inj,surj,adj⟩ := balancedArms_complete hG
  let e : I ≃ I := Equiv.ofBijective f ⟨fun {i j} => inj i j,surj⟩
  let t : Fin 48 := ⟨k.val,by omega⟩
  have fe : family t = spider (k.val+2) := by
    simp [family,t,show k.val≠47 by omega]
  have nd (i : I) : ((spider (k.val+2)) i.val).Nodup := by
    rw [←fe]; exact (simple49 t i).1
  have rel : IsRelabel (spider (k.val+2)) (nativeLists G) e :=
    IsRelabel.of_adj e nd (nativeLists_nodup _) adj
  exact (strict49_relabel k e rel (nativeLists_closed _) (nativeLists_sym _)).1

theorem witnessBeatsEveryCandidate (G : SimpleGraph I) (b : NativeBalancedOrPath G) :
    nativeRatio G < nativeRatio nativeWitness :=
  lt_trans (paper49.2.2 G b) paper49.2.1

#print axioms paper49
#print axioms witnessBeatsEveryCandidate
end
end WJ
