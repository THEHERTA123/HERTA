import Arm0
import Arm1
import Arm2
import Arm3
import Arm4
import Arm5
import Arm6
import Arm7
import Arm8
import Arm9
import Arm10
import Arm11
import Arm12
import Arm13
import Arm14
import Arm15
import Arm16
import Arm17
import Arm18
import Arm19
import Arm20
import Arm21
import Arm22
import Arm23
import Arm24
import Arm25
import Arm26
import Arm27
import Arm28
import Arm29
import Arm30
import Arm31
import Arm32
import Arm33
import Arm34
import Arm35
import Arm36
import Arm37
import Arm38
import Arm39
import Arm40
import Arm41
import Arm42
import Arm43
import Arm44
import Arm45
import Arm46
namespace WJ
theorem goodStd : ∀ k : Fin 47, goodK k := Fin.cases good0 (Fin.cases good1 (Fin.cases good2 (Fin.cases good3 (Fin.cases good4 (Fin.cases good5 (Fin.cases good6 (Fin.cases good7 (Fin.cases good8 (Fin.cases good9 (Fin.cases good10 (Fin.cases good11 (Fin.cases good12 (Fin.cases good13 (Fin.cases good14 (Fin.cases good15 (Fin.cases good16 (Fin.cases good17 (Fin.cases good18 (Fin.cases good19 (Fin.cases good20 (Fin.cases good21 (Fin.cases good22 (Fin.cases good23 (Fin.cases good24 (Fin.cases good25 (Fin.cases good26 (Fin.cases good27 (Fin.cases good28 (Fin.cases good29 (Fin.cases good30 (Fin.cases good31 (Fin.cases good32 (Fin.cases good33 (Fin.cases good34 (Fin.cases good35 (Fin.cases good36 (Fin.cases good37 (Fin.cases good38 (Fin.cases good39 (Fin.cases good40 (Fin.cases good41 (Fin.cases good42 (Fin.cases good43 (Fin.cases good44 (Fin.cases good45 (Fin.cases good46 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))
end WJ

namespace WJ
theorem ArmPresentation.total {G len code} (a : ArmPresentation G len code) : len.sum=48 := by
  have h := a.cover.length_eq
  simp only [List.length_map,List.length_finRange,vertices,List.length_cons,slotsLength] at h
  omega
private theorem countPos (ls : List Nat) (h : ∀ n ∈ ls, 0<n) : ls.length ≤ ls.sum := by
  induction ls with
  | nil => decide
  | cons x xs ih =>
    have := h x (by simp)
    have := ih (fun n hn => h n (by simp [hn]))
    simp only [List.length_cons,List.sum_cons]; omega
private theorem ArmPresentation.actual {G len code} (a : ArmPresentation G len code) (i : J49) :
    code i ∈ vertices len := a.cover.mem_iff.mp (List.mem_map.mpr ⟨i,by simp,rfl⟩)
private theorem ArmPresentation.hasSlot {G len code} (a : ArmPresentation G len code) {u}
    (hu : u ∈ vertices len) : ∃ i,code i=u := by
  obtain ⟨i,hi,e⟩ := List.mem_map.mp (a.cover.mem_iff.mpr hu)
  exact ⟨i,e⟩
private theorem undoSlot {f g : Nat → Nat} (inv : ∀ x, g (f x)=x) (v : ArmSlot) :
  renSlot g (renSlot f v)=v := by
  rcases v with _|⟨i,j⟩ <;> simp [renSlot,inv]
-- No list ordering, no canonical arm lengths, and no fixed labelling are imposed.
def BalancedArms49 (G : Graph) : Prop := ∃ len code, 2≤List.length len ∧
  (∀ n ∈ len,0<n) ∧ closeLengths len ∧ ArmPresentation G len code
theorem balancedArms_complete {G : Graph} (b : BalancedArms49 G) :
    ∃ (k : Fin 47) (f : J49 → J49),
      (∀ i j,f i=f j → i=j) ∧ (∀ j,∃ i,f i=j) ∧
      ∀ i j : J49, (j.val ∈ spider (k.val+2) i.val ↔ (f j).val ∈ G (f i).val) := by
  obtain ⟨len,code,lo,pos,bal,B⟩ := b
  have tot := B.total
  have le := countPos len pos
  let k : Fin 47 := ⟨len.length-2,by omega⟩
  have ks : k.val+2=len.length := by dsimp [k]; omega
  let a := naturalLen (k.val+2)
  let c := naturalCode (k.val+2)
  obtain ⟨L,S,flat,cover,inj,edges⟩ := goodStd k
  have A : ArmPresentation (spider (k.val+2)) a c := ⟨cover,inj,edges⟩
  obtain ⟨p⟩ := armPairOfPerm (balancedLengths_perm a len flat bal (L.trans ks) (S.trans tot.symm))
  have E (i : J49) := B.hasSlot ((renSlots p (c i)).mpr (A.actual i))
  let f (i : J49) := Classical.choose (E i)
  have F (i : J49) : code (f i)=renSlot p.f (c i) := Classical.choose_spec (E i)
  let p' : ArmPair len a := ⟨p.g,p.f,p.fg,p.gf,fun i => by simpa [p.fg] using (p.widths (p.g i)).symm⟩
  refine ⟨k,f,?_,?_,?_⟩
  · intro i j hij
    apply A.one
    have eq := congrArg code hij
    rw [F,F] at eq
    simpa only [undoSlot p.gf] using congrArg (renSlot p.g) eq
  · intro j
    have hj : renSlot p.g (code j) ∈ vertices a := (renSlots p' (code j)).mpr (B.actual j)
    obtain ⟨i,eq⟩ := A.hasSlot hj
    exact ⟨i,B.one _ _ (by rw [F,eq,undoSlot p.fg])⟩
  · intro i j
    rw [A.edges,B.edges,F,F,renLinked]
#print axioms balancedArms_complete
end WJ
