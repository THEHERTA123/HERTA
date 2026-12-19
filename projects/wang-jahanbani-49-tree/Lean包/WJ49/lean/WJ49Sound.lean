import Lean
import Std
namespace WJ
abbrev Graph := Nat → List Nat
def vs := List.range 49
def spider (k : Nat) : Graph := fun i =>
  if i=0 then (List.range k).map (· + 1)
  else [i-k] ++ (if i+k<49 then [i+k] else [])
def T : Graph := fun i =>
  match i with
  | 1 => [0,12,45]
  | 34 => [23]
  | 45 => [1]
  | _ => spider 11 i
abbrev Vec := Array Nat
def get (x : Vec) (i : Nat) := x[i]?.getD 0
def qx (G : Graph) (x : Vec) (i : Nat) :=
  (G i).length*get x i + ((G i).map (get x)).sum
def powQ (G : Graph) : Nat → Vec
  | 0 => Array.replicate 49 1
  | n+1 => (vs.map (qx G (powQ G n))).toArray
def degree (G : Graph) (i : Nat) := (G i).length
def wtest (s t d e : Nat) (lo : Bool) : Bool :=
  let l := (t*d*e)^2
  let r := s^2*(d^4+e^4)
  if lo then decide (l ≤ r) else decide (r ≤ l)
def checkW (G : Graph) (s : Nat) (w : Nat → Nat → Nat) (lo : Bool) :=
  vs.all fun i => (G i).all fun j =>
    let d := degree G i
    let e := degree G j
    wtest s (w d e) d e lo
def dw (G : Graph) (w : Nat → Nat → Nat) :=
  (vs.map fun i => ((G i).map fun j => w (degree G i) (degree G j)).sum).sum
def upTest (G : Graph) (a b s : Nat) (w : Nat → Nat → Nat) (x : Vec) : Bool :=
  let h := a * dw G w
  checkW G s w true && vs.all (fun i =>
    decide (0 < get x i ∧ 2*b*s*qx G x i < h*get x i))
def downTest (G : Graph) (a b s : Nat) (w : Nat → Nat → Nat) (x : Vec) : Bool :=
  let h := a * dw G w
  checkW G s w false && decide (h*(vs.map fun i => (get x i)^2).sum <
    2*b*s*(vs.map fun i => get x i*qx G x i).sum)
def Below (G : Graph) (a b : Nat) : Prop :=
  0 < b ∧ ∃ (s : Nat) (w : Nat → Nat → Nat) (x : Vec), 0 < s ∧
    x.size = 49 ∧ upTest G a b s w x = true
def Above (G : Graph) (a b : Nat) : Prop :=
  0 < b ∧ ∃ (s : Nat) (w : Nat → Nat → Nat) (x : Vec), 0 < s ∧
    x.size = 49 ∧ downTest G a b s w x = true
end WJ
namespace WJ
def scale := 100000
open Lean Elab Command
run_cmd
  let vs' := ((List.range 47).map fun i => powQ (spider (i+2)) 7) ++ [powQ T 7]
  let wt := (List.range 49).map fun d => ((List.range 49).map fun e =>
    Nat.sqrt (scale^2*(d^4+e^4)) / (d*e)).toArray
  for (id, data) in [(`vtab, vs'.toArray), (`wtab, wt.toArray)] do
    let t ← ofExcept (Parser.runParserCategory (← getEnv) `term (reprStr data))
    elabCommand (← `(def $(mkIdent id) : Array Vec := $(⟨t⟩):term))
def xval (k : Nat) := vtab[k]?.getD #[]
def wt (d e : Nat) := get (wtab[d]?.getD #[]) e
def wt1 (d e : Nat) := wt d e + 1
def cert (k : Fin 47) : Prop :=
  let G := spider (k.val+2)
  (xval k.val).size = 49 ∧ upTest G 1009 10000 scale wt (xval k.val) = true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
run_cmd
  let mut rhs := "(fun i => Fin.elim0 i)"
  for j in (List.range 47).reverse do
    let name := "case" ++ toString j
    let cmd := "theorem " ++ name ++ " : cert " ++ toString j ++
      " := by unfold cert; decide +kernel"
    elabCommand (← ofExcept (Parser.runParserCategory (← getEnv) `command cmd))
    rhs := "(Fin.cases " ++ name ++ " " ++ rhs ++ ")"
  let cmd := "theorem computed : ∀ k : Fin 47, cert k := " ++ rhs
  elabCommand (← ofExcept (Parser.runParserCategory (← getEnv) `command cmd))
theorem refutation :
    Above T 1009 10000 ∧ ∀ k : Fin 47, Below (spider (k.val+2)) 1009 10000 := by
  constructor
  · exact ⟨by decide, scale, wt1, xval 47, by decide, by decide +kernel⟩
  · intro k
    exact ⟨by decide, scale, wt, xval k.val, by decide, computed k⟩
#print axioms refutation
end WJ
set_option linter.unusedSectionVars false
namespace WJ
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def total {A : Type} (l : List A) (f : A → K) : K :=
  match l with | [] => 0 | a::t => f a + total t f
def Q (G : Graph) (y : Nat → K) (i : Nat) : K :=
  (degree G i : K)*y i + total (G i) y
def Eigen (G : Graph) (z : K) : Prop :=
  ∃ y : Nat → K, (∃ i ∈ vs, y i ≠ 0) ∧ ∀ i ∈ vs, Q G y i = z*y i
private theorem maxOn {A : Type} (f : A → K) (a : A) (t : List A) :
    ∃ i ∈ a::t, ∀ j ∈ a::t, f j ≤ f i := by
  induction t generalizing a with
  | nil => exact ⟨a, by simp, by simp [Std.le_refl]⟩
  | cons b t ih =>
    obtain ⟨i,hi,H⟩ := ih b
    by_cases ha : f a ≤ f i
    · exact ⟨i,List.mem_cons_of_mem _ hi,by grind⟩
    · refine ⟨a,by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with e|h
      · subst j; exact Std.le_refl _
      · have := H j h; grind
private theorem sumScale (l : List Nat) (x y : Nat → K) (M : K)
    (h : ∀ j ∈ l, y j ≤ M*x j) : total l y ≤ M*total l x := by
  induction l with
  | nil => simp [total,Semiring.mul_zero,Std.le_refl]
  | cons j t ih =>
    have := OrderedAdd.add_le_add (h j (by simp)) (ih (fun j h' => h j (by simp [h'])))
    simpa [total,Semiring.left_distrib] using this
private theorem negSum (l : List Nat) (y : Nat → K) :
    total l (fun j => -y j) = -total l y := by
  induction l with | nil => simp [total, AddCommGroup.neg_zero]
                   | cons j t ih => simp only [total, ih]; grind
private theorem upperPos (G : Graph) (x y : Nat → K) (z A B : K)
    (dom : ∀ i ∈ vs, ∀ j ∈ G i, j ∈ vs)
    (hp : ∀ i ∈ vs, 0 < x i) (Bpos : 0 < B)
    (upper : ∀ i ∈ vs, B*Q G x i < A*x i)
    (ey : ∀ i ∈ vs, Q G y i = z*y i)
    (nz : ∃ i ∈ vs, 0 < y i) : B*z < A := by
  let f := fun i => y i * (x i)⁻¹
  obtain ⟨i,hi,H⟩ : ∃ i ∈ vs, ∀ j ∈ vs, f j ≤ f i := by
    change ∃ i ∈ 0::_, ∀ j ∈ 0::_, f j ≤ f i
    exact maxOn f 0 _
  let M := f i
  have mb (j : Nat) (hj : j ∈ vs) : y j ≤ M*x j := by
    have h := OrderedRing.mul_le_mul_of_nonneg_right (H j hj) (Std.le_of_lt (hp j hj))
    simpa [M,f,Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt (hp j hj)),Semiring.mul_one] using h
  have eq : M*x i = y i := by
    simp [M,f,Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt (hp i hi)),Semiring.mul_one]
  obtain ⟨j,hj,yj⟩ := nz
  have mpos : 0 < M := by
    have h := H j hj
    exact Std.lt_of_lt_of_le (OrderedRing.mul_pos yj (Field.IsOrdered.inv_pos_iff.mpr (hp j hj))) h
  have ub := upper i hi
  have u1 := OrderedRing.mul_lt_mul_of_pos_left ub mpos
  have v1 := sumScale (G i) x y M (fun j hj => mb j (dom i hi j hj))
  have v2 := OrderedRing.mul_le_mul_of_nonneg_left (mb i hi) (OrderedRing.natCast_nonneg (R:=K) (a:=degree G i))
  have v3 : Q G y i ≤ M*Q G x i := by unfold Q; grind
  have v4 := OrderedRing.mul_le_mul_of_nonneg_left v3 (Std.le_of_lt Bpos)
  have e := ey i hi
  have mid : B*(M*Q G x i) = M*(B*Q G x i) := by
    rw [← Semiring.mul_assoc,CommSemiring.mul_comm B M,Semiring.mul_assoc]
  rw [mid] at v4
  have h := Std.lt_of_le_of_lt v4 u1
  rw [e,← eq,← Semiring.mul_assoc,
    ← Semiring.mul_assoc M A,CommSemiring.mul_comm M A,Semiring.mul_assoc A M] at h
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (OrderedRing.mul_pos mpos (hp i hi))).mp h
theorem eigenUpper (G : Graph) (x : Nat → K) (z A B : K)
    (dom : ∀ i ∈ vs, ∀ j ∈ G i, j ∈ vs)
    (hp : ∀ i ∈ vs, 0 < x i) (Bpos : 0 < B)
    (upper : ∀ i ∈ vs, B*Q G x i < A*x i) (hz : Eigen G z) : B*z < A := by
  obtain ⟨y,⟨i,hi,hn⟩,he⟩ := hz
  by_cases p : 0 < y i
  · exact upperPos G x y z A B dom hp Bpos upper he ⟨i,hi,p⟩
  · apply upperPos G x (fun t => -y t) z A B dom hp Bpos upper
    · intro i hi
      have e := he i hi
      unfold Q at e ⊢
      rw [negSum]
      grind
    · exact ⟨i,hi,by grind⟩
end WJ
namespace WJ
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
private theorem castSum {A : Type} (l : List A) (f : A → Nat) :
    (((l.map f).sum : Nat) : K) = total l (fun j => (f j : K)) := by
  induction l with
  | nil => exact Semiring.natCast_zero
  | cons j t ih => simp only [List.map_cons,List.sum_cons,Semiring.natCast_add,total,ih]
private theorem castQ (G : Graph) (x : Vec) (j : Nat) :
    (qx G x j : K) = Q G (fun i => (get x i : K)) j := by
  simp only [qx,Q,degree,Semiring.natCast_add,Semiring.natCast_mul,castSum]
private theorem monoTot {A : Type} (l : List A) (f g : A → K)
    (H : ∀ i ∈ l, f i ≤ g i) : total l f ≤ total l g := by
  induction l with
  | nil => exact Std.le_refl _
  | cons i t ih => exact OrderedAdd.add_le_add (H i (by simp)) (ih (fun j h => H j (by simp [h])))
private theorem smTot {A : Type} (l : List A) (f : A → K) (s : K) :
    total l (fun i => s*f i) = s*total l f := by
  induction l with
  | nil => simp [total,Semiring.mul_zero]
  | cons i t ih => simp only [total,ih,Semiring.left_distrib]
-- The ordered-edge version counts the undirected index twice.
def orderedWeight (G : Graph) (W : Nat → Nat → K) :=
  total vs (fun i => total (G i) (fun j => W (degree G i) (degree G j)))
-- Root-free specification: W(d,e) = sqrt((d/e)^2+(e/d)^2), d,e positive.
def Weights (G : Graph) (W : Nat → Nat → K) : Prop :=
  ∀ i ∈ vs, ∀ j ∈ G i,
    let d := (degree G i : K)
    let e := (degree G j : K)
    0 < d ∧ 0 < e ∧ 0 ≤ W (degree G i) (degree G j) ∧
    (W (degree G i) (degree G j)*d*e)^2 = d^4+e^4
private theorem unsquare {u v : K} (hv : 0 ≤ v) (h : u^2 ≤ v^2) : u ≤ v := by
  apply Classical.byContradiction
  intro hn
  have d : 0 < u-v := by grind
  have p : 0 < u+v := by grind
  have := OrderedRing.mul_pos d p
  grind
private theorem weightCut {s t d e : Nat} {v : K}
    (hp : 0 < (d:K)) (hq : 0 < (e:K)) (hv : 0 ≤ v)
    (he : (v*(d:K)*(e:K))^2 = (d:K)^4+(e:K)^4) (lo : Bool)
    (h : wtest s t d e lo = true) :
    if lo then (t:K) ≤ (s:K)*v else (s:K)*v ≤ (t:K) := by
  have hs := OrderedRing.natCast_nonneg (R:=K) (a:=s)
  have ht := OrderedRing.natCast_nonneg (R:=K) (a:=t)
  have hpq := OrderedRing.mul_pos hp hq
  have hm : ((s:K)*v*((d:K)*(e:K)))^2 = (s:K)^2*((d:K)^4+(e:K)^4) := by
    rw [←he]; grind
  cases lo with
  | true =>
    have hh : (t*d*e)^2 ≤ s^2*(d^4+e^4) := of_decide_eq_true h
    have cc := OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ hh
    simp only [Semiring.natCast_pow, Semiring.natCast_mul, Semiring.natCast_add] at cc
    rw [←hm, Semiring.mul_assoc (t:K)] at cc
    have U := unsquare (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hs hv) (Std.le_of_lt hpq)) cc
    simp only [ite_true]
    exact Classical.byContradiction fun no => by
      have H := OrderedRing.mul_lt_mul_of_pos_right (show (s:K)*v < (t:K) by grind) hpq
      grind
  | false =>
    have hh : s^2*(d^4+e^4) ≤ (t*d*e)^2 := of_decide_eq_true h
    have cc := OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ hh
    simp only [Semiring.natCast_pow, Semiring.natCast_mul, Semiring.natCast_add] at cc
    rw [←hm, Semiring.mul_assoc (t:K)] at cc
    have U := unsquare (OrderedRing.mul_nonneg ht (Std.le_of_lt hpq)) cc
    simp only [Bool.false_eq_true,ite_false]
    exact Classical.byContradiction fun no => by
      have H := OrderedRing.mul_lt_mul_of_pos_right (show (t:K) < (s:K)*v by grind) hpq
      grind

private theorem weightsCut (G : Graph) (s : Nat) (w : Nat → Nat → Nat)
    (W : Nat → Nat → K) (H : Weights G W) (lo : Bool) (ok : checkW G s w lo = true) :
    if lo then (dw G w : K) ≤ (s:K)*orderedWeight G W
          else (s:K)*orderedWeight G W ≤ (dw G w : K) := by
  have hh (i : Nat) (hi : i ∈ vs) (j : Nat) (hj : j ∈ G i) :=
    List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have edge (i : Nat) (hi : i ∈ vs) (j : Nat) (hj : j ∈ G i) :=
    weightCut (H i hi j hj).1 (H i hi j hj).2.1 (H i hi j hj).2.2.1
      (H i hi j hj).2.2.2 lo (hh i hi j hj)
  cases lo <;> simp only [Bool.false_eq_true,ite_false, ite_true] at edge ⊢ <;>
    simp only [dw,castSum,orderedWeight,←smTot] <;>
    exact monoTot _ _ _ (fun i hi => monoTot _ _ _ (fun j hj => edge i hi j hj))
end WJ
namespace WJ
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem belowSound (G : Graph) (a b : Nat) (h : Below G a b)
    (dom : ∀ i ∈ vs, ∀ j ∈ G i, j ∈ vs)
    (W : Nat → Nat → K) (weight : Weights G W) (z : K) (hz : Eigen G z) :
    (2*(b:K))*z < (a:K)*orderedWeight G W := by
  obtain ⟨hb,s,w,x,hs,_,ok⟩ := h
  obtain ⟨hw,hu⟩ := Bool.and_eq_true_iff.mp ok
  have hxx (i : Nat) (hi : i ∈ vs) : 0 < get x i ∧
      2*b*s*qx G x i < a*dw G w*get x i := of_decide_eq_true (List.all_eq_true.mp hu i hi)
  have upper (i : Nat) (hi : i ∈ vs) :=
    OrderedRing.natCast_lt_natCast_of_lt (R:=K) _ _ (hxx i hi).2
  have ctwo : ((2:Nat):K) = 2 := (Semiring.ofNat_eq_natCast (α:=K) 2).symm
  simp only [Semiring.natCast_mul,ctwo,castQ] at upper
  have ev := eigenUpper G (fun i => (get x i : K)) z ((a:K)*(dw G w:K)) (2*(b:K)*(s:K)) dom
    (fun i hi => OrderedRing.pos_natCast_of_pos _ (hxx i hi).1)
    (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (OrderedRing.pos_natCast_of_pos _ hb))
      (OrderedRing.pos_natCast_of_pos _ hs)) upper hz
  have sum := weightsCut G s w W weight true hw
  have le := OrderedRing.mul_le_mul_of_nonneg_left sum (OrderedRing.natCast_nonneg (R:=K) (a:=a))
  have lt := Std.lt_of_lt_of_le ev le
  have c1 : (2*(b:K)*(s:K))*z = (s:K)*((2*(b:K))*z) := by grind only
  have c2 : (a:K)*((s:K)*orderedWeight G W) = (s:K)*((a:K)*orderedWeight G W) := by grind only
  rw [c1,c2] at lt
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (OrderedRing.pos_natCast_of_pos (R:=K) _ hs)).mp lt
def mass (y : Nat → K) := total vs (fun i => y i ^ 2)
def energy (G : Graph) (y : Nat → K) := total vs (fun i => y i * Q G y i)
theorem aboveSound (G : Graph) (a b : Nat) (h : Above G a b)
    (W : Nat → Nat → K) (weight : Weights G W) :
    ∃ y : Nat → K, 0 < mass y ∧
      (a:K)*orderedWeight G W*mass y < (2*(b:K))*energy G y := by
  obtain ⟨hb,s,w,x,hs,_,ok⟩ := h
  obtain ⟨hw,hc⟩ := Bool.and_eq_true_iff.mp ok
  let y := fun i => (get x i : K)
  let m := (vs.map fun i => (get x i)^2).sum
  let v := (vs.map fun i => get x i*qx G x i).sum
  have nums : a*dw G w*m < 2*b*s*v := of_decide_eq_true hc
  have mpos : 0 < m := by
    apply Classical.byContradiction
    intro h0
    have hm : m = 0 := by omega
    have zerom (l : List Nat) (H : (l.map (fun i => (get x i)^2)).sum = 0) :
        (l.map (fun i => get x i * qx G x i)).sum = 0 := by
      induction l with
      | nil => rfl
      | cons i t ih =>
        simp only [List.map_cons,List.sum_cons] at H ⊢
        have hzero : get x i ^ 2 = 0 := by omega
        have hx : get x i = 0 := by
          by_cases p : 0 < get x i
          · have := Nat.pow_pos (n:=2) p; omega
          · omega
        rw [hx, Nat.zero_mul, Nat.zero_add]; apply ih; omega
    have hv : v = 0 := zerom vs hm
    rw [hv,Nat.mul_zero] at nums
    omega
  have em : (m:K) = mass y := by
    simp only [m,mass,y,castSum,Semiring.natCast_pow]
  have ev : (v:K) = energy G y := by
    simp only [v,energy,y,castSum,Semiring.natCast_mul,castQ]
  have sq := weightsCut G s w W weight false hw
  have cc := OrderedRing.natCast_lt_natCast_of_lt (R:=K) _ _ nums
  have ctwo : ((2:Nat):K) = 2 := (Semiring.ofNat_eq_natCast (α:=K) 2).symm
  simp only [Semiring.natCast_mul,em,ev,ctwo] at cc
  have mposK : 0 < mass y := em ▸ OrderedRing.pos_natCast_of_pos (R:=K) _ mpos
  have le := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.mul_le_mul_of_nonneg_left sq (OrderedRing.natCast_nonneg (R:=K) (a:=a)))
    (Std.le_of_lt mposK)
  have H := Std.lt_of_le_of_lt le cc
  have c1 : (a:K)*((s:K)*orderedWeight G W)*mass y = (s:K)*((a:K)*orderedWeight G W*mass y) := by grind only
  have c2 : 2*(b:K)*(s:K)*energy G y = (s:K)*(2*(b:K)*energy G y) := by
    grind only
  rw [c1,c2] at H
  exact ⟨y,mposK,(Field.IsOrdered.mul_lt_mul_iff_of_pos_left (OrderedRing.pos_natCast_of_pos (R:=K) _ hs)).mp H⟩
#print axioms eigenUpper
#print axioms belowSound
#print axioms aboveSound
end WJ
namespace WJ
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
private theorem spiderDom (k : Fin 47) : ∀ i ∈ vs, ∀ j ∈ spider (k.val+2) i, j ∈ vs := by
  have h : ∀ k : Fin 47, vs.all (fun i => (spider (k.val+2) i).all (fun j => decide (j < 49))) = true := by
    decide +kernel
  intro i hi j hj
  exact List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (h k) i hi) j hj))
theorem sound49 (W : Nat → Nat → K) :
    (Weights T W → ∃ y : Nat → K, 0 < mass y ∧
      ((1009:Nat):K)*orderedWeight T W*mass y < (2*((10000:Nat):K))*energy T y) ∧
    ∀ k : Fin 47, let G := spider (k.val+2)
      Weights G W → ∀ z : K, Eigen G z → (2*((10000:Nat):K))*z < ((1009:Nat):K)*orderedWeight G W := by
  exact ⟨aboveSound T _ _ refutation.1 W,
    fun k hw z hz => belowSound _ _ _ (refutation.2 k) (spiderDom k) W hw z hz⟩
#print axioms sound49
end WJ
namespace WJ
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def edgeVal (root : K → K) (d e : Nat) : K :=
  root ((d:K)^4+(e:K)^4) * (((d:K)*(e:K))⁻¹)
private theorem mkWeights (root : K → K) (rootSpec : ∀ t : K, 0 ≤ t → 0 ≤ root t ∧ (root t)^2 = t)
    (G : Graph) (ok : ∀ i ∈ vs, ∀ j ∈ G i, 0 < degree G i ∧ 0 < degree G j) :
    Weights G (edgeVal root) := by
  intro i hi j hj
  let d := (degree G i : K)
  let e := (degree G j : K)
  obtain ⟨dp,ep⟩ := ok i hi j hj
  have hd : 0 < d := OrderedRing.pos_natCast_of_pos _ dp
  have he : 0 < e := OrderedRing.pos_natCast_of_pos _ ep
  have hde := OrderedRing.mul_pos hd he
  have hd4 : 0 ≤ d^4 := by have h := OrderedRing.sq_nonneg (a := d^2); grind
  have he4 : 0 ≤ e^4 := by have h := OrderedRing.sq_nonneg (a := e^2); grind
  have h := rootSpec (d^4+e^4) (by grind)
  refine ⟨hd,he,OrderedRing.mul_nonneg h.1 (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hde)),?_⟩
  change ((root (d^4+e^4)*(d*e)⁻¹)*d*e)^2 = _
  rw [Semiring.mul_assoc _ d e,Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt hde),Semiring.mul_one]
  exact h.2
private theorem pos49 : ∀ k : Fin 48, let G := if k.val = 47 then T else spider (k.val+2)
    vs.all (fun i => (G i).all (fun j => decide (0 < degree G i ∧ 0 < degree G j))) = true := by
  decide +kernel
private theorem unpackPos {G : Graph}
    (h : vs.all (fun i => (G i).all (fun j => decide (0 < degree G i ∧ 0 < degree G j))) = true) :
    ∀ i ∈ vs, ∀ j ∈ G i, 0 < degree G i ∧ 0 < degree G j :=
  fun i hi j hj => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj)

theorem root49 (root : K → K) (hsq : ∀ t : K, 0 ≤ t → 0 ≤ root t ∧ (root t)^2 = t) :
    (∃ y : Nat → K, 0 < mass y ∧
      ((1009:Nat):K)*orderedWeight T (edgeVal root)*mass y < (2*((10000:Nat):K))*energy T y) ∧
    ∀ k : Fin 47, let G := spider (k.val+2)
      ∀ z : K, Eigen G z → (2*((10000:Nat):K))*z < ((1009:Nat):K)*orderedWeight G (edgeVal root) := by
  constructor
  · apply (sound49 (edgeVal root)).1
    exact mkWeights root hsq T (unpackPos (pos49 47))
  · intro k
    apply (sound49 (edgeVal root)).2 k
    have H := pos49 ⟨k.val,by omega⟩
    simp only [show k.val ≠ 47 by omega, ite_false] at H
    exact mkWeights root hsq _ (unpackPos H)
#print axioms root49
end WJ
