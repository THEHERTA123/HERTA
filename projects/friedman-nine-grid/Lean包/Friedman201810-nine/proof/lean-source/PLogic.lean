import PScan
namespace Fmin
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
theorem param2 {f g h i : Nat} (hf : 0 < f) (hg : 0 < g) (eq : f*h = g*i) :
    ∃ t u v w : Nat, 0<t ∧ 0<u ∧ 0<v ∧ Nat.Coprime u v ∧ f=t*u ∧ g=t*v ∧ h=w*v ∧ i=w*u := by
  let t := f.gcd g
  let u := f/t
  let v := g/t
  have ht : 0<t := Nat.gcd_pos_of_pos_left g hf
  have ef : t*u = f := by
    dsimp [t,u]; rw [Nat.mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have eg : t*v = g := by
    dsimp [t,v]; rw [Nat.mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hu : 0<u := Nat.pos_of_ne_zero (fun z => (Nat.ne_of_gt hf) (by rw [← ef,z,Nat.mul_zero]))
  have hv : 0<v := Nat.pos_of_ne_zero (fun z => (Nat.ne_of_gt hg) (by rw [← eg,z,Nat.mul_zero]))
  have co : Nat.Coprime u v := Nat.gcd_div_gcd_div_gcd_of_pos_left hf
  have m : u*h = v*i := Nat.eq_of_mul_eq_mul_left ht (by grind)
  have dv : v ∣ h := co.symm.dvd_of_dvd_mul_left ⟨i,m⟩
  obtain ⟨w,hw⟩ := dv
  have ii : i = w*u := Nat.eq_of_mul_eq_mul_left hv (by grind)
  exact ⟨t,u,v,w,ht,hu,hv,co,ef.symm,eg.symm,by grind,ii⟩
def GoodParam (S P : Nat) : Prop := ∃ t u v w : Nat,
  0<t ∧ 0<u ∧ u<v ∧ t<w ∧ Nat.Coprime u v ∧
  S=(u+v)*w ∧ P=t*u*v*w ∧ bad S (u+v) u t = true
theorem toParam {S P a b c d e f g h i : Nat}
    (ha : 0<a) (hb : 0<b) (he : 0<e) (hf : 0<f) (fg : f<g)
    (s1 : a+b=S) (s2 : c+d=S) (s3 : e+f+g=S) (s4 : h+i=S)
    (c1 : a*c=P) (c2 : b*d*e=P) (c3 : f*h=P) (c4 : g*i=P) : GoodParam S P := by
  obtain ⟨t,u,v,w,ht,hu,hv,co,F,G,H,I⟩ := param2 hf (by omega) (c3.trans c4.symm)
  let z := u+v
  have hz : 0<z := by dsimp [z]; omega
  have UV : u<v := Nat.lt_of_mul_lt_mul_left (F ▸ G ▸ fg)
  have E : e+z*t = S := by dsimp [z]; grind
  have W : z*w = S := by dsimp [z]; grind
  have tw : t < w := Nat.lt_of_mul_lt_mul_left (show z*t < z*w by omega)
  have zS : z ≤ S := by rw [← W]; exact Nat.le_mul_of_pos_right _ (by omega)
  have EQ : S/z = w := by rw [← W]; exact Nat.mul_div_cancel_left w hz
  have EM : S%z = 0 := by rw [← W, Nat.mul_mod_right]
  have ze : S-z*t = e := by omega
  have zu : z-u=v := by dsimp [z]; omega
  have PP : t*u*v*w=P := by grind
  have d1 : P/e = b*d := by rw [← c2]; exact Nat.mul_div_cancel _ he
  have d2 : P/a = c := by rw [← c1]; exact Nat.mul_div_cancel_left c ha
  have me : P%e=0 := by rw [← c2,Nat.mul_mod_left]
  have ma : P%a=0 := by rw [← c1,Nat.mul_mod_right]
  have rel : a*c+S*d = b*d+S*a := by grind
  have md : (P-P/e)%S = 0 := by
    rw [d1,← c1]
    by_cases ad : a ≤ d
    · have := Nat.mul_le_mul_left S ad
      rw [show a*c-b*d=0 by omega]; simp
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show d≤a by omega)
      have hh : S*a = S*d+S*k := by rw [hk, Nat.mul_add]
      have rr : a*c = b*d+S*k := by rw [hh] at rel; omega
      rw [rr,show b*d+S*k-b*d=S*k by omega, Nat.mul_mod_right]
  refine ⟨t,u,v,w,ht,hu,UV,tw,co,W.symm,PP.symm,?_⟩
  change bad S z u t = true
  simp only [bad, zu, ze, EQ, PP, me, md, he, ht, decide_true, Bool.true_and, beq_self_eq_true]
  apply List.any_eq_true.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  simp [Nat.ne_of_gt ha,ma,d2,show S-a=b by omega,show S-c=d by omega,c2]
open Friedman201810
private theorem bNZ (n : Nat) : (n != 0) = decide (n≠0) := by cases n <;> rfl
private theorem d0 (M : Board) (eq : support M = shape) : 0<M 0 0 ∧ 0<M 0 1 ∧ M 0 2=0 ∧ M 0 3=0 := by
  have e := congrArg (fun ls : List (List Nat) => ls.getD 0 []) eq
  change ((([0,1,2,3] : List (Fin 4)).filter (fun j => M 0 j != 0)).map Fin.val) = [0,1] at e
  by_cases h0 : M 0 0=0 <;> by_cases h1 : M 0 1=0 <;> by_cases h2 : M 0 2=0 <;> by_cases h3 : M 0 3=0 <;> simp [List.filter,bNZ,h0,h1,h2,h3] at e ⊢ <;> omega
private theorem d1 (M : Board) (eq : support M = shape) : 0<M 1 0 ∧ 0<M 1 1 ∧ M 1 2=0 ∧ M 1 3=0 := by
  have e := congrArg (fun ls : List (List Nat) => ls.getD 1 []) eq
  change ((([0,1,2,3] : List (Fin 4)).filter (fun j => M 1 j != 0)).map Fin.val) = [0,1] at e
  by_cases h0 : M 1 0=0 <;> by_cases h1 : M 1 1=0 <;> by_cases h2 : M 1 2=0 <;> by_cases h3 : M 1 3=0 <;> simp [List.filter,bNZ,h0,h1,h2,h3] at e ⊢ <;> omega
private theorem d2 (M : Board) (eq : support M = shape) : M 2 0=0 ∧ 0<M 2 1 ∧ 0<M 2 2 ∧ 0<M 2 3 := by
  have e := congrArg (fun ls : List (List Nat) => ls.getD 2 []) eq
  change ((([0,1,2,3] : List (Fin 4)).filter (fun j => M 2 j != 0)).map Fin.val) = [1,2,3] at e
  by_cases h0 : M 2 0=0 <;> by_cases h1 : M 2 1=0 <;> by_cases h2 : M 2 2=0 <;> by_cases h3 : M 2 3=0 <;> simp [List.filter,bNZ,h0,h1,h2,h3] at e ⊢ <;> omega
private theorem d3 (M : Board) (eq : support M = shape) : M 3 0=0 ∧ M 3 1=0 ∧ 0<M 3 2 ∧ 0<M 3 3 := by
  have e := congrArg (fun ls : List (List Nat) => ls.getD 3 []) eq
  change ((([0,1,2,3] : List (Fin 4)).filter (fun j => M 3 j != 0)).map Fin.val) = [2,3] at e
  by_cases h0 : M 3 0=0 <;> by_cases h1 : M 3 1=0 <;> by_cases h2 : M 3 2=0 <;> by_cases h3 : M 3 3=0 <;> simp [List.filter,bNZ,h0,h1,h2,h3] at e ⊢ <;> omega

theorem faithfulParam (M : Board) {S P : Nat} (q : SPP M S P) : GoodParam S P := by
  obtain ⟨ms,ne,rs,cs⟩ := q
  obtain ⟨m00,m01,m02,m03⟩ := d0 M ms
  obtain ⟨m10,m11,m12,m13⟩ := d1 M ms
  obtain ⟨m20,m21,m22,m23⟩ := d2 M ms
  obtain ⟨m30,m31,m32,m33⟩ := d3 M ms
  have r0 := rs 0
  change ([M 0 0,M 0 1,M 0 2,M 0 3].filter (· != 0)).sum=S at r0
  simp [List.filter,bNZ,Nat.ne_of_gt m00,Nat.ne_of_gt m01,m02,m03,Nat.add_assoc] at r0
  have c0 := cs 0
  change ([M 0 0,M 1 0,M 2 0,M 3 0].filter (· != 0)).prod=P at c0
  simp [List.filter,bNZ,Nat.ne_of_gt m00,Nat.ne_of_gt m10,m20,m30,Nat.mul_assoc] at c0
  have r1 := rs 1
  change ([M 1 0,M 1 1,M 1 2,M 1 3].filter (· != 0)).sum=S at r1
  simp [List.filter,bNZ,Nat.ne_of_gt m10,Nat.ne_of_gt m11,m12,m13,Nat.add_assoc] at r1
  have c1 := cs 1
  change ([M 0 1,M 1 1,M 2 1,M 3 1].filter (· != 0)).prod=P at c1
  simp [List.filter,bNZ,Nat.ne_of_gt m01,Nat.ne_of_gt m11,Nat.ne_of_gt m21,m31,Nat.mul_assoc] at c1
  have r2 := rs 2
  change ([M 2 0,M 2 1,M 2 2,M 2 3].filter (· != 0)).sum=S at r2
  simp [List.filter,bNZ,m20,Nat.ne_of_gt m21,Nat.ne_of_gt m22,Nat.ne_of_gt m23,Nat.add_assoc] at r2
  have c2 := cs 2
  change ([M 0 2,M 1 2,M 2 2,M 3 2].filter (· != 0)).prod=P at c2
  simp [List.filter,bNZ,m02,m12,Nat.ne_of_gt m22,Nat.ne_of_gt m32,Nat.mul_assoc] at c2
  have r3 := rs 3
  change ([M 3 0,M 3 1,M 3 2,M 3 3].filter (· != 0)).sum=S at r3
  simp [List.filter,bNZ,m30,m31,Nat.ne_of_gt m32,Nat.ne_of_gt m33,Nat.add_assoc] at r3
  have c3 := cs 3
  change ([M 0 3,M 1 3,M 2 3,M 3 3].filter (· != 0)).prod=P at c3
  simp [List.filter,bNZ,m03,m13,Nat.ne_of_gt m23,Nat.ne_of_gt m33,Nat.mul_assoc] at c3
  change (([0,1,2,3] : List (Fin 4)).flatMap (row M)).Nodup at ne
  simp only [List.flatMap_cons,List.flatMap_nil,row,show ids=([0,1,2,3]:List (Fin 4)) by rfl,List.map_cons,List.map_nil] at ne
  simp [List.filter,bNZ,Nat.ne_of_gt m00,Nat.ne_of_gt m01,m02,m03,Nat.ne_of_gt m10,Nat.ne_of_gt m11,m12,m13,m20,Nat.ne_of_gt m21,Nat.ne_of_gt m22,Nat.ne_of_gt m23,m30,m31,Nat.ne_of_gt m32,Nat.ne_of_gt m33,List.nodup_cons] at ne
  have distinct : M 2 2 ≠ M 2 3 := by grind
  by_cases le : M 2 2 < M 2 3
  · exact toParam m00 m01 m21 m22 le r0 r1 (by omega) r3 c0 (by simpa [Nat.mul_assoc] using c1) c2 c3
  · exact toParam m00 m01 m21 m23 (by omega : M 2 3 < M 2 2) r0 r1 (by omega) (by omega) c0 (by simpa [Nat.mul_assoc] using c1) c3 c2

theorem forcedP {S P : Nat} (m : GoodParam S P) (sS : 546≤S) (pP : P≤65519) :
    ∃ t : Fin 182, pScan t.val = true := by
  obtain ⟨t,u,v,w,ht,hu,uv,tw,co,ss,pp,bd⟩ := m
  let z := u+v
  have hz : 2<z := by dsimp [z]; omega
  have hv : 0<v := by omega
  have hw : 0<w := by omega
  have hTW := Nat.mul_pos ht hw
  have ee := bd
  unfold bad at ee
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ee
  have ds : S/z=w := by rw [ss]; exact Nat.mul_div_cancel_left w (by omega)
  have du : z-u=v := by dsimp [z]; omega
  have e := ee.1.1.2
  change t*u*(z-u)*(S/z) % (S-z*t) = 0 at e
  rw [ds,du,←pp] at e
  have zprod : z ∣ P := by
    refine Nat.dvd_trans ?_ (Nat.dvd_of_mod_eq_zero e)
    exact Nat.dvd_sub (ss ▸ ⟨w,rfl⟩) ⟨t,rfl⟩
  have cu : Nat.Coprime z u := by
    dsimp [z,Nat.Coprime]; rw [Nat.gcd_self_add_left]; exact co.symm
  have cv : Nat.Coprime z v := by
    dsimp [z,Nat.Coprime]; rw [Nat.gcd_add_self_left]; exact co
  have zd : z ∣ t*w := (cu.mul_right cv).dvd_of_dvd_mul_left (by
    have fix : (u*v)*(t*w)=P := by grind
    rwa [fix])
  have pform : u*v*(t*w)=P := by grind
  have uv2 : 2≤u*v := by
    have q := Nat.mul_le_mul (show 1≤u by omega) (show 2≤v by omega)
    simpa using q
  have between : 2*(t*w)≤P := by
    rw [←pform]; exact Nat.mul_le_mul_right _ uv2
  have smallt : t<182 := by
    apply Classical.byContradiction; intro no
    have q := Nat.mul_le_mul (show 182≤t by omega) (show 182≤w by omega)
    omega
  have smallw : w≤65519/(2*t) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [show w*(2*t)=2*(t*w) by grind]; omega)
  have uvz : z≤1+u*v := by
    obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le (show 1≤u by omega)
    obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le (show 1≤v by omega)
    dsimp [z]; rw [ea,eb]; simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
  have smallz : z ≤ min (t*w) (1+65519/(t*w)) := by
    refine Nat.le_min.mpr ⟨Nat.le_of_dvd hTW zd,?_⟩
    have q : u*v ≤ 65519/(t*w) :=
      (Nat.le_div_iff_mul_le hTW).mpr (by rwa [pform])
    omega
  refine ⟨⟨t,smallt⟩,?_⟩
  change pScan t = true
  unfold pScan
  refine List.any_eq_true.mpr ⟨w,List.mem_range.mpr (by omega),?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨tw,List.any_eq_true.mpr ⟨z,List.mem_range.mpr (by omega),?_⟩⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨hz,Nat.mod_eq_zero_of_dvd zd⟩,by change 546 ≤ (u+v)*w;omega⟩,
    List.any_eq_true.mpr ⟨u,List.mem_range.mpr (by dsimp [z];omega),?_⟩⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hu,by rw [du,←pp];exact pP⟩, by rwa [ss] at bd⟩
end Fmin
