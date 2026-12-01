import Mathlib

/-! Exact saturation endpoints for the signed carry Bellman budget.
The finite integer checks use a shared scale and no rational gcd.
No upper bound on the physical count appears in the endpoint theorem. -/
namespace Swarm.BBFM7.BellmanExactBreakpoints

structure Row where
  s : ℕ
  v : ℕ
  c : ℕ
  b : ℕ

def scale : ℕ := 1000000

def uNum (r : Row) (p q : ℕ) : ℕ :=
  min (r.s*q) (r.c*p)+r.b*q
def vNum (r : Row) (p q : ℕ) : ℕ :=
  min (r.v*q) (r.c*p)+2*r.b*q
def sumUNum (rs : List Row) (p q : ℕ) : ℕ :=
  match rs with
  | [] => 0
  | r::rs => uNum r p q+sumUNum rs p q
def scoreNum (rs : List Row) (p q : ℕ) : ℕ :=
  match rs with
  | [] => 0
  | r::rs => uNum r p q*(vNum r p q+2*sumUNum rs p q-2*scale*q)+scoreNum rs p q
def constant (rs : List Row) : ℕ := scale+(rs.map Row.b).sum+1
def totalNum (rs : List Row) (p q : ℕ) : ℕ :=
  (constant rs*q)^2+scoreNum rs p q

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b
def capRow (Z w : ℕ) : Row :=
  let f := if w=1 then 32 else 1
  let g := if w=1 then 31 else 1
  let s := scale*w*f*(288^w+Z^w)
  let t := g*288^w
  ⟨ceilDiv s t,ceilDiv (2*s) t,
    ceilDiv (2*scale*Z^(w-1)) (288^(w-1)),
    ceilDiv (2*scale*w*Z^(2*w)) (288^(2*w))⟩
def boundaries : List ℕ := [0,4,9,19,41,56,66,75,83,90,96]
def witnesses : List ℕ := [284,393,396,344,408,406,381,367,360,358]
def left (j : ℕ) : ℕ := boundaries.getD j 0
def right (j : ℕ) : ℕ := boundaries.getD (j+1) 0
def witness (j : ℕ) : ℕ := witnesses.getD j 0
def rows (j : ℕ) : List Row := [1,2,4,8,16,32].map (capRow (right j))
def baseNum (j : ℕ) : ℕ := max (49*288) (2048*left j)
def slope (j : ℕ) : ℕ := 1000*(1000*(witness j)^2-1)
def endpoints (j : ℕ) : List (ℕ × ℕ) :=
  (baseNum j,288)::(rows j).flatMap (fun r => [(r.s,r.c),(r.v,r.c)])
def pointCheck (j : ℕ) (x : ℕ × ℕ) : Bool :=
  decide (0<x.2 ∧ (x.1*288<baseNum j*x.2 ∨
    totalNum (rows j) x.1 x.2≤slope j*x.1*x.2))
def check (j : ℕ) : Bool := (endpoints j).all (pointCheck j)

set_option maxRecDepth 10000 in
theorem checked0 : check 0 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked1 : check 1 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked2 : check 2 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked3 : check 3 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked4 : check 4 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked5 : check 5 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked6 : check 6 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked7 : check 7 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked8 : check 8 = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem checked9 : check 9 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j<10) : check j = true := by
  interval_cases j <;> first
    | exact checked0 | exact checked1 | exact checked2 | exact checked3
    | exact checked4 | exact checked5 | exact checked6 | exact checked7
    | exact checked8 | exact checked9

noncomputable section

def u (r : Row) (x : ℝ) : ℝ := min (r.s:ℝ) ((r.c:ℝ)*x)+(r.b:ℝ)
def v (r : Row) (x : ℝ) : ℝ := min (r.v:ℝ) ((r.c:ℝ)*x)+2*(r.b:ℝ)
def sumU (rs : List Row) (x : ℝ) : ℝ :=
  match rs with
  | [] => 0
  | r::rs => u r x+sumU rs x
def score (rs : List Row) (x : ℝ) : ℝ :=
  match rs with
  | [] => 0
  | r::rs => u r x*max 0 (v r x+2*sumU rs x-2*(scale:ℝ))+score rs x
def total (rs : List Row) (x : ℝ) : ℝ := (constant rs:ℝ)^2+score rs x

private lemma cast_min (a b : ℕ) : ((min a b : ℕ):ℝ)=min (a:ℝ) (b:ℝ) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (by exact_mod_cast h : (a:ℝ)≤b)]
  · rw [min_eq_right h,min_eq_right (by exact_mod_cast h : (b:ℝ)≤a)]
private lemma cast_sub (a b : ℕ) : ((a-b:ℕ):ℝ)=max 0 ((a:ℝ)-(b:ℝ)) := by
  by_cases h : b≤a
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h : (b:ℝ)≤a))]
  · have h' : a≤b := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast h' : (a:ℝ)≤b))]
private lemma scaled_min (q x y : ℝ) (hq : 0≤q) :
    min (q*x) (q*y)=q*min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h hq),min_eq_left h]
  · rw [min_eq_right (mul_le_mul_of_nonneg_left h hq),min_eq_right h]
private lemma scaled_max (q x : ℝ) (hq : 0≤q) :
    max 0 (q*x)=q*max 0 x := by
  by_cases h : 0≤x
  · rw [max_eq_right h,max_eq_right (mul_nonneg hq h)]
  · have h' : x≤0 := le_of_not_ge h
    rw [max_eq_left h',max_eq_left (mul_nonpos_of_nonneg_of_nonpos hq h'),mul_zero]
private lemma scaled_div (a p q : ℝ) (hq : q≠0) :
    q*(a*(p/q))=a*p := by
  calc
    q*(a*(p/q))=a*((p/q)*q) := by ring
    _=a*p := by rw [div_mul_cancel₀ _ hq]

private lemma u_cast (r : Row) (p q : ℕ) (hq : 0<q) :
    (uNum r p q:ℝ)=(q:ℝ)*u r ((p:ℝ)/q) := by
  have hq' : (q:ℝ)≠0 := by exact_mod_cast (ne_of_gt hq)
  simp only [uNum,u,Nat.cast_add,Nat.cast_mul,cast_min]
  rw [mul_add,←scaled_min _ _ _ (Nat.cast_nonneg q),
    scaled_div _ _ _ hq',mul_comm (q:ℝ) (r.s:ℝ),mul_comm (q:ℝ) (r.b:ℝ)]
private lemma v_cast (r : Row) (p q : ℕ) (hq : 0<q) :
    (vNum r p q:ℝ)=(q:ℝ)*v r ((p:ℝ)/q) := by
  have hq' : (q:ℝ)≠0 := by exact_mod_cast (ne_of_gt hq)
  simp only [vNum,v,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,cast_min]
  rw [mul_add,←scaled_min _ _ _ (Nat.cast_nonneg q),
    scaled_div _ _ _ hq',mul_comm (q:ℝ) (r.v:ℝ)]
  ring
private lemma sumU_cast (rs : List Row) (p q : ℕ) (hq : 0<q) :
    (sumUNum rs p q:ℝ)=(q:ℝ)*sumU rs ((p:ℝ)/q) := by
  induction rs with
  | nil => simp [sumUNum,sumU]
  | cons r rs ih =>
    simp only [sumUNum,sumU,Nat.cast_add,u_cast r p q hq,ih]
    ring
private lemma score_cast (rs : List Row) (p q : ℕ) (hq : 0<q) :
    (scoreNum rs p q:ℝ)=(q:ℝ)^2*score rs ((p:ℝ)/q) := by
  induction rs with
  | nil => simp [scoreNum,score]
  | cons r rs ih =>
    simp only [scoreNum,score,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,cast_sub,
      u_cast r p q hq,v_cast r p q hq,sumU_cast rs p q hq,ih]
    have he : (q:ℝ)*v r ((p:ℝ)/q)+2*((q:ℝ)*sumU rs ((p:ℝ)/q))-
        2*(scale:ℝ)*(q:ℝ) =
        (q:ℝ)*(v r ((p:ℝ)/q)+2*sumU rs ((p:ℝ)/q)-2*(scale:ℝ)) := by ring
    rw [he,scaled_max _ _ (Nat.cast_nonneg q)]
    ring
theorem total_cast (rs : List Row) (p q : ℕ) (hq : 0<q) :
    (totalNum rs p q:ℝ)=(q:ℝ)^2*total rs ((p:ℝ)/q) := by
  simp only [totalNum,total,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,score_cast rs p q hq]
  ring

private lemma u_mono (r : Row) {L U : ℝ} (h : L≤U) : u r L≤u r U :=
  add_le_add_right (min_le_min le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r.c))) _
private lemma v_mono (r : Row) {L U : ℝ} (h : L≤U) : v r L≤v r U :=
  add_le_add_right (min_le_min le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r.c))) _
private lemma u_nonneg (r : Row) {L : ℝ} (h : 0≤L) : 0≤u r L :=
  add_nonneg (le_min (Nat.cast_nonneg r.s) (mul_nonneg (Nat.cast_nonneg r.c) h)) (Nat.cast_nonneg r.b)
private lemma sumU_mono (rs : List Row) {L U : ℝ} (h : L≤U) : sumU rs L≤sumU rs U := by
  induction rs with
  | nil => simp [sumU]
  | cons r rs ih => exact add_le_add (u_mono r h) ih

private lemma min_chord (s c L U t : ℝ) (hc : 0≤c) (hLU : L≤U)
    (ht0 : 0≤t) (ht1 : t≤1) (h : s≤c*L ∨ c*U≤s) :
    min s (c*((1-t)*L+t*U))=(1-t)*min s (c*L)+t*min s (c*U) := by
  have hL : L≤(1-t)*L+t*U := by nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr hLU)]
  have hU : (1-t)*L+t*U≤U := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hLU)]
  rcases h with h | h
  · rw [min_eq_left (h.trans (mul_le_mul_of_nonneg_left hL hc)),min_eq_left h,
      min_eq_left (h.trans (mul_le_mul_of_nonneg_left hLU hc))]
    ring
  · rw [min_eq_right ((mul_le_mul_of_nonneg_left hU hc).trans h),
      min_eq_right ((mul_le_mul_of_nonneg_left hLU hc).trans h),min_eq_right h]
    ring

def noCross (r : Row) (L U : ℝ) : Prop :=
  ((r.s:ℝ)≤(r.c:ℝ)*L ∨ (r.c:ℝ)*U≤(r.s:ℝ)) ∧
  ((r.v:ℝ)≤(r.c:ℝ)*L ∨ (r.c:ℝ)*U≤(r.v:ℝ))

private lemma u_chord (r : Row) (L U t : ℝ) (hLU : L≤U)
    (ht0 : 0≤t) (ht1 : t≤1) (h : noCross r L U) :
    u r ((1-t)*L+t*U)=(1-t)*u r L+t*u r U := by
  unfold u
  rw [min_chord _ _ _ _ _ (Nat.cast_nonneg r.c) hLU ht0 ht1 h.1]
  ring
private lemma v_chord (r : Row) (L U t : ℝ) (hLU : L≤U)
    (ht0 : 0≤t) (ht1 : t≤1) (h : noCross r L U) :
    v r ((1-t)*L+t*U)=(1-t)*v r L+t*v r U := by
  unfold v
  rw [min_chord _ _ _ _ _ (Nat.cast_nonneg r.c) hLU ht0 ht1 h.2]
  ring
private lemma sumU_chord (rs : List Row) (L U t : ℝ) (hLU : L≤U)
    (ht0 : 0≤t) (ht1 : t≤1) (h : ∀ r∈rs, noCross r L U) :
    sumU rs ((1-t)*L+t*U)=(1-t)*sumU rs L+t*sumU rs U := by
  induction rs with
  | nil => simp [sumU]
  | cons r rs ih =>
    have hr := h r (by simp)
    have hrest : ∀ a∈rs,noCross a L U := fun a ha => h a (List.mem_cons_of_mem r ha)
    simp only [sumU,u_chord r L U t hLU ht0 ht1 hr,ih hrest]
    ring

/-- Direct convexity of a nonnegative increasing affine factor
times the positive part of another increasing affine factor. -/
theorem product_chord (u0 u1 y0 y1 t : ℝ)
    (hu0 : 0≤u0) (hu : u0≤u1) (hy : y0≤y1) (ht0 : 0≤t) (ht1 : t≤1) :
    ((1-t)*u0+t*u1)*max 0 ((1-t)*y0+t*y1)≤
      (1-t)*(u0*max 0 y0)+t*(u1*max 0 y1) := by
  have ht : 0≤1-t := sub_nonneg.mpr ht1
  have hU : 0≤(1-t)*u0+t*u1 :=
    add_nonneg (mul_nonneg ht hu0) (mul_nonneg ht0 (hu0.trans hu))
  have hmax : max 0 ((1-t)*y0+t*y1)≤(1-t)*max 0 y0+t*max 0 y1 := by
    apply max_le
    · exact add_nonneg (mul_nonneg ht (le_max_left _ _)) (mul_nonneg ht0 (le_max_left _ _))
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
  have hp := mul_le_mul_of_nonneg_left hmax hU
  have hm : max 0 y0≤max 0 y1 := max_le_max le_rfl hy
  have hc := mul_nonneg (mul_nonneg (mul_nonneg ht0 ht) (sub_nonneg.mpr hu)) (sub_nonneg.mpr hm)
  calc
    _ ≤ ((1-t)*u0+t*u1)*((1-t)*max 0 y0+t*max 0 y1) := hp
    _ ≤ _ := by
      have he : ((1-t)*u0+t*u1)*((1-t)*max 0 y0+t*max 0 y1)+
          t*(1-t)*(u1-u0)*(max 0 y1-max 0 y0)=
          (1-t)*(u0*max 0 y0)+t*(u1*max 0 y1) := by ring
      linarith only [he,hc]

theorem total_chord (rs : List Row) (L U t : ℝ) (hL : 0≤L) (hLU : L≤U)
    (ht0 : 0≤t) (ht1 : t≤1) (h : ∀ r∈rs,noCross r L U) :
    total rs ((1-t)*L+t*U)≤(1-t)*total rs L+t*total rs U := by
  have hs : score rs ((1-t)*L+t*U)≤(1-t)*score rs L+t*score rs U := by
    induction rs with
    | nil => simp [score]
    | cons r rs ih =>
      have hr := h r (by simp)
      have hrest : ∀ a∈rs,noCross a L U := fun a ha => h a (List.mem_cons_of_mem r ha)
      have he : v r ((1-t)*L+t*U)+2*sumU rs ((1-t)*L+t*U)-2*(scale:ℝ)=
          (1-t)*(v r L+2*sumU rs L-2*(scale:ℝ))+
          t*(v r U+2*sumU rs U-2*(scale:ℝ)) := by
        rw [v_chord r L U t hLU ht0 ht1 hr,sumU_chord rs L U t hLU ht0 ht1 hrest]
        ring
      have hy : v r L+2*sumU rs L-2*(scale:ℝ)≤v r U+2*sumU rs U-2*(scale:ℝ) := by
        linarith only [v_mono r hLU,sumU_mono rs hLU]
      have hp := product_chord (u r L) (u r U) _ _ t (u_nonneg r hL) (u_mono r hLU) hy ht0 ht1
      simp only [score,u_chord r L U t hLU ht0 ht1 hr,he]
      nlinarith only [hp,ih hrest]
  unfold total
  nlinarith only [hs]

private lemma score_sat (rs : List Row) (L N : ℝ) (hLN : L≤N)
    (h : ∀ r∈rs,(r.s:ℝ)≤(r.c:ℝ)*L ∧ (r.v:ℝ)≤(r.c:ℝ)*L) :
    score rs N=score rs L := by
  have hu : ∀ r∈rs,u r N=u r L := by
    intro r hr
    unfold u
    rw [min_eq_left ((h r hr).1.trans (mul_le_mul_of_nonneg_left hLN (Nat.cast_nonneg r.c))),
      min_eq_left (h r hr).1]
  have hv : ∀ r∈rs,v r N=v r L := by
    intro r hr
    unfold v
    rw [min_eq_left ((h r hr).2.trans (mul_le_mul_of_nonneg_left hLN (Nat.cast_nonneg r.c))),
      min_eq_left (h r hr).2]
  have hsum (xs : List Row) (hh : ∀ r∈xs,u r N=u r L) : sumU xs N=sumU xs L := by
    induction xs with
    | nil => simp [sumU]
    | cons a xs ih =>
      simp only [sumU,hh a (by simp),ih (fun r hr => hh r (List.mem_cons_of_mem a hr))]
  clear h
  induction rs with
  | nil => simp [score]
  | cons r rs ih =>
    have hurest : ∀ a∈rs,u a N=u a L := fun a ha => hu a (List.mem_cons_of_mem r ha)
    have hvrest : ∀ a∈rs,v a N=v a L := fun a ha => hv a (List.mem_cons_of_mem r ha)
    simp only [score,hu r (by simp),hv r (by simp),hsum rs hurest,ih hurest hvrest]

/-- Exact endpoint transport, including the saturated half-line. -/
theorem endpoint_bound (rs : List Row) (B : Finset ℝ) (base H N : ℝ)
    (hb0 : 0≤base) (hH : 0≤H) (hN : base≤N) (hb : base∈B)
    (hpoints : ∀ r∈rs, 0<(r.c:ℝ) ∧
      (r.s:ℝ)/(r.c:ℝ)∈B ∧ (r.v:ℝ)/(r.c:ℝ)∈B)
    (hcheck : ∀ x∈B,base≤x → total rs x≤H*x) :
    total rs N≤H*N := by
  classical
  let A := B.filter (fun x => base≤x ∧ x≤N)
  have hA : A.Nonempty := ⟨base,Finset.mem_filter.mpr ⟨hb,le_rfl,hN⟩⟩
  let L := A.max' hA
  have hLmem : L∈A := Finset.max'_mem A hA
  have hL : L∈B ∧ base≤L ∧ L≤N := Finset.mem_filter.mp hLmem
  have below (x : ℝ) (hx : x∈B) (hxN : x≤N) : x≤L := by
    by_cases h : base≤x
    · exact Finset.le_max' A x (Finset.mem_filter.mpr ⟨hx,h,hxN⟩)
    · exact (le_of_not_ge h).trans hL.2.1
  let Z := B.filter (fun x => N≤x)
  by_cases hZ : Z.Nonempty
  · let U := Z.min' hZ
    have hUmem : U∈Z := Finset.min'_mem Z hZ
    have hU : U∈B ∧ N≤U := Finset.mem_filter.mp hUmem
    have hLU : L≤U := hL.2.2.trans hU.2
    by_cases he : L=U
    · have hNL : N=L := le_antisymm (by simpa only [← he] using hU.2) hL.2.2
      rw [hNL]
      exact hcheck L hL.1 hL.2.1
    · have hlt : L<U := lt_of_le_of_ne hLU he
      have loc (x : ℝ) (hx : x∈B) : x≤L ∨ U≤x := by
        by_cases hxN : x≤N
        · exact Or.inl (below x hx hxN)
        · exact Or.inr (Finset.min'_le Z x (Finset.mem_filter.mpr ⟨hx,le_of_not_ge hxN⟩))
      have hnc : ∀ r∈rs,noCross r L U := by
        intro r hr
        obtain ⟨hc,hs,hv⟩ := hpoints r hr
        constructor
        · rcases loc _ hs with hh | hh
          · exact Or.inl (by simpa only [mul_comm] using (div_le_iff₀ hc).mp hh)
          · exact Or.inr (by simpa only [mul_comm] using (le_div_iff₀ hc).mp hh)
        · rcases loc _ hv with hh | hh
          · exact Or.inl (by simpa only [mul_comm] using (div_le_iff₀ hc).mp hh)
          · exact Or.inr (by simpa only [mul_comm] using (le_div_iff₀ hc).mp hh)
      let t := (N-L)/(U-L)
      have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr hL.2.2) (sub_nonneg.mpr hLU)
      have ht1 : t≤1 := by
        dsimp [t]
        apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
        linarith only [hU.2]
      have hmul : t*(U-L)=N-L := div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))
      have hx : (1-t)*L+t*U=N := by nlinarith only [hmul]
      have hc := total_chord rs L U t (hb0.trans hL.2.1) hLU ht0 ht1 hnc
      rw [hx] at hc
      have h1 := mul_le_mul_of_nonneg_left (hcheck L hL.1 hL.2.1) (sub_nonneg.mpr ht1)
      have h2 := mul_le_mul_of_nonneg_left (hcheck U hU.1 (hN.trans hU.2)) ht0
      calc
        _ ≤ (1-t)*total rs L+t*total rs U := hc
        _ ≤ (1-t)*(H*L)+t*(H*U) := add_le_add h1 h2
        _ = H*N := by rw [←hx]; ring
  · have loc (x : ℝ) (hx : x∈B) : x≤L := by
      by_cases hxN : N≤x
      · exact False.elim (hZ ⟨x,Finset.mem_filter.mpr ⟨hx,hxN⟩⟩)
      · exact below x hx (le_of_not_ge hxN)
    have hs : ∀ r∈rs,(r.s:ℝ)≤(r.c:ℝ)*L ∧ (r.v:ℝ)≤(r.c:ℝ)*L := by
      intro r hr
      obtain ⟨hc,h1,h2⟩ := hpoints r hr
      exact ⟨by simpa only [mul_comm] using (div_le_iff₀ hc).mp (loc _ h1),
        by simpa only [mul_comm] using (div_le_iff₀ hc).mp (loc _ h2)⟩
    calc
      total rs N=total rs L := by unfold total; rw [score_sat rs L N hL.2.2 hs]
      _ ≤ H*L := hcheck L hL.1 hL.2.1
      _ ≤ H*N := mul_le_mul_of_nonneg_left hL.2.2 hH

theorem check_endpoint (j : ℕ) (hj : j<10) (x : ℕ × ℕ) (hx : x∈endpoints j) :
    0<x.2 ∧ (x.1*288<baseNum j*x.2 ∨
      totalNum (rows j) x.1 x.2≤slope j*x.1*x.2) :=
  of_decide_eq_true (List.all_eq_true.mp (checked j hj) x hx)

/-- Closed count bound on every real count in an accepted physical cell. -/
theorem physical_count (j : ℕ) (hj : j<10) (N : ℝ)
    (hN : (baseNum j:ℝ)/288≤N) :
    total (rows j) N≤(slope j:ℝ)*N := by
  classical
  let B := ((endpoints j).map (fun x : ℕ × ℕ => (x.1:ℝ)/x.2)).toFinset
  have hin (x : ℕ × ℕ) (hx : x∈endpoints j) : (x.1:ℝ)/x.2∈B :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  apply endpoint_bound (rows j) B ((baseNum j:ℝ)/288) (slope j:ℝ) N
    (by positivity) (by positivity) hN
  · exact hin (baseNum j,288) (by simp [endpoints])
  · intro r hr
    have h1 : (r.s,r.c)∈endpoints j := List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)
    have h2 : (r.v,r.c)∈endpoints j := List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)
    exact ⟨by exact_mod_cast (check_endpoint j hj _ h1).1,hin _ h1,hin _ h2⟩
  · intro x hx hbx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨hq,hguard⟩ := check_endpoint j hj p hp
    have hqR : 0<(p.2:ℝ) := by exact_mod_cast hq
    rcases hguard with hbad | hgood
    · have hh : (p.1:ℝ)*288<(baseNum j:ℝ)*(p.2:ℝ) := by exact_mod_cast hbad
      have h := (div_le_div_iff₀ (by norm_num : (0:ℝ)<288) hqR).mp hbx
      linarith only [hh,h]
    · have hh : (totalNum (rows j) p.1 p.2:ℝ)≤(slope j:ℝ)*(p.1:ℝ)*(p.2:ℝ) := by
        exact_mod_cast hgood
      rw [total_cast _ _ _ hq] at hh
      apply (mul_le_mul_left (show 0<(p.2:ℝ)^2 by positivity)).mp
      calc
        _ ≤ (slope j:ℝ)*(p.1:ℝ)*(p.2:ℝ) := hh
        _ = _ := by
          field_simp [ne_of_gt hqR]
          all_goals ring

end
end Swarm.BBFM7.BellmanExactBreakpoints

#print axioms Swarm.BBFM7.BellmanExactBreakpoints.physical_count
