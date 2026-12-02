import Swarm.Contributions.BBFM7FiniteGeometricSquare

/-! All-depth exact raw moments on the carry-constrained free prefix.
The moment recursion uses only quadratic coefficient arithmetic and finite
geometric resolvents. A finite top cap has a proved directed error interval
with respect to the closed rational expressions. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.CarryTopCapMoments
open Swarm.BBFM7.FiniteGeometricSquare

noncomputable section

lemma scale_b (q : Quad) (s : ℝ) : (q.scale s).b = s*q.b := rfl
lemma scale_c (q : Quad) (s : ℝ) : (q.scale s).c = s*q.c := rfl
lemma affine_b (q : Quad) (a b : ℝ) :
    (q.affine a b).b = b*(q.b+2*q.c*a) := rfl
lemma affine_c (q : Quad) (a b : ℝ) :
    (q.affine a b).c = q.c*b^2 := rfl
lemma resolvent_b (r : ℝ) (q : Quad) :
    (resolvent r q).b = q.b/(1-r)+2*q.c*r/(1-r)^2 := rfl
lemma resolvent_c (r : ℝ) (q : Quad) :
    (resolvent r q).c = q.c/(1-r) := rfl

def Good (ts : List Term) : Prop :=
  ∀ t ∈ ts, 0 ≤ t.r ∧ t.r < 1

def ConstantTerms (ts : List Term) : Prop :=
  ∀ t ∈ ts, t.q.b=0 ∧ t.q.c=0

def LinearTerms (ts : List Term) : Prop :=
  ∀ t ∈ ts, t.q.c=0

def timesX (s : ℝ) : List Term → List Term
  | [] => []
  | t::ts => ⟨t.r,⟨0,s*t.q.a,s*t.q.b⟩⟩::timesX s ts

def timesX2 (s : ℝ) : List Term → List Term
  | [] => []
  | t::ts => ⟨t.r,⟨0,0,s*t.q.a⟩⟩::timesX2 s ts

def scaleTerms (s : ℝ) : List Term → List Term
  | [] => []
  | t::ts => ⟨t.r,t.q.scale s⟩::scaleTerms s ts

lemma constant_linear (ts : List Term) (h : ConstantTerms ts) :
    LinearTerms ts := fun t ht => (h t ht).2

lemma good_append (as bs : List Term) (ha : Good as) (hb : Good bs) :
    Good (as++bs) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact ha t h
  · exact hb t h

lemma linear_append (as bs : List Term) (ha : LinearTerms as) (hb : LinearTerms bs) :
    LinearTerms (as++bs) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact ha t h
  · exact hb t h

lemma timesX_eval (s : ℝ) (ts : List Term) (h : LinearTerms ts) (l : ℕ) :
    density (timesX s ts) l = s*(l:ℝ)*density ts l := by
  induction ts with
  | nil => simp [timesX,density]
  | cons t ts ih =>
    have ht := h t (by simp)
    have hs : LinearTerms ts := fun u hu => h u (by simp [hu])
    simp only [timesX,density,Term.eval,Quad.eval,ht,zero_mul,zero_add,
      add_zero,ih hs]
    ring

lemma timesX2_eval (s : ℝ) (ts : List Term) (h : ConstantTerms ts) (l : ℕ) :
    density (timesX2 s ts) l = s*(l:ℝ)^2*density ts l := by
  induction ts with
  | nil => simp [timesX2,density]
  | cons t ts ih =>
    have ht := h t (by simp)
    have hs : ConstantTerms ts := fun u hu => h u (by simp [hu])
    simp only [timesX2,density,Term.eval,Quad.eval,ht.1,ht.2,zero_mul,
      zero_add,add_zero,ih hs]
    ring

lemma scale_eval (s : ℝ) (ts : List Term) (l : ℕ) :
    density (scaleTerms s ts) l = s*density ts l := by
  induction ts with
  | nil => simp [scaleTerms,density]
  | cons t ts ih =>
    simp only [scaleTerms,density,Term.eval,eval_scale,ih]
    ring

lemma timesX_good (s : ℝ) (ts : List Term) (h : Good ts) : Good (timesX s ts) := by
  induction ts with
  | nil => simp [timesX,Good]
  | cons t ts ih =>
    intro u hu
    simp only [timesX,List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h t (by simp)
    · exact ih (fun v hv => h v (by simp [hv])) u hu

lemma timesX2_good (s : ℝ) (ts : List Term) (h : Good ts) : Good (timesX2 s ts) := by
  induction ts with
  | nil => simp [timesX2,Good]
  | cons t ts ih =>
    intro u hu
    simp only [timesX2,List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h t (by simp)
    · exact ih (fun v hv => h v (by simp [hv])) u hu

lemma scale_good (s : ℝ) (ts : List Term) (h : Good ts) : Good (scaleTerms s ts) := by
  induction ts with
  | nil => simp [scaleTerms,Good]
  | cons t ts ih =>
    intro u hu
    simp only [scaleTerms,List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h t (by simp)
    · exact ih (fun v hv => h v (by simp [hv])) u hu

lemma timesX_linear (s : ℝ) (ts : List Term) (h : ConstantTerms ts) :
    LinearTerms (timesX s ts) := by
  induction ts with
  | nil => simp [timesX,LinearTerms]
  | cons t ts ih =>
    intro u hu
    simp only [timesX,List.mem_cons] at hu
    rcases hu with rfl | hu
    · change s*t.q.b=0
      rw [(h t (by simp)).1,mul_zero]
    · exact ih (fun v hv => h v (by simp [hv])) u hu

lemma carry_good (r : ℝ) (eps : ℕ) (ts : List Term)
    (hr : 0 ≤ r ∧ r < 1) (h : Good ts) : Good (carry r eps ts) := by
  induction ts with
  | nil => simp [carry,Good]
  | cons t ts ih =>
    rw [carry]
    refine good_append _ _ ?_ (ih (fun u hu => h u (by simp [hu])))
    intro u hu
    simp only [carryOne,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact hr
    · have ht := h t (by simp)
      have hh : t.r^2 ≤ 1 := by
        nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le),ht.2]
      exact ⟨mul_nonneg hr.1 (sq_nonneg _),
        (mul_le_mul_of_nonneg_left hh hr.1).trans_lt (by simpa using hr.2)⟩

lemma carry_constant (r : ℝ) (eps : ℕ) (ts : List Term)
    (h : ConstantTerms ts) : ConstantTerms (carry r eps ts) := by
  induction ts with
  | nil => simp [carry,ConstantTerms]
  | cons t ts ih =>
    intro u hu
    rw [carry] at hu
    rcases List.mem_append.mp hu with hu | hu
    · simp only [carryOne,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨rfl,rfl⟩
      · have ht := h t (by simp)
        have hb : (resolvent t.r t.q).b = 0 := by
          rw [resolvent_b,ht.1,ht.2]
          simp
        have hc : (resolvent t.r t.q).c = 0 := by
          rw [resolvent_c,ht.2]
          simp
        simp [scale_b,scale_c,affine_b,affine_c,hb,hc]
    · exact ih (fun v hv => h v (by simp [hv])) u hu

lemma carry_linear (r : ℝ) (eps : ℕ) (ts : List Term)
    (h : LinearTerms ts) : LinearTerms (carry r eps ts) := by
  induction ts with
  | nil => simp [carry,LinearTerms]
  | cons t ts ih =>
    intro u hu
    rw [carry] at hu
    rcases List.mem_append.mp hu with hu | hu
    · simp only [carryOne,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl
      · rfl
      · have ht := h t (by simp)
        have hc : (resolvent t.r t.q).c = 0 := by
          rw [resolvent_c,ht]
          simp
        simp [scale_c,affine_c,hc]
    · exact ih (fun v hv => h v (by simp [hv])) u hu

structure MomentExpansion where
  mass : List Term
  first : List Term
  second : List Term

def Valid (M : MomentExpansion) : Prop :=
  ConstantTerms M.mass ∧ LinearTerms M.first ∧
    Good M.mass ∧ Good M.first ∧ Good M.second

def initial (r B : ℝ) : MomentExpansion :=
  ⟨[⟨r,⟨1,0,0⟩⟩],[⟨r,⟨0,B,0⟩⟩],[⟨r,⟨0,0,B^2⟩⟩]⟩

def step (r B : ℝ) (eps : ℕ) (M : MomentExpansion) : MomentExpansion :=
  let Z := carry r eps M.mass
  let U := carry r eps M.first
  let V := carry r eps M.second
  ⟨Z,U++timesX B Z,(V++timesX (2*B) U)++timesX2 (B^2) Z⟩

lemma initial_valid (r B : ℝ) (hr : 0 ≤ r ∧ r < 1) : Valid (initial r B) := by
  simp [Valid,initial,ConstantTerms,LinearTerms,Good,hr]

lemma step_valid (r B : ℝ) (eps : ℕ) (M : MomentExpansion)
    (hr : 0 ≤ r ∧ r < 1) (h : Valid M) : Valid (step r B eps M) := by
  rcases h with ⟨hc,hl,hz,hu,hv⟩
  have hc' := carry_constant r eps M.mass hc
  have hl' := carry_linear r eps M.first hl
  have hz' := carry_good r eps M.mass hr hz
  have hu' := carry_good r eps M.first hr hu
  have hv' := carry_good r eps M.second hr hv
  exact ⟨hc',linear_append _ _ hl' (timesX_linear B _ hc'),hz',
    good_append _ _ hu' (timesX_good B _ hz'),
    good_append _ _ (good_append _ _ hv' (timesX_good (2*B) _ hu'))
      (timesX2_good (B^2) _ hz')⟩

lemma good_ne_one (ts : List Term) (h : Good ts) :
    ∀ t ∈ ts, t.r ≠ 1 := fun t ht => ne_of_lt (h t ht).2

/-- Three raw moments after adding the actual carry constraint. The
mixed term is the genuine first moment, not an independent-lag estimate. -/
theorem step_eval (r B : ℝ) (eps l : ℕ) (M : MomentExpansion) (h : Valid M) :
    density (step r B eps M).mass l =
      r^l*(∑ j ∈ range (2*l+eps+1),density M.mass j) ∧
    density (step r B eps M).first l =
      r^l*((∑ j ∈ range (2*l+eps+1),density M.first j)+
        B*(l:ℝ)*(∑ j ∈ range (2*l+eps+1),density M.mass j)) ∧
    density (step r B eps M).second l =
      r^l*((∑ j ∈ range (2*l+eps+1),density M.second j)+
        2*B*(l:ℝ)*(∑ j ∈ range (2*l+eps+1),density M.first j)+
        (B*(l:ℝ))^2*(∑ j ∈ range (2*l+eps+1),density M.mass j)) := by
  rcases h with ⟨hc,hl,hz,hu,hv⟩
  have hZ := carry_eval r eps l M.mass (good_ne_one _ hz)
  have hU := carry_eval r eps l M.first (good_ne_one _ hu)
  have hV := carry_eval r eps l M.second (good_ne_one _ hv)
  have hc' := carry_constant r eps M.mass hc
  have hl' := carry_linear r eps M.first hl
  refine ⟨hZ,?_,?_⟩
  · simp only [step,density_append,
      timesX_eval B _ (constant_linear _ hc'),hZ,hU]
    ring
  · simp only [step,density_append,timesX_eval (2*B) _ hl',
      timesX2_eval (B^2) _ hc',hZ,hU,hV]
    ring

structure RawMoments where
  z : ℝ
  u : ℝ
  v : ℝ

/-- d+1 lag coordinates, with last lag l fixed. The sum over predecessors
is the exact carry condition, including either parity eps d. -/
def raw (r B : ℕ → ℝ) (eps : ℕ → ℕ) : ℕ → ℕ → RawMoments
  | 0,l => ⟨(r 0)^l,(r 0)^l*(B 0*(l:ℝ)),
      (r 0)^l*(B 0*(l:ℝ))^2⟩
  | d+1,l =>
    let Z := ∑ j ∈ range (2*l+eps d+1), (raw r B eps d j).z
    let U := ∑ j ∈ range (2*l+eps d+1), (raw r B eps d j).u
    let V := ∑ j ∈ range (2*l+eps d+1), (raw r B eps d j).v
    let X := B (d+1)*(l:ℝ)
    ⟨(r (d+1))^l*Z,(r (d+1))^l*(U+X*Z),
      (r (d+1))^l*(V+2*X*U+X^2*Z)⟩

def expansion (r B : ℕ → ℝ) (eps : ℕ → ℕ) : ℕ → MomentExpansion
  | 0 => initial (r 0) (B 0)
  | d+1 => step (r (d+1)) (B (d+1)) (eps d) (expansion r B eps d)

theorem expansion_valid (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (d : ℕ) :
    Valid (expansion r B eps d) := by
  induction d with
  | zero => exact initial_valid _ _ (hr 0)
  | succ d ih => exact step_valid _ _ _ _ (hr (d+1)) ih

/-- Exact all-depth compressed evaluation of the finite carry law.
No limits, differentiability, approximate coefficients or independent
coordinates are required. -/
theorem expansion_exact (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (d l : ℕ) :
    density (expansion r B eps d).mass l=(raw r B eps d l).z ∧
    density (expansion r B eps d).first l=(raw r B eps d l).u ∧
    density (expansion r B eps d).second l=(raw r B eps d l).v := by
  induction d generalizing l with
  | zero =>
    simp [expansion,initial,raw,density,Term.eval,Quad.eval]
    left
    ring
  | succ d ih =>
    have h := step_eval (r (d+1)) (B (d+1)) (eps d) l
      (expansion r B eps d) (expansion_valid r B eps hr d)
    have hz (j : ℕ) := (ih j).1
    have hu (j : ℕ) := (ih j).2.1
    have hv (j : ℕ) := (ih j).2.2
    simp_rw [hz,hu,hv] at h
    simpa only [expansion,raw,mul_assoc] using h

/-- The original, uncompressed top-cap mass and both raw moments have
directed error bounds for EVERY cap n>=K. -/
theorem all_caps_error (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (d K n : ℕ) (hKn : K ≤ n) :
    let M := expansion r B eps d
    |(∑ l ∈ range n,(raw r B eps d l).z)-closedTotal M.mass| ≤ errorAt K M.mass ∧
    |(∑ l ∈ range n,(raw r B eps d l).u)-closedTotal M.first| ≤ errorAt K M.first ∧
    |(∑ l ∈ range n,(raw r B eps d l).v)-closedTotal M.second| ≤ errorAt K M.second := by
  dsimp only
  rcases expansion_valid r B eps hr d with ⟨_,_,hz,hu,hv⟩
  have a := density_uniform_error _ hz K n hKn
  have b := density_uniform_error _ hu K n hKn
  have c := density_uniform_error _ hv K n hKn
  have ha (l : ℕ) : density (expansion r B eps d).mass l=(raw r B eps d l).z :=
    (expansion_exact r B eps hr d l).1
  have hb (l : ℕ) : density (expansion r B eps d).first l=(raw r B eps d l).u :=
    (expansion_exact r B eps hr d l).2.1
  have hc (l : ℕ) : density (expansion r B eps d).second l=(raw r B eps d l).v :=
    (expansion_exact r B eps hr d l).2.2
  exact ⟨by simpa only [ha] using a,by simpa only [hb] using b,by simpa only [hc] using c⟩

/-- Build the signed square directly before enclosing the remainder.
This preserves cancellation in the finite moment combination. -/
def squareTerms (M : MomentExpansion) (S : ℝ) : List Term :=
  (M.second++scaleTerms (-2*S) M.first)++scaleTerms (S^2) M.mass

lemma squareTerms_good (M : MomentExpansion) (S : ℝ) (h : Valid M) :
    Good (squareTerms M S) := by
  rcases h with ⟨_,_,hz,hu,hv⟩
  exact good_append _ _ (good_append _ _ hv (scale_good _ _ hu)) (scale_good _ _ hz)

theorem signed_square_error (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (d K n : ℕ) (hKn : K ≤ n) (S : ℝ) :
    let Q := squareTerms (expansion r B eps d) S
    |(∑ l ∈ range n, ((raw r B eps d l).v-2*S*(raw r B eps d l).u+
        S^2*(raw r B eps d l).z))-closedTotal Q| ≤ errorAt K Q := by
  dsimp only
  have h := density_uniform_error _ (squareTerms_good _ S
    (expansion_valid r B eps hr d)) K n hKn
  have he (l : ℕ) : density (squareTerms (expansion r B eps d) S) l =
      (raw r B eps d l).v-2*S*(raw r B eps d l).u+S^2*(raw r B eps d l).z := by
    rcases expansion_exact r B eps hr d l with ⟨hz,hu,hv⟩
    simp only [squareTerms,density_append,scale_eval,hz,hu,hv]
    ring
  simpa only [he] using h

/-- A single positive mass guard and the two closed expressions bound the
normalized signed square at every larger top cap. The lower mass and upper
numerator use directed remainders, not an asserted infinite moment. -/
theorem normalized_square_cap_le (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (d K n : ℕ) (hKn : K ≤ n) (S : ℝ)
    (hpos : 0 < closedTotal (expansion r B eps d).mass-
      errorAt K (expansion r B eps d).mass)
    (hnum : 0 ≤ closedTotal (squareTerms (expansion r B eps d) S)+
      errorAt K (squareTerms (expansion r B eps d) S)) :
    (∑ l ∈ range n, ((raw r B eps d l).v-2*S*(raw r B eps d l).u+
      S^2*(raw r B eps d l).z))/(∑ l ∈ range n,(raw r B eps d l).z) ≤
      (closedTotal (squareTerms (expansion r B eps d) S)+
        errorAt K (squareTerms (expansion r B eps d) S))/
      (closedTotal (expansion r B eps d).mass-errorAt K (expansion r B eps d).mass) := by
  have hz := (all_caps_error r B eps hr d K n hKn).1
  have hs := signed_square_error r B eps hr d K n hKn S
  let L := closedTotal (expansion r B eps d).mass-errorAt K (expansion r B eps d).mass
  let U := closedTotal (squareTerms (expansion r B eps d) S)+
    errorAt K (squareTerms (expansion r B eps d) S)
  let Z := ∑ l ∈ range n,(raw r B eps d l).z
  let P := ∑ l ∈ range n,((raw r B eps d l).v-2*S*(raw r B eps d l).u+
    S^2*(raw r B eps d l).z)
  have hL : L ≤ Z := by
    have h := (abs_le.mp hz).1
    dsimp [L,Z]
    linarith only [h]
  have hU : P ≤ U := by
    have h := (abs_le.mp hs).2
    dsimp [P,U]
    linarith only [h]
  have hZ : 0 < Z := hpos.trans_le hL
  change P/Z ≤ U/L
  apply (div_le_div_iff₀ hZ hpos).2
  exact (mul_le_mul_of_nonneg_right hU hpos.le).trans
    (mul_le_mul_of_nonneg_left hL hnum)

end

#print axioms expansion_exact
#print axioms all_caps_error
#print axioms signed_square_error
#print axioms normalized_square_cap_le

end Swarm.BBFM7.CarryTopCapMoments
