import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! All-depth deterministic moment payments for the literal dyadic path
groups. The small-tilt sum is bounded by a finite exponential tangent
telescope, with no integral or numerical enclosure. -/

namespace Swarm.BBFM7.DyadicMoment
open Finset Set
noncomputable section

set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def W (i : ℕ) : ℕ := 2^i
def w (i : ℕ) : ℝ := W i
def Z (z : ℝ) (i : ℕ) : ℝ := z^(W i)

lemma w_pos (i : ℕ) : 0 < w i := by
  unfold w W
  positivity

lemma w_succ (i : ℕ) : w (i+1) = 2*w i := by
  simp [w,W,pow_succ,mul_comm]

lemma Z_succ (z : ℝ) (i : ℕ) : Z z (i+1) = (Z z i)^2 := by
  unfold Z W
  rw [pow_succ (2:ℕ),pow_mul]

def H2 (x : ℝ) : ℝ := (1+x)*Real.exp (-x)
def H3 (x : ℝ) : ℝ := (2+2*x+x^2)*Real.exp (-x)
def P2 (t x : ℝ) : ℝ := (1+t)*x^2/2-x^3/3
def P3 (t x : ℝ) : ℝ := (1+t)*x^3/3-x^4/4

lemma neg_exp_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  apply ((Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)).congr_deriv
  simp

lemma H2_deriv (x : ℝ) : HasDerivAt H2 (-x*Real.exp (-x)) x := by
  have h : HasDerivAt (fun y : ℝ => 1+y) 1 x := by
    change HasDerivAt ((fun _ : ℝ => 1) + id) 1 x
    exact ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).congr_deriv (by simp)
  unfold H2
  apply (h.mul (neg_exp_deriv x)).congr_deriv
  ring

lemma H3_deriv (x : ℝ) : HasDerivAt H3 (-x^2*Real.exp (-x)) x := by
  have h : HasDerivAt (fun y : ℝ => 2+2*y+y^2) (2+2*x) x := by
    have hf : (fun y : ℝ => 2+2*y+y^2) =ᶠ[nhds x]
        (((fun _ : ℝ => 2) + fun y => 2*id y) + id^2) := by
      filter_upwards with y
      simp
    apply ((((hasDerivAt_const x (2:ℝ)).add ((hasDerivAt_id x).const_mul 2)).add
      ((hasDerivAt_id x).pow 2)).congr_of_eventuallyEq hf).congr_deriv
    simp only [id_eq]
    ring
  unfold H3
  apply (h.mul (neg_exp_deriv x)).congr_deriv
  ring

lemma P2_deriv (t x : ℝ) : HasDerivAt (P2 t) (x*(1+t-x)) x := by
  unfold P2
  have hf : (fun x => (1+t)*x^2/2 - x^3/3) =ᶠ[nhds x]
      ((fun y => (1+t)/2*(id^2) y) - fun y => 1/3*(id^3) y) := by
    filter_upwards with y
    simp
    ring
  apply ((((hasDerivAt_id x).pow 2).const_mul ((1+t)/2)).sub
    (((hasDerivAt_id x).pow 3).const_mul (1/3))).congr_of_eventuallyEq hf |>.congr_deriv
  simp only [id_eq]
  ring

lemma P3_deriv (t x : ℝ) : HasDerivAt (P3 t) (x^2*(1+t-x)) x := by
  unfold P3
  have hf : (fun x => (1+t)*x^3/3 - x^4/4) =ᶠ[nhds x]
      ((fun y => (1+t)/3*(id^3) y) - fun y => 1/4*(id^4) y) := by
    filter_upwards with y
    simp
    ring
  apply ((((hasDerivAt_id x).pow 3).const_mul ((1+t)/3)).sub
    (((hasDerivAt_id x).pow 4).const_mul (1/4))).congr_of_eventuallyEq hf |>.congr_deriv
  simp only [id_eq]
  ring

lemma tangent_exp (t x : ℝ) :
    Real.exp (-t)*(1+t-x) ≤ Real.exp (-x) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-x))
    (Real.exp_nonneg (-t))
  rw [← Real.exp_add, show -t+(t-x) = -x by ring] at h
  linarith only [h]

lemma monotone_from_deriv {f g : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · intro x _
    exact (hd x).continuousAt.continuousWithinAt
  · intro x _
    exact (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x).deriv]
    exact hg x (interior_subset hx)

lemma H2_le_one (x : ℝ) (hx : 0 ≤ x) : H2 x ≤ 1 := by
  have hm : MonotoneOn (fun y => -H2 y) (Icc 0 x) :=
    monotone_from_deriv (fun y => (H2_deriv y).neg)
      (fun y hy => by
        have h := mul_nonneg hy.1 (Real.exp_nonneg (-y))
        linarith only [h])
  have h := hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simpa [H2] using h

lemma H3_le_two (x : ℝ) (hx : 0 ≤ x) : H3 x ≤ 2 := by
  have hm : MonotoneOn (fun y => -H3 y) (Icc 0 x) :=
    monotone_from_deriv (fun y => (H3_deriv y).neg)
      (fun y _ => by
        have h := mul_nonneg (sq_nonneg y) (Real.exp_nonneg (-y))
        linarith only [h])
  have h := hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simpa [H3] using h

def M (a : ℕ) (t : ℝ) : ℝ := t^a*Real.exp (-t)

/-- Tangent at t, with the exact weighted mass of the interval
[3t/5,6t/5]. The positive cubic slack is retained. -/
theorem step_two (t : ℝ) (ht : 0 ≤ t) :
    (27/50:ℝ)*M 2 t ≤ H2 (3*t/5)-H2 (3*(2*t)/5) := by
  let f := fun x => -H2 x-Real.exp (-t)*P2 t x
  have hd (x : ℝ) : HasDerivAt f
      (x*(Real.exp (-x)-Real.exp (-t)*(1+t-x))) x := by
    apply (((H2_deriv x).neg).sub ((P2_deriv t x).const_mul (Real.exp (-t)))).congr_deriv
    ring
  have hm : MonotoneOn f (Icc (3*t/5) (6*t/5)) :=
    monotone_from_deriv hd (fun x hx =>
      mul_nonneg (by linarith [hx.1]) (sub_nonneg.mpr (tangent_exp t x)))
  have hab : 3*t/5 ≤ 6*t/5 := by linarith
  have h := hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  change -H2 (3*t/5)-Real.exp (-t)*P2 t (3*t/5) ≤
    -H2 (6*t/5)-Real.exp (-t)*P2 t (6*t/5) at h
  have hp : P2 t (6*t/5)-P2 t (3*t/5) =
      (27/50:ℝ)*t^2+(9/250:ℝ)*t^3 := by unfold P2; ring
  have hh : (27/50:ℝ)*t^2 ≤ P2 t (6*t/5)-P2 t (3*t/5) := by
    rw [hp]
    have h3 : 0 ≤ (9/250:ℝ)*t^3 := by positivity
    linarith only [h3]
  have hp' := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg (-t))
  rw [show 3*(2*t)/5=6*t/5 by ring]
  unfold M
  nlinarith only [h,hp']

/-- The analogous fourth-moment telescope uses quadratic weights. -/
theorem step_three (t : ℝ) (ht : 0 ≤ t) :
    (63/125:ℝ)*M 3 t ≤ H3 (3*t/5)-H3 (3*(2*t)/5) := by
  let f := fun x => -H3 x-Real.exp (-t)*P3 t x
  have hd (x : ℝ) : HasDerivAt f
      (x^2*(Real.exp (-x)-Real.exp (-t)*(1+t-x))) x := by
    apply (((H3_deriv x).neg).sub ((P3_deriv t x).const_mul (Real.exp (-t)))).congr_deriv
    ring
  have hm : MonotoneOn f (Icc (3*t/5) (6*t/5)) :=
    monotone_from_deriv hd (fun x _ =>
      mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (tangent_exp t x)))
  have hab : 3*t/5 ≤ 6*t/5 := by linarith
  have h := hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  change -H3 (3*t/5)-Real.exp (-t)*P3 t (3*t/5) ≤
    -H3 (6*t/5)-Real.exp (-t)*P3 t (6*t/5) at h
  have hp : P3 t (6*t/5)-P3 t (3*t/5) =
      (63/125:ℝ)*t^3+(9/500:ℝ)*t^4 := by unfold P3; ring
  have hh : (63/125:ℝ)*t^3 ≤ P3 t (6*t/5)-P3 t (3*t/5) := by
    rw [hp]
    have h4 : 0 ≤ (9/500:ℝ)*t^4 := by positivity
    linarith only [h4]
  have hp' := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg (-t))
  rw [show 3*(2*t)/5=6*t/5 by ring]
  unfold M
  nlinarith only [h,hp']

theorem dyadic_telescope (a d : ℕ) (t C : ℝ) (ht : 0 ≤ t)
    (H : ℝ → ℝ)
    (hstep : ∀ x ≥ 0, C*M a x ≤ H (3*x/5)-H (3*(2*x)/5)) :
    C*(∑ i ∈ range d, M a (t*w i)) ≤ H (3*t/5)-H (3*(t*w d)/5) := by
  induction d with
  | zero => simp [w,W]
  | succ d ih =>
    rw [sum_range_succ,mul_add,w_succ]
    have h := hstep (t*w d) (mul_nonneg ht (w_pos d).le)
    rw [show 2*(t*w d)=t*(2*w d) by ring] at h
    linarith only [ih,h]

theorem dyadic_two (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    (∑ i ∈ range d, M 2 (t*w i)) ≤ 50/27 := by
  have h := dyadic_telescope 2 d t (27/50) ht H2 step_two
  have h0 := H2_le_one (3*t/5) (by positivity)
  have hn : 0 ≤ H2 (3*(t*w d)/5) := by
    unfold H2
    have := w_pos d
    positivity
  linarith only [h,h0,hn]

theorem dyadic_three (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    (∑ i ∈ range d, M 3 (t*w i)) ≤ 250/63 := by
  have h := dyadic_telescope 3 d t (63/125) ht H3 step_three
  have h0 := H3_le_two (3*t/5) (by positivity)
  have hn : 0 ≤ H3 (3*(t*w d)/5) := by
    unfold H3
    have := w_pos d
    positivity
  linarith only [h,h0,hn]

def f (a : ℕ) (z : ℝ) (i : ℕ) : ℝ := w i^a*Z z i
def D (a : ℕ) (z : ℝ) (d : ℕ) : ℝ := ∑ i ∈ range d, f a z i

lemma f_nn (a : ℕ) (z : ℝ) (hz : 0 ≤ z) (i : ℕ) : 0 ≤ f a z i := by
  unfold f Z
  have := w_pos i
  positivity

lemma exp_pow (x : ℝ) (n : ℕ) : Real.exp x^n = Real.exp ((n:ℝ)*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

lemma decay_scale (a d : ℕ) (l : ℝ) :
    l^a*D a (Real.exp (-l)) d = ∑ i ∈ range d, M a (l*w i) := by
  unfold D
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold f M Z
  rw [exp_pow, mul_pow, show (W i:ℝ)*(-l)= -(l*w i) by unfold w; ring]
  ring

lemma Z_le_one (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (i : ℕ) : Z z i ≤ 1 := by
  unfold Z
  generalize W i = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih hz).trans (by simpa using hz1)

lemma Z_tail (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (i : ℕ) :
    Z z (i+2) ≤ z^4 := by
  induction i with
  | zero => norm_num [Z,W]
  | succ i ih =>
    rw [show i+1+2=(i+2)+1 by omega,Z_succ]
    have h0 : 0 ≤ Z z (i+2) := by unfold Z; positivity
    have h1 := Z_le_one z hz hz1 (i+2)
    exact (show (Z z (i+2))^2 ≤ Z z (i+2) by
      nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]).trans ih

lemma f_step (a : ℕ) (z : ℝ) (i : ℕ) :
    f a z (i+1) = ((2:ℝ)^a*Z z i)*f a z i := by
  unfold f
  rw [w_succ,Z_succ,mul_pow]
  ring

lemma geom_tail (g : ℕ → ℝ) (c : ℝ)
    (h0 : ∀ i, 0 ≤ g i) (hs : ∀ i, g (i+1) ≤ c*g i) (d : ℕ) :
    (1-c)*(∑ i ∈ range d, g i) ≤ g 0 := by
  have h (n : ℕ) : (1-c)*(∑ i ∈ range n, g i) ≤ g 0-g n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add]
      linarith only [ih,hs n]
  exact (h d).trans (sub_le_self _ (h0 d))

lemma split_two (g : ℕ → ℝ) (d : ℕ) :
    (∑ i ∈ range (d+2), g i) = g 0+g 1+∑ i ∈ range d, g (i+2) := by
  induction d with
  | zero => norm_num [sum_range_succ]
  | succ d ih =>
    rw [show d+1+2=(d+2)+1 by omega,sum_range_succ,ih]
    rw [sum_range_succ]
    ring

lemma D_mono (a : ℕ) (z : ℝ) (hz : 0 ≤ z) {d e : ℕ} (h : d ≤ e) :
    D a z d ≤ D a z e := by
  unfold D
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => f_nn a z hz i)

theorem large_two (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 3/8) (d : ℕ) :
    D 2 z d ≤ (7/2)*z := by
  have hstep (i : ℕ) : f 2 z (i+1+2) ≤ (1/9)*f 2 z (i+2) := by
    rw [show i+1+2=(i+2)+1 by omega,f_step]
    have h := Z_tail z hz (by linarith) i
    have hp := pow_le_pow_left₀ hz hz1 4
    apply mul_le_mul_of_nonneg_right _ (f_nn 2 z hz _)
    norm_num
    linarith only [h,hp]
  have ht := geom_tail (fun i => f 2 z (i+2)) (1/9)
    (fun i => f_nn 2 z hz _) hstep d
  have hsum : (∑ i ∈ range d, f 2 z (i+2)) ≤ 18*z^4 := by
    change (1-(1/9:ℝ))*(∑ i ∈ range d, f 2 z (i+2)) ≤ f 2 z 2 at ht
    have he : f 2 z 2 = 16*z^4 := by norm_num [f,w,W,Z]
    rw [he] at ht
    linarith only [ht]
  have hd := D_mono 2 z hz (show d ≤ d+2 by omega)
  have hbig : D 2 z (d+2) ≤ (7/2)*z := by
    unfold D
    rw [split_two]
    have h0 : f 2 z 0=z := by norm_num [f,w,W,Z]
    have h1 : f 2 z 1=4*z^2 := by norm_num [f,w,W,Z]
    rw [h0,h1]
    have hsq : z^2 ≤ (3/8)*z := by nlinarith only [mul_nonneg hz (sub_nonneg.mpr hz1)]
    have hz3 : z^3 ≤ (3/8:ℝ)^3 := pow_le_pow_left₀ hz hz1 3
    have h4 := mul_le_mul_of_nonneg_right hz3 hz
    -- The exact polynomial payment is uniform, including z=0.
    nlinarith only [hsum,hsq,h4]
  exact hd.trans hbig

theorem large_three (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 3/8) (d : ℕ) :
    D 3 z d ≤ 9*z := by
  have hstep (i : ℕ) : f 3 z (i+1+2) ≤ (1/5)*f 3 z (i+2) := by
    rw [show i+1+2=(i+2)+1 by omega,f_step]
    have h := Z_tail z hz (by linarith) i
    have hp := pow_le_pow_left₀ hz hz1 4
    apply mul_le_mul_of_nonneg_right _ (f_nn 3 z hz _)
    norm_num
    linarith only [h,hp]
  have ht := geom_tail (fun i => f 3 z (i+2)) (1/5)
    (fun i => f_nn 3 z hz _) hstep d
  have hsum : (∑ i ∈ range d, f 3 z (i+2)) ≤ 80*z^4 := by
    change (1-(1/5:ℝ))*(∑ i ∈ range d, f 3 z (i+2)) ≤ f 3 z 2 at ht
    have he : f 3 z 2 = 64*z^4 := by norm_num [f,w,W,Z]
    rw [he] at ht
    linarith only [ht]
  have hd := D_mono 3 z hz (show d ≤ d+2 by omega)
  have hbig : D 3 z (d+2) ≤ 9*z := by
    unfold D
    rw [split_two]
    have h0 : f 3 z 0=z := by norm_num [f,w,W,Z]
    have h1 : f 3 z 1=8*z^2 := by norm_num [f,w,W,Z]
    rw [h0,h1]
    have hsq : z^2 ≤ (3/8)*z := by nlinarith only [mul_nonneg hz (sub_nonneg.mpr hz1)]
    have hz3 : z^3 ≤ (3/8:ℝ)^3 := pow_le_pow_left₀ hz hz1 3
    have h4 := mul_le_mul_of_nonneg_right hz3 hz
    nlinarith only [hsum,hsq,h4]
  exact hd.trans hbig

def prob (z : ℝ) : ℝ := z/(1+z)

lemma prob_nn (z : ℝ) (hz : 0 ≤ z) : 0 ≤ prob z := by
  unfold prob
  positivity

lemma prob_le (z : ℝ) (hz : 0 ≤ z) : prob z ≤ z := by
  unfold prob
  apply (div_le_iff₀ (by positivity : 0 < 1+z)).2
  nlinarith only [sq_nonneg z]

def singles (m q i lag : ℕ) : ℕ := 2*(m/W i-lag)-(if i=0 then q else 0)

/-- The weighted sum over precisely the source path's original and merged
Bernoulli factors, with the optional deletion of root unit factors. -/
def pathMoment (m d q r : ℕ) (z : ℝ) (lag : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range d, ((singles m q i (lag i):ℝ)*prob (Z z i)*w i^r +
    (lag i:ℝ)*prob (Z z (i+1))*w (i+1)^r)

/-- Sum of a repeated actual Bernoulli moment, with its exact integer
multiplicity, not a bound in terms of a supplied moment. -/
lemma replicate_moment (n r : ℕ) (p u : ℝ) :
    ((List.replicate n (p,u)).map (fun b : ℝ × ℝ => b.1*b.2^r)).sum =
      (n:ℝ)*p*u^r := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.cast_succ]
    ring

/-- Direct identity for the same original/merged bit list as the
retained Fourier construction, with root deletions at i=0. -/
theorem literal_list_moment (m d q r : ℕ) (z : ℝ) (lag : ℕ → ℕ) :
    (((List.range d).flatMap (fun i =>
      List.replicate (singles m q i (lag i)) (prob (Z z i),w i) ++
      List.replicate (lag i) (prob (Z z (i+1)),w (i+1)))).map
        (fun b : ℝ × ℝ => b.1*b.2^r)).sum =
      pathMoment m d q r z lag := by
  induction d with
  | zero => simp [pathMoment]
  | succ d ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.sum_append,ih]
    simp [pathMoment,sum_range_succ,List.map_append,List.sum_append,replicate_moment]
    ring

lemma cap_payment (m i : ℕ) : ((m/W i:ℕ):ℝ)*w i ≤ (m:ℝ) := by
  have h := Nat.div_mul_le_self m (W i)
  unfold w
  exact_mod_cast h

lemma weighted_payment (a n m i : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hn : (n:ℝ)*w i ≤ 2*(m:ℝ)) :
    (n:ℝ)*prob (Z z i)*w i^(a+1) ≤ 2*(m:ℝ)*f a z i := by
  have hZ : 0 ≤ Z z i := by unfold Z; positivity
  have hw := w_pos i
  have h := mul_le_mul hn (prob_le (Z z i) hZ)
    (prob_nn (Z z i) hZ) (by positivity : 0 ≤ 2*(m:ℝ))
  unfold f
  rw [pow_succ]
  calc
    _ = ((n:ℝ)*w i*prob (Z z i))*w i^a := by ring
    _ ≤ (2*(m:ℝ)*Z z i)*w i^a := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem literal_moment_bound (m d q a : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (lag : ℕ → ℕ) (hl : ∀ i < d, lag i ≤ m/W i) :
    pathMoment m d q (a+1) z lag ≤ 4*(m:ℝ)*D a z (d+1) := by
  have hterm (i : ℕ) (hi : i ∈ range d) :
      (singles m q i (lag i):ℝ)*prob (Z z i)*w i^(a+1) +
      (lag i:ℝ)*prob (Z z (i+1))*w (i+1)^(a+1) ≤
      2*(m:ℝ)*f a z i+2*(m:ℝ)*f a z (i+1) := by
    have hc := cap_payment m i
    have hsingle : singles m q i (lag i) ≤ 2*(m/W i) := by
      unfold singles
      omega
    have hsingle' : (singles m q i (lag i):ℝ) ≤ 2*((m/W i:ℕ):ℝ) := by
      exact_mod_cast hsingle
    have hs := mul_le_mul_of_nonneg_right hsingle' (w_pos i).le
    have hs' : (singles m q i (lag i):ℝ)*w i ≤ 2*(m:ℝ) := by linarith only [hs,hc]
    have hl' : (lag i:ℝ) ≤ ((m/W i:ℕ):ℝ) := by exact_mod_cast hl i (mem_range.mp hi)
    have hm := mul_le_mul_of_nonneg_right hl' (w_pos i).le
    have hm' : (lag i:ℝ)*w (i+1) ≤ 2*(m:ℝ) := by
      rw [w_succ]
      linarith only [hm,hc]
    exact add_le_add (weighted_payment a _ m i z hz hs')
      (weighted_payment a _ m (i+1) z hz hm')
  have h := sum_le_sum hterm
  change pathMoment m d q (a+1) z lag ≤ _ at h
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have hfirst := D_mono a z hz (show d ≤ d+1 by omega)
  have hsecond : (∑ i ∈ range d, f a z (i+1)) ≤ D a z (d+1) := by
    unfold D
    rw [sum_range_succ']
    linarith only [f_nn a z hz 0]
  change (∑ i ∈ range d, f a z i) ≤ D a z (d+1) at hfirst
  have h1 := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2*(m:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsecond (show 0 ≤ 2*(m:ℝ) by positivity)
  linarith only [h,h1,h2]

theorem literal_large (m d q : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 3/8)
    (lag : ℕ → ℕ) (hl : ∀ i < d, lag i ≤ m/W i) :
    pathMoment m d q 3 z lag ≤ 14*(m:ℝ)*z ∧
    pathMoment m d q 4 z lag ≤ 36*(m:ℝ)*z := by
  have h3 := literal_moment_bound m d q 2 z hz lag hl
  have h4 := literal_moment_bound m d q 3 z hz lag hl
  have h2 := mul_le_mul_of_nonneg_left (large_two z hz hz1 (d+1))
    (show 0 ≤ 4*(m:ℝ) by positivity)
  have h3' := mul_le_mul_of_nonneg_left (large_three z hz hz1 (d+1))
    (show 0 ≤ 4*(m:ℝ) by positivity)
  exact ⟨by linarith only [h3,h2],by linarith only [h4,h3']⟩

theorem literal_small (m d q : ℕ) (l : ℝ) (hl : 0 < l)
    (lag : ℕ → ℕ) (hcap : ∀ i < d, lag i ≤ m/W i) :
    pathMoment m d q 3 (Real.exp (-l)) lag ≤ (200/27)*(m:ℝ)/l^2 ∧
    pathMoment m d q 4 (Real.exp (-l)) lag ≤ (1000/63)*(m:ℝ)/l^3 := by
  have h3 := literal_moment_bound m d q 2 (Real.exp (-l)) (Real.exp_nonneg _) lag hcap
  have h4 := literal_moment_bound m d q 3 (Real.exp (-l)) (Real.exp_nonneg _) lag hcap
  have h2 := dyadic_two l hl.le (d+1)
  have h3' := dyadic_three l hl.le (d+1)
  rw [← decay_scale] at h2 h3'
  have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(m:ℝ) by positivity)
  have h3'' := mul_le_mul_of_nonneg_left h3' (show 0 ≤ 4*(m:ℝ) by positivity)
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < l^2)).2
    have hh := mul_le_mul_of_nonneg_right h3 (sq_nonneg l)
    nlinarith only [hh,h2']
  · apply (le_div_iff₀ (by positivity : 0 < l^3)).2
    have hh := mul_le_mul_of_nonneg_right h4 (show 0 ≤ l^3 by positivity)
    nlinarith only [hh,h3'']

theorem moment_nonneg (m d q r : ℕ) (z : ℝ) (hz : 0 ≤ z) (lag : ℕ → ℕ) :
    0 ≤ pathMoment m d q r z lag := by
  unfold pathMoment
  apply sum_nonneg
  intro i _
  have hZ (j : ℕ) : 0 ≤ Z z j := by unfold Z; positivity
  have hp (j : ℕ) := prob_nn (Z z j) (hZ j)
  have hw (j : ℕ) := (w_pos j).le
  exact add_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp i)) (pow_nonneg (hw i) r))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp (i+1))) (pow_nonneg (hw (i+1)) r))

/-- Squared form of the normalized third and fourth moment budgets (J).
The reference variance lower bound is the only remaining analytic input;
the moments here are actual path sums, not hypotheses. -/
theorem literal_small_normalized (m d q : ℕ) (l V : ℝ) (hl : 0 < l)
    (hV : (m:ℝ)/(2*l) ≤ V)
    (lag : ℕ → ℕ) (hcap : ∀ i < d, lag i ≤ m/W i) :
    (m:ℝ)*l*(pathMoment m d q 3 (Real.exp (-l)) lag)^2 ≤ 576*V^3 ∧
    (m:ℝ)*l*pathMoment m d q 4 (Real.exp (-l)) lag ≤ 72*V^2 := by
  let B3 := pathMoment m d q 3 (Real.exp (-l)) lag
  let B4 := pathMoment m d q 4 (Real.exp (-l)) lag
  let A : ℝ := (m:ℝ)/(2*l)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB3 : 0 ≤ B3 := moment_nonneg _ _ _ _ _ (Real.exp_nonneg _) _
  have hs := literal_small m d q l hl lag hcap
  change B3 ≤ (200/27)*(m:ℝ)/l^2 ∧ B4 ≤ (1000/63)*(m:ℝ)/l^3 at hs
  have hm : 0 ≤ (m:ℝ)*l := by positivity
  have h3sq := pow_le_pow_left₀ hB3 hs.1 2
  have hv3 := pow_le_pow_left₀ hA hV 3
  have hv2 := pow_le_pow_left₀ hA hV 2
  change (m:ℝ)*l*B3^2 ≤ 576*V^3 ∧ (m:ℝ)*l*B4 ≤ 72*V^2
  constructor
  · calc
      _ ≤ (m:ℝ)*l*((200/27)*(m:ℝ)/l^2)^2 := mul_le_mul_of_nonneg_left h3sq hm
      _ ≤ 576*A^3 := by
        dsimp [A]
        have h : 0 ≤ (m:ℝ)^3/l^3 := by positivity
        have he : (m:ℝ)*l*((200/27)*(m:ℝ)/l^2)^2 =
            (40000/729)*((m:ℝ)^3/l^3) := by field_simp [ne_of_gt hl]; ring
        rw [he]
        have he' : 576*((m:ℝ)/(2*l))^3 = 72*((m:ℝ)^3/l^3) := by
          field_simp [ne_of_gt hl]; ring
        rw [he']
        linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_left hv3 (by norm_num)
  · calc
      _ ≤ (m:ℝ)*l*((1000/63)*(m:ℝ)/l^3) := mul_le_mul_of_nonneg_left hs.2 hm
      _ ≤ 72*A^2 := by
        dsimp [A]
        have h : 0 ≤ (m:ℝ)^2/l^2 := by positivity
        have he : (m:ℝ)*l*((1000/63)*(m:ℝ)/l^3) =
            (1000/63)*((m:ℝ)^2/l^2) := by field_simp [ne_of_gt hl]
        rw [he]
        have he' : 72*((m:ℝ)/(2*l))^2 = 18*((m:ℝ)^2/l^2) := by
          field_simp [ne_of_gt hl]; ring
        rw [he']
        linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_left hv2 (by norm_num)

theorem literal_large_normalized (m d q : ℕ) (z V : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 3/8) (hV : (m:ℝ)*z ≤ V)
    (lag : ℕ → ℕ) (hcap : ∀ i < d, lag i ≤ m/W i) :
    (m:ℝ)*z*(pathMoment m d q 3 z lag)^2 ≤ 576*V^3 ∧
    (m:ℝ)*z*pathMoment m d q 4 z lag ≤ 72*V^2 := by
  let B3 := pathMoment m d q 3 z lag
  let B4 := pathMoment m d q 4 z lag
  let N : ℝ := (m:ℝ)*z
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hB : 0 ≤ B3 := moment_nonneg _ _ _ _ _ hz _
  have hs := literal_large m d q z hz hz1 lag hcap
  have h3 : B3 ≤ 14*N := by dsimp [B3,N]; linarith only [hs.1]
  have h4 : B4 ≤ 36*N := by dsimp [B4,N]; linarith only [hs.2]
  have hsq := pow_le_pow_left₀ hB h3 2
  have hv3 := pow_le_pow_left₀ hN hV 3
  have hv2 := pow_le_pow_left₀ hN hV 2
  change N*B3^2 ≤ 576*V^3 ∧ N*B4 ≤ 72*V^2
  constructor
  · have h := mul_le_mul_of_nonneg_left hsq hN
    have hN3 : 0 ≤ N^3 := by positivity
    nlinarith only [h,hv3,hN3]
  · have h := mul_le_mul_of_nonneg_left h4 hN
    nlinarith only [h,hv2,sq_nonneg N]

end
end Swarm.BBFM7.DyadicMoment

#print axioms Swarm.BBFM7.DyadicMoment.literal_small_normalized
#print axioms Swarm.BBFM7.DyadicMoment.literal_large_normalized
