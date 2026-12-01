import Swarm.Contributions.BBFM7SourceTaylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! A derivative-free dyadic exponential telescope, followed by a
unimodal group-max payment. This avoids charging both alternatives
at each binary group and makes the actual small-tilt Taylor budgets
independent of depth and lag law. -/

namespace Swarm.BBFM7.RetainedFourier.SourceTaylor
open Finset
open Swarm.BBFM7.RetainedFourier
open Swarm.BBFM7.RetainedFourier.GoodPath
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private def P (u : ℝ) : ℝ := 1+u+u^2/2+u^3/6
private def H2 (u : ℝ) : ℝ := (1+u)*Real.exp (-u)
private def H3 (u : ℝ) : ℝ := (2+2*u+u^2)*Real.exp (-u)

private lemma P_le_exp (u : ℝ) (hu : 0 ≤ u) : P u ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  norm_num [Finset.sum_range_succ] at h
  unfold P
  linarith only [h]

private lemma P_pos (u : ℝ) (hu : 0 ≤ u) : 0 < P u := by
  unfold P
  positivity

private lemma exp_gap (u a b c : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b ≤ (a*P (2*u)-c)*P u) :
    c ≤ a*Real.exp (2*u)-b*Real.exp (-u) := by
  have hd : 0 ≤ a*P (2*u)-c := by
    by_contra! hn
    have hh := mul_neg_of_neg_of_pos hn (P_pos u hu)
    linarith only [hh,h,hb]
  have h1 := h.trans (mul_le_mul_of_nonneg_left (P_le_exp u hu) hd)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-u))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_left
    (P_le_exp (2*u) (by positivity)) ha
  linarith only [h2,h3]

/-- The rational polynomial identity replaces the previous derivative
step and retains exactly the coefficient 27/50. -/
private lemma gap_two (u : ℝ) (hu : 0 ≤ u) :
    (27/2:ℝ)*u^2 ≤
      (1+3*u)*Real.exp (2*u)-(1+6*u)*Real.exp (-u) := by
  apply exp_gap u (1+3*u) (1+6*u) ((27/2:ℝ)*u^2) hu (by positivity) (by positivity)
  have h : 0 ≤ 36*(((1+3*u)*P (2*u)-(27/2:ℝ)*u^2)*P u-(1+6*u)) := by
    calc
      0 ≤ 162*u^3+339*u^4+243*u^5+116*u^6+24*u^7 := by positivity
      _ = _ := by unfold P; ring
  linarith only [h]

private lemma gap_three (u : ℝ) (hu : 0 ≤ u) :
    63*u^3 ≤
      (2+6*u+9*u^2)*Real.exp (2*u)-(2+12*u+36*u^2)*Real.exp (-u) := by
  apply exp_gap u (2+6*u+9*u^2) (2+12*u+36*u^2) (63*u^3)
    hu (by positivity) (by positivity)
  have h : 0 ≤ 36*(((2+6*u+9*u^2)*P (2*u)-63*u^3)*P u-(2+12*u+36*u^2)) := by
    calc
      0 ≤ 354*u^4+972*u^5+718*u^6+372*u^7+72*u^8 := by positivity
      _ = _ := by unfold P; ring
  linarith only [h]

private lemma step_two (t : ℝ) (ht : 0 ≤ t) :
    (27/50:ℝ)*(t^2*Real.exp (-t)) ≤ H2 (3*t/5)-H2 (3*(2*t)/5) := by
  let u := t/5
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hh := mul_le_mul_of_nonneg_right (gap_two u hu) (Real.exp_nonneg (-5*u))
  have hr : ((1+3*u)*Real.exp (2*u)-(1+6*u)*Real.exp (-u))*Real.exp (-5*u) =
      H2 (3*u)-H2 (6*u) := by
    unfold H2
    rw [sub_mul, mul_assoc, ← Real.exp_add, show 2*u+ -5*u = -(3*u) by ring,
      mul_assoc, ← Real.exp_add, show -u+ -5*u = -(6*u) by ring]
  rw [hr] at hh
  have he : (27/2:ℝ)*u^2*Real.exp (-5*u) =
      (27/50:ℝ)*(t^2*Real.exp (-t)) := by
    rw [show -5*u = -t by dsimp [u]; ring]
    dsimp [u]
    ring
  rw [he, show 3*u=3*t/5 by dsimp [u]; ring,
    show 6*u=3*(2*t)/5 by dsimp [u]; ring] at hh
  exact hh

private lemma step_three (t : ℝ) (ht : 0 ≤ t) :
    (63/125:ℝ)*(t^3*Real.exp (-t)) ≤ H3 (3*t/5)-H3 (3*(2*t)/5) := by
  let u := t/5
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hh := mul_le_mul_of_nonneg_right (gap_three u hu) (Real.exp_nonneg (-5*u))
  have hr : ((2+6*u+9*u^2)*Real.exp (2*u)-(2+12*u+36*u^2)*Real.exp (-u))*
      Real.exp (-5*u) = H3 (3*u)-H3 (6*u) := by
    unfold H3
    rw [sub_mul, mul_assoc, ← Real.exp_add, show 2*u+ -5*u = -(3*u) by ring,
      mul_assoc, ← Real.exp_add, show -u+ -5*u = -(6*u) by ring]
    ring
  rw [hr] at hh
  have he : 63*u^3*Real.exp (-5*u) =
      (63/125:ℝ)*(t^3*Real.exp (-t)) := by
    rw [show -5*u = -t by dsimp [u]; ring]
    dsimp [u]
    ring
  rw [he, show 3*u=3*t/5 by dsimp [u]; ring,
    show 6*u=3*(2*t)/5 by dsimp [u]; ring] at hh
  exact hh

private lemma H2_le_one (x : ℝ) : H2 x ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_nonneg (-x))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  unfold H2
  linarith only [h]

private lemma H3_le_two (x : ℝ) (hx : 0 ≤ x) : H3 x ≤ 2 := by
  have h := mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hx)
    (Real.exp_nonneg (-x))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  unfold H3
  linarith only [h]

def scaled (a : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  (t*(2:ℝ)^i)^a*Real.exp (-(t*(2:ℝ)^i))

private lemma scaled_nn (a : ℕ) (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    0 ≤ scaled a t i := by unfold scaled; positivity

private theorem telescope (a d : ℕ) (t C : ℝ) (ht : 0 ≤ t) (H : ℝ → ℝ)
    (hstep : ∀ x ≥ 0, C*(x^a*Real.exp (-x)) ≤ H x-H (2*x)) :
    C*(∑ i ∈ range d, scaled a t i) ≤ H t-H (t*(2:ℝ)^d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,mul_add,pow_succ]
    have h := hstep (t*(2:ℝ)^d) (by positivity)
    change C*scaled a t d ≤ H (t*(2:ℝ)^d)-H (2*(t*(2:ℝ)^d)) at h
    rw [show t*((2:ℝ)^d*2)=2*(t*(2:ℝ)^d) by ring]
    linarith only [ih,h]

theorem sum_scaled_two (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    (∑ i ∈ range d, scaled 2 t i) ≤ 50/27 := by
  have h := telescope 2 d t (27/50) ht (fun x => H2 (3*x/5)) step_two
  have h0 := H2_le_one (3*t/5)
  have h1 : 0 ≤ H2 (3*(t*(2:ℝ)^d)/5) := by unfold H2; positivity
  linarith only [h,h0,h1]

theorem sum_scaled_three (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    (∑ i ∈ range d, scaled 3 t i) ≤ 250/63 := by
  have h := telescope 3 d t (63/125) ht (fun x => H3 (3*x/5)) step_three
  have h0 := H3_le_two (3*t/5) (by positivity)
  have h1 : 0 ≤ H3 (3*(t*(2:ℝ)^d)/5) := by unfold H3; positivity
  linarith only [h,h0,h1]

private lemma exp_pow' (x : ℝ) (n : ℕ) : (Real.exp x)^n = Real.exp ((n:ℝ)*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

private lemma peak_two (x : ℝ) (hx : 0 ≤ x) :
    x^2*Real.exp (-x) ≤ 4/7 := by
  have h : x/2 ≤ Real.exp (x/2-1) := by linarith [Real.add_one_le_exp (x/2-1)]
  have hs := pow_le_pow_left₀ (show 0 ≤ x/2 by positivity) h 2
  rw [exp_pow'] at hs
  have hp := mul_le_mul_of_nonneg_right hs (Real.exp_nonneg (-x))
  rw [← Real.exp_add, show ((2:ℕ):ℝ)*(x/2-1)+ -x = -2 by norm_num; ring] at hp
  have h7 := Real.sum_le_exp_of_nonneg (show 0 ≤ (2:ℝ) by norm_num) 5
  norm_num [Finset.sum_range_succ] at h7
  have h7' := mul_le_mul_of_nonneg_right h7 (Real.exp_nonneg (-2))
  rw [← Real.exp_add, show (2:ℝ)+ -2=0 by norm_num, Real.exp_zero] at h7'
  nlinarith only [hp,h7']

private lemma peak_three (x : ℝ) (hx : 0 ≤ x) :
    x^3*Real.exp (-x) ≤ 7/5 := by
  have h : x/3 ≤ Real.exp (x/3-1) := by linarith [Real.add_one_le_exp (x/3-1)]
  have hs := pow_le_pow_left₀ (show 0 ≤ x/3 by positivity) h 3
  rw [exp_pow'] at hs
  have hp := mul_le_mul_of_nonneg_right hs (Real.exp_nonneg (-x))
  rw [← Real.exp_add, show ((3:ℕ):ℝ)*(x/3-1)+ -x = -3 by norm_num; ring] at hp
  have h19 := Real.sum_le_exp_of_nonneg (show 0 ≤ (3:ℝ) by norm_num) 7
  norm_num [Finset.sum_range_succ] at h19
  have h19' : (135/7:ℝ) ≤ Real.exp 3 := by linarith only [h19]
  have hh := mul_le_mul_of_nonneg_right h19' (Real.exp_nonneg (-3))
  rw [← Real.exp_add, show (3:ℝ)+ -3=0 by norm_num, Real.exp_zero] at hh
  nlinarith only [hp,hh]

/-- Positive increments of a finite unimodal sequence telescope before
its peak and vanish thereafter. No summability or infinite limit. -/
private lemma rises_eq (f : ℕ → ℝ) (d : ℕ)
    (h : ∀ i < d, f i ≤ f (i+1)) :
    (∑ i ∈ range d, max 0 (f (i+1)-f i)) = f d-f 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,ih (fun i hi => h i (by omega)),
      max_eq_right (sub_nonneg.mpr (h d (by omega)))]
    ring

private theorem rises_le (f rho : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ i, 0 ≤ f i) (hpeak : ∀ i, f i ≤ M)
    (hstep : ∀ i, f (i+1)=rho i*f i)
    (hanti : ∀ i j, i ≤ j → rho j ≤ rho i) (d : ℕ) :
    (∑ i ∈ range d, max 0 (f (i+1)-f i)) ≤ M := by
  induction d with
  | zero => simpa using hM
  | succ d ih =>
    by_cases h : rho d ≤ 1
    · have hd : f (d+1) ≤ f d := by
        rw [hstep]
        simpa using mul_le_mul_of_nonneg_right h (hf d)
      rw [sum_range_succ,max_eq_left (sub_nonpos.mpr hd),add_zero]
      exact ih
    · have hi : ∀ i < d+1, f i ≤ f (i+1) := by
        intro i hi
        rw [hstep]
        have hr : 1 ≤ rho i := (le_of_lt (lt_of_not_ge h)).trans
          (hanti i d (by omega))
        simpa using mul_le_mul_of_nonneg_right hr (hf i)
      rw [rises_eq f (d+1) hi]
      linarith only [hpeak (d+1),hf 0]

private lemma max_rise (x y : ℝ) : max x y = x+max 0 (y-x) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]

private theorem max_sum_le (f rho : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ i, 0 ≤ f i) (hpeak : ∀ i, f i ≤ M)
    (hstep : ∀ i, f (i+1)=rho i*f i)
    (hanti : ∀ i j, i ≤ j → rho j ≤ rho i) (d : ℕ) :
    (∑ i ∈ range d, max (f i) (f (i+1))) ≤ (∑ i ∈ range d, f i)+M := by
  calc
    _ = ∑ i ∈ range d, (f i+max 0 (f (i+1)-f i)) := by
      apply sum_congr rfl
      intro i _
      exact max_rise _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add_right (rises_le f rho M hM hf hpeak hstep hanti d) _

private def ratio (a : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  (2:ℝ)^a*Real.exp (-(t*(2:ℝ)^i))

private lemma scaled_step (a : ℕ) (t : ℝ) (i : ℕ) :
    scaled a t (i+1) = ratio a t i * scaled a t i := by
  unfold scaled ratio
  rw [pow_succ (2:ℝ) i, show t*((2:ℝ)^i*2)=2*(t*(2:ℝ)^i) by ring,
    mul_pow, show -(2*(t*(2:ℝ)^i))= -(t*(2:ℝ)^i)+ -(t*(2:ℝ)^i) by ring,
    Real.exp_add]
  ring

private lemma stride_mono (i j : ℕ) (h : i ≤ j) :
    (2:ℝ)^i ≤ (2:ℝ)^j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases h' : i=j+1
    · rw [h']
    · rw [pow_succ]
      have hi := ih (by omega)
      linarith only [hi,pow_nonneg (show 0 ≤ (2:ℝ) by norm_num) j]

private lemma ratio_anti (a : ℕ) (t : ℝ) (ht : 0 ≤ t) (i j : ℕ) (h : i ≤ j) :
    ratio a t j ≤ ratio a t i := by
  unfold ratio
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (stride_mono i j h) ht]

theorem max_scaled_two (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    (∑ i ∈ range d, max (scaled 2 t i) (scaled 2 t (i+1))) ≤ 458/189 := by
  have h := max_sum_le (scaled 2 t) (ratio 2 t) (4/7) (by norm_num)
    (scaled_nn 2 t ht)
    (fun i => peak_two (t*(2:ℝ)^i) (by positivity))
    (scaled_step 2 t) (ratio_anti 2 t ht) d
  linarith only [h,sum_scaled_two t ht d]

theorem max_scaled_three (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    (∑ i ∈ range d, max (scaled 3 t i) (scaled 3 t (i+1))) ≤ 1691/315 := by
  have h := max_sum_le (scaled 3 t) (ratio 3 t) (7/5) (by norm_num)
    (scaled_nn 3 t ht)
    (fun i => peak_three (t*(2:ℝ)^i) (by positivity))
    (scaled_step 3 t) (ratio_anti 3 t ht) d
  linarith only [h,sum_scaled_three t ht d]

private lemma probability_le (z : ℝ) (hz : 0 ≤ z) : probability z ≤ z := by
  unfold probability
  apply (div_le_iff₀ (by positivity : 0 < 1+z)).2
  nlinarith only [sq_nonneg z]

private lemma range_sum (f : ℕ → ℝ) (d : ℕ) :
    ((List.range d).map f).sum = ∑ i ∈ range d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]
    simp

private lemma scaled_single (f : ℝ × ℝ → ℝ) (a : ℕ) (t C : ℝ)
    (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hf : ∀ p w : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ w → f (p,w) ≤ C*p*w^(a+1))
    (i : ℕ) :
    t^a*f (probability ((Real.exp (-t))^(2^i:ℕ)),(2:ℝ)^i) ≤
      C*(2:ℝ)^i*scaled a t i := by
  let z := (Real.exp (-t))^(2^i:ℕ)
  let w := (2:ℝ)^i
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hp := probability_bounds z hz
  have h1 := hf (probability z) w hp.1 hp.2 hw
  have h2 : C*probability z*w^(a+1) ≤ C*z*w^(a+1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (probability_le z hz) hC)
      (pow_nonneg hw _)
  change t^a*f (probability z,w) ≤ _
  calc
    _ ≤ t^a*(C*z*w^(a+1)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg ht _)
    _ = _ := by
      unfold scaled
      dsimp [z,w]
      rw [exp_pow', show ((2^i:ℕ):ℝ)*(-t)= -(t*(2:ℝ)^i) by push_cast; ring,
        mul_pow,pow_succ]
      ring

/-- A concrete analytic upper bound for the exact group maximum
reference sum. It applies to any dominated nonnegative Taylor payoff,
not to an assumed moment of the path. -/
theorem scaled_reference_budget (f : ℝ × ℝ → ℝ) (a m d : ℕ) (t C : ℝ)
    (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hf : ∀ p w : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ w → f (p,w) ≤ C*p*w^(a+1)) :
    t^a*maxTotal f (dyadicLayers m d 0 (Real.exp (-t)) (fun _ => 0)) ≤
      2*C*(m:ℝ)*∑ i ∈ range (d+1), max (scaled a t i) (scaled a t (i+1)) := by
  unfold maxTotal dyadicLayers
  rw [List.map_map]
  simp only [Function.comp_apply,range_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  let w := (2:ℝ)^i
  let z := (Real.exp (-t))^(2^i:ℕ)
  let M := max (scaled a t i) (scaled a t (i+1))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hM : 0 ≤ M := (scaled_nn a t ht i).trans (le_max_left _ _)
  have hcap : ((m/2^i:ℕ):ℝ)*w ≤ (m:ℝ) := by
    dsimp [w]
    exact_mod_cast Nat.div_mul_le_self m (2^i)
  have h1 := scaled_single f a t C ht hC hf i
  have h2 := scaled_single f a t C ht hC hf (i+1)
  rw [show (Real.exp (-t))^(2^(i+1):ℕ) = z^2 by
    dsimp [z]; rw [pow_succ (2:ℕ),pow_mul],
    show (2:ℝ)^(i+1)=2*w by dsimp [w]; rw [pow_succ]; ring] at h2
  change t^a*f (probability z,w) ≤ C*w*scaled a t i at h1
  have hleft : t^a*(2*f (probability z,w)) ≤ 2*C*w*M := by
    have h := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2:ℝ) by norm_num)
    have hh := mul_le_mul_of_nonneg_left (le_max_left (scaled a t i) (scaled a t (i+1)))
      (show 0 ≤ 2*C*w by positivity)
    change _ ≤ 2*C*w*M at hh
    linarith only [h,hh]
  have hright : t^a*f (probability (z^2),2*w) ≤ 2*C*w*M := by
    have hh := mul_le_mul_of_nonneg_left (le_max_right (scaled a t i) (scaled a t (i+1)))
      (show 0 ≤ 2*C*w by positivity)
    change _ ≤ 2*C*w*M at hh
    linarith only [h2,hh]
  have hgroup : t^a*max (2*f (probability z,w)) (f (probability (z^2),2*w)) ≤ 2*C*w*M := by
    rcases le_total (2*f (probability z,w)) (f (probability (z^2),2*w)) with h|h
    · rw [max_eq_right h]; exact hright
    · rw [max_eq_left h]; exact hleft
  change t^a*(((m/2^i:ℕ):ℝ)*max (2*f (probability z,w))
    (f (probability (z^2),2*w))) ≤ 2*C*(m:ℝ)*M
  calc
    _ = ((m/2^i:ℕ):ℝ)*(t^a*max (2*f (probability z,w)) (f (probability (z^2),2*w))) := by ring
    _ ≤ ((m/2^i:ℕ):ℝ)*(2*C*w*M) :=
      mul_le_mul_of_nonneg_left hgroup (Nat.cast_nonneg _)
    _ = 2*C*(((m/2^i:ℕ):ℝ)*w)*M := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcap (by positivity)) hM

private lemma cubic_pay (theta p w : ℝ) (_hp : 0 ≤ p) (_hp1 : p ≤ 1) (hw : 0 ≤ w) :
    imagPay theta (p,w) ≤ (|theta|^3/6)*p*w^(2+1) := by
  change variance p*(1-2*variance p)*|w*theta|^3/6 ≤ _
  have hv : variance p*(1-2*variance p) ≤ p := by
    nlinarith only [variance_le_prob p,sq_nonneg (variance p)]
  rw [abs_mul,abs_of_nonneg hw,mul_pow]
  have h := mul_le_mul_of_nonneg_right hv (show 0 ≤ w^3*|theta|^3/6 by positivity)
  nlinarith only [h]

private lemma fourth_pay (theta p w : ℝ) (_hp : 0 ≤ p) (_hp1 : p ≤ 1) (_hw : 0 ≤ w) :
    realPay theta (p,w) ≤ (theta^4/24)*p*w^(3+1) := by
  change variance p*(w*theta)^4/24 ≤ _
  rw [mul_pow]
  have h := mul_le_mul_of_nonneg_right (variance_le_prob p)
    (show 0 ≤ w^4*theta^4/24 by positivity)
  nlinarith only [h]

/-- All-depth explicit Taylor bounds for the exact group-max budgets,
with the peak paid once instead of summing both alternatives.
These are scaled by powers of the tilt to avoid division at zero. -/
theorem small_tilt_costs (m d : ℕ) (t theta : ℝ) (ht : 0 ≤ t) :
    t^2*cubicBudget m d (Real.exp (-t)) theta ≤ (916/189:ℝ)*(m:ℝ)*(|theta|^3/6) ∧
    t^3*fourthBudget m d (Real.exp (-t)) theta ≤ (3382/315:ℝ)*(m:ℝ)*(theta^4/24) := by
  have h3 := scaled_reference_budget (fun a => (bernoulli a.1 (a.2*theta)).imagCost)
    2 m d t (|theta|^3/6) ht (by positivity) (cubic_pay theta)
  have h4 := scaled_reference_budget (fun a => (bernoulli a.1 (a.2*theta)).realCost)
    3 m d t (theta^4/24) ht (by positivity) (fourth_pay theta)
  have h3' := mul_le_mul_of_nonneg_left (max_scaled_two t ht (d+1))
    (show 0 ≤ 2*(|theta|^3/6)*(m:ℝ) by positivity)
  have h4' := mul_le_mul_of_nonneg_left (max_scaled_three t ht (d+1))
    (show 0 ≤ 2*(theta^4/24)*(m:ℝ) by positivity)
  unfold cubicBudget fourthBudget
  exact ⟨by linarith only [h3,h3'],by linarith only [h4,h4']⟩

/-- The same explicit constants for the actual sums of p times the
third and fourth stride powers on the very same factor list. -/
theorem small_tilt_moments (m d q : ℕ) (t : ℝ) (lag : ℕ → ℕ) (ht : 0 < t)
    (hl : ∀ i ≤ d, lag i ≤ m/2^i) (hq : q ≤ 2*(m-lag 0)) :
    let bs := pathBits (dyadicLayers m d q (Real.exp (-t)) lag)
    t^2*payoff (fun b => b.1*|b.2|^3) bs ≤ (916/189:ℝ)*(m:ℝ) ∧
    t^3*payoff (fun b => b.1*|b.2|^4) bs ≤ (3382/315:ℝ)*(m:ℝ) := by
  dsimp only
  let f3 : ℝ × ℝ → ℝ := fun b => b.1*|b.2|^3
  let f4 : ℝ × ℝ → ℝ := fun b => b.1*|b.2|^4
  have hz : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hok := dyadic_layers_ok m d q (Real.exp (-t)) lag (Real.exp_nonneg _) hz hl hq
  have h3 := path_payoff_max f3 _ hok (fun b hb _ => by dsimp [f3]; positivity)
  have h4 := path_payoff_max f4 _ hok (fun b hb _ => by dsimp [f4]; positivity)
  rw [maxTotal_independent f3 m d q 0 (Real.exp (-t)) lag (fun _ => 0)] at h3
  rw [maxTotal_independent f4 m d q 0 (Real.exp (-t)) lag (fun _ => 0)] at h4
  have h3' := scaled_reference_budget f3 2 m d t 1 ht.le (by norm_num)
    (fun p w hp hp1 hw => by simp [f3,abs_of_nonneg hw])
  have h4' := scaled_reference_budget f4 3 m d t 1 ht.le (by norm_num)
    (fun p w hp hp1 hw => by simp [f4,abs_of_nonneg hw])
  have h3'' := mul_le_mul_of_nonneg_left (max_scaled_two t ht.le (d+1))
    (show 0 ≤ 2*1*(m:ℝ) by positivity)
  have h4'' := mul_le_mul_of_nonneg_left (max_scaled_three t ht.le (d+1))
    (show 0 ≤ 2*1*(m:ℝ) by positivity)
  have hh3 := mul_le_mul_of_nonneg_left h3 (pow_nonneg ht.le 2)
  have hh4 := mul_le_mul_of_nonneg_left h4 (pow_nonneg ht.le 3)
  change t^2*payoff f3 _ ≤ _ ∧ t^3*payoff f4 _ ≤ _
  exact ⟨by linarith only [hh3,h3',h3''],by linarith only [hh4,h4',h4'']⟩

#print axioms sum_scaled_two
#print axioms sum_scaled_three
#print axioms max_scaled_two
#print axioms max_scaled_three
#print axioms small_tilt_costs
#print axioms small_tilt_moments

end
end Swarm.BBFM7.RetainedFourier.SourceTaylor
