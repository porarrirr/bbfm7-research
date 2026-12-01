import Swarm.Contributions.BBFM7JointLagMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Actual all-tilt lag MGF and aggregate retained-variance loss.
The normalized transition is the source block law, not an independent
geometric approximation. -/
open Finset
namespace Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss

noncomputable def prob (z : ℝ) : ℝ := z / (1+z)

lemma prob_pos (z : ℝ) (hz : 0 < z) : 0 < prob z := by
  unfold prob
  positivity

lemma prob_half (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) : prob z ≤ 1/2 := by
  unfold prob
  apply (div_le_iff₀ (show 0 < 1+z by linarith)).2
  linarith

lemma prob_square_le (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) :
    prob (z^2) ≤ prob z := by
  unfold prob
  apply (div_le_div_iff₀ (by positivity : 0 < 1+z^2)
    (by positivity : 0 < 1+z)).2
  nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hhi)]

lemma rho_prob (z : ℝ) (hz : 0 < z) :
    rho z = 1-2*prob z*(1-prob z) := by
  unfold rho prob
  field_simp [show 1+z ≠ 0 by positivity]
  ring

lemma exp_upper_recip (x : ℝ) (hx : x < 1) :
    Real.exp x ≤ 1/(1-x) := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [inv_mul_cancel₀ (Real.exp_ne_zero x)] at h'
  apply (le_div_iff₀ (by linarith : 0 < 1-x)).2
  nlinarith only [h']

lemma exp_nat_mul (t : ℝ) (i : ℕ) : Real.exp (t*(i:ℝ)) = Real.exp t ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,ih,pow_succ]

/-- A sharp finite geometric MGF estimate at the actual scaled tilt.
The factor 3/2 is uniform even as z approaches zero. -/
theorem excess_scaled_mgf (m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) :
    weighted (excessWeight m a b z) (fun i => Real.exp (prob z/2)^i) (a-b+1)
      ≤ (3/2)*weighted (excessWeight m a b z) (fun _ => 1) (a-b+1) := by
  let p := prob z
  let r := rho z
  let v := Real.exp (p/2)
  let A := weighted (excessWeight m a b z) (fun i => v^i) (a-b+1)
  let W := weighted (excessWeight m a b z) (fun _ => 1) (a-b+1)
  have hp : 0 < p := prob_pos z hz
  have hh : p ≤ 1/2 := prob_half z hz hhi
  have hr : r = 1-2*p*(1-p) := rho_prob z hz
  have hr0 : 0 ≤ r := rho_nonneg z
  have hr1 : r < 1 := rho_lt_one z hz
  have hv : 1 ≤ v := by
    dsimp [v]
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0 ≤ p/2 by linarith)
  have hw : 0 < W := normalizer_pos m a b ha z hz.le
  have hden : 0 < 1-p/2 := by linarith
  have hb : v*(1-p/2) ≤ 1 :=
    (le_div_iff₀ hden).mp (exp_upper_recip (p/2) (by linarith))
  have hsq : 0 ≤ 1/2-2*p^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1/2-p by linarith)
      (show 0 ≤ 1/2+p by linarith)]
  have hc : r ≤ ((1+2*r)/3)*(1-p/2) := by
    rw [hr]
    nlinarith only [mul_nonneg hp.le hsq]
  have hrv : r*v ≤ (1+2*r)/3 := by
    apply le_of_mul_le_mul_right _ hden
    nlinarith only [mul_le_mul_of_nonneg_left hb hr0,hc]
  have hD : 0 < 1-r*v := by linarith
  have hcoef : 1-r ≤ (3/2)*(1-r*v) := by linarith
  have hmgf : (1-r*v)*A ≤ (1-r)*W := actual_excess_mgf m a b ha z v hz hv
  change A ≤ (3/2)*W
  apply le_of_mul_le_mul_left _ hD
  nlinarith only [hmgf,mul_le_mul_of_nonneg_right hcoef hw.le]

theorem conditional_scaled_mgf (m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) :
    conditional m a b z (fun l => Real.exp (prob z*(l:ℝ)/2))
      ≤ (3/2)*Real.exp (prob z*((m-a:ℕ):ℝ)/2) := by
  let w := excessWeight m a b z
  let n := a-b+1
  let W := weighted w (fun _ => 1) n
  let C := Real.exp (prob z*((m-a:ℕ):ℝ)/2)
  have hW : 0 < W := normalizer_pos m a b ha z hz.le
  have h := excess_scaled_mgf m a b ha z hz hhi
  change weighted w (fun i => Real.exp (prob z/2)^i) n ≤ (3/2)*W at h
  have he : (fun i : ℕ => Real.exp (prob z*((m-a+i:ℕ):ℝ)/2)) =
      (fun i => C*Real.exp (prob z/2)^i) := by
    funext i
    rw [Nat.cast_add, show prob z*(((m-a:ℕ):ℝ)+(i:ℝ))/2 =
      prob z*((m-a:ℕ):ℝ)/2+(prob z/2)*(i:ℝ) by ring,
      Real.exp_add,exp_nat_mul]
  change weighted w (fun i => Real.exp (prob z*((m-a+i:ℕ):ℝ)/2)) n / W ≤ _
  rw [he,weighted_scale,mul_div_assoc]
  have hh := (div_le_iff₀ hW).2 h
  change C* (weighted w (fun i => Real.exp (prob z/2)^i) n / W) ≤ (3/2)*C
  calc
    _ ≤ C*(3/2) := mul_le_mul_of_nonneg_left hh (show 0 ≤ C by dsimp [C]; positivity)
    _ = _ := by ring

/-- The exact floor in a child prefix contributes at most a quarter to
the scaled lag, hence at most 1/8 in its half-exponential. -/
theorem child_scaled_mgf (M l : ℕ) (hl : l ≤ M) (z : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) :
    conditional (M/2) ((M-l)/2) 0 (z^2)
      (fun j => Real.exp (prob (z^2)*(j:ℝ)/2))
      ≤ 3/2+(24/49)*Real.exp (prob z*(l:ℝ)/2) := by
  have hz2 : 0 < z^2 := by positivity
  have hh2 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hhi),hhi]
  have h := conditional_scaled_mgf (M/2) ((M-l)/2) 0 (by omega) (z^2) hz2 hh2
  have hn : 2*(M/2-(M-l)/2) ≤ l+1 := by omega
  have hc : 2*((M/2-(M-l)/2:ℕ):ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hn
  have hp := prob_pos (z^2) hz2
  have hhalf := prob_half (z^2) hz2 hh2
  have hprob := prob_square_le z hz hhi
  have harg : prob (z^2)*((M/2-(M-l)/2:ℕ):ℝ)/2 ≤ prob z*(l:ℝ)/4+1/8 := by
    have h1 := mul_le_mul_of_nonneg_left hc hp.le
    have h2 := mul_le_mul_of_nonneg_right hprob (show 0 ≤ (l:ℝ) by positivity)
    nlinarith only [h1,h2,hhalf]
  let x := Real.exp (prob z*(l:ℝ)/4)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxsq : x^2 = Real.exp (prob z*(l:ℝ)/2) := by
    dsimp [x]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have ht : x ≤ 7/8+(2/7)*x^2 := by nlinarith only [sq_nonneg (x-7/4)]
  have hE : Real.exp (1/8:ℝ) ≤ 8/7 := by
    have h' := exp_upper_recip (1/8:ℝ) (by norm_num)
    norm_num at h' ⊢
    exact h'
  calc
    _ ≤ (3/2)*Real.exp (prob (z^2)*((M/2-(M-l)/2:ℕ):ℝ)/2) := h
    _ ≤ (3/2)*Real.exp (prob z*(l:ℝ)/4+1/8) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
    _ = (3/2)*(x*Real.exp (1/8:ℝ)) := by rw [Real.exp_add]
    _ ≤ (12/7)*x := by nlinarith only [mul_le_mul_of_nonneg_left hE hx]
    _ ≤ 3/2+(24/49)*Real.exp (prob z*(l:ℝ)/2) := by
      rw [← hxsq]
      linarith only [ht]

lemma levelTilt_step (d : ℕ) (z : ℝ) :
    levelTilt (d+1) z = (levelTilt d z)^2 := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => exact ih (z^2)

lemma levelTilt_range (d : ℕ) (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) :
    0 < levelTilt d z ∧ levelTilt d z ≤ 1 := by
  induction d with
  | zero => exact ⟨hz,hhi⟩
  | succ d ih =>
    rw [levelTilt_step]
    exact ⟨sq_pos_of_pos ih.1, by
      nlinarith only [mul_nonneg ih.1.le (sub_nonneg.mpr ih.2), ih.2]⟩

/-- All positive tilts, arbitrary depth, both source and positive core.
No hypothesis on the preceding lag moments. -/
theorem actual_scaled_lag_mgf (d m b : ℕ) (z : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) :
    pathExpect d m m b z (fun l => Real.exp (prob (levelTilt d z)*(l:ℝ)/2)) ≤ 3 := by
  induction d with
  | zero =>
    have h := conditional_scaled_mgf m m b le_rfl z hz hhi
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,mul_one] at h
    exact h.trans (by norm_num)
  | succ d ih =>
    rw [path_append,levelTilt_step]
    have ht := levelTilt_range d z hz hhi
    let f : ℕ → ℝ := fun l => Real.exp (prob (levelTilt d z)*(l:ℝ)/2)
    have h := path_mono d m m b le_rfl z hz.le
      (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
        ((levelTilt d z)^2) (fun j => Real.exp (prob ((levelTilt d z)^2)*(j:ℝ)/2)))
      (fun l => (24/49)*f l+0*f l+3/2) (by
        intro l hl
        have hh := child_scaled_mgf (levelRow d m) l hl (levelTilt d z) ht.1 ht.2
        dsimp [f]
        linarith only [hh])
    rw [path_linear d m m b le_rfl z hz.le f f (24/49) 0 (3/2)] at h
    change pathExpect d m m b z f ≤ 3 at ih
    linarith only [h,ih]

/-- Full joint finite path law, with d choices. Unused indices are zero. -/
def consLag (l : ℕ) (tail : ℕ → ℕ) : ℕ → ℕ
  | 0 => l
  | i+1 => tail i

noncomputable def jointExpect : ℕ → ℕ → ℕ → ℕ → ℝ → ((ℕ → ℕ) → ℝ) → ℝ
  | 0, _, _, _, _, f => f (fun _ => 0)
  | d+1, m, a, b, z, f =>
    conditional m a b z (fun l => jointExpect d (m/2) ((m-l)/2) 0 (z^2)
      (fun tail => f (consLag l tail)))

lemma conditional_const (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (C : ℝ) : conditional m a b z (fun _ => C) = C := by
  simpa only [zero_mul,zero_add] using
    conditional_linear m a b ha z hz (fun _ => 0) (fun _ => 0) 0 0 C

lemma joint_const (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) (C : ℝ) :
    jointExpect d m a b z (fun _ => C) = C := by
  induction d generalizing m a b z with
  | zero => rfl
  | succ d ih =>
    simp only [jointExpect]
    have he : (fun l => jointExpect d (m/2) ((m-l)/2) 0 (z^2) (fun _ => C)) =
        (fun _ : ℕ => C) := by
      funext l
      exact ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z)
    rw [he,conditional_const m a b ha z hz]

lemma joint_mono (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) (h : ∀ l, f l ≤ g l) :
    jointExpect d m a b z f ≤ jointExpect d m a b z g := by
  induction d generalizing m a b z f g with
  | zero => exact h _
  | succ d ih =>
    simp only [jointExpect]
    apply conditional_mono m a b ha z hz
    intro l _
    exact ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) _ _ (fun t => h (consLag l t))

lemma joint_linear (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) (A B C : ℝ) :
    jointExpect d m a b z (fun l => A*f l+B*g l+C) =
      A*jointExpect d m a b z f+B*jointExpect d m a b z g+C := by
  induction d generalizing m a b z f g with
  | zero => rfl
  | succ d ih =>
    simp only [jointExpect]
    have he : (fun l => jointExpect d (m/2) ((m-l)/2) 0 (z^2)
        (fun t => A*f (consLag l t)+B*g (consLag l t)+C)) =
        (fun l => A*jointExpect d (m/2) ((m-l)/2) 0 (z^2) (fun t => f (consLag l t))+
          B*jointExpect d (m/2) ((m-l)/2) 0 (z^2) (fun t => g (consLag l t))+C) := by
      funext l
      exact ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) _ _
    rw [he,conditional_linear m a b ha z hz]

lemma joint_scale (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (c : ℝ) (f : (ℕ → ℕ) → ℝ) :
    jointExpect d m a b z (fun l => c*f l) = c*jointExpect d m a b z f := by
  simpa only [zero_mul,add_zero] using joint_linear d m a b ha z hz f f c 0 0

lemma joint_add (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) :
    jointExpect d m a b z (fun l => f l+g l) =
      jointExpect d m a b z f+jointExpect d m a b z g := by
  simpa only [one_mul,add_zero] using joint_linear d m a b ha z hz f g 1 1 0

lemma joint_sum (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (s : Finset ℕ) (f : ℕ → (ℕ → ℕ) → ℝ) :
    jointExpect d m a b z (fun l => ∑ i ∈ s, f i l) =
      ∑ i ∈ s, jointExpect d m a b z (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact joint_const d m a b ha z hz 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [joint_add d m a b ha z hz,ih]

/-- The actual marginal at every retained level agrees with the
already source-linked iterated conditional expectation. -/
theorem joint_marginal (d i m a b : ℕ) (hi : i < d) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) (f : ℕ → ℝ) :
    jointExpect d m a b z (fun l => f (l i)) = pathExpect i m a b z f := by
  induction d generalizing i m a b z with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      simp only [jointExpect,pathExpect,consLag]
      apply congrArg (conditional m a b z)
      funext l
      exact joint_const d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) (f l)
    | succ i =>
      simp only [jointExpect,pathExpect,consLag]
      apply congrArg (conditional m a b z)
      funext l
      exact ih i (m/2) ((m-l)/2) 0 (by omega) (by omega) (z^2) (sq_nonneg z)

/-- Jensen by the supporting-line inequality for exp, using only
finite sums, with no independence of the underlying coordinates. -/
theorem finite_exp_average (s : Finset ℕ) (α x : ℕ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ α i) (hs : ∑ i ∈ s, α i = 1) :
    Real.exp (∑ i ∈ s, α i*x i) ≤ ∑ i ∈ s, α i*Real.exp (x i) := by
  let t := ∑ i ∈ s, α i*x i
  have ht (i : ℕ) : Real.exp t*(1+x i-t) ≤ Real.exp (x i) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x i-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,show t+(x i-t)=x i by ring] at h
    linarith only [h]
  change Real.exp t ≤ _
  calc
    Real.exp t = ∑ i ∈ s, α i*(Real.exp t*(1+x i-t)) := by
      symm
      calc
        _ = Real.exp t*(∑ i ∈ s, (α i+α i*x i-α i*t)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = Real.exp t := by
          rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hs]
          change Real.exp t*(1+t-1*t)=_
          ring
    _ ≤ _ := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (ht i) (ha i hi))

/-- Markov applied to a weighted sum of ACTUAL lags. A single bad
event covers all retained strides, without a union bound or independence. -/
theorem actual_weighted_bad_probability (d m b : ℕ) (z T : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) (α : ℕ → ℝ)
    (ha : ∀ i ∈ range d, 0 ≤ α i) (hs : ∑ i ∈ range d, α i = 1) :
    jointExpect d m m b z
      (fun l => if T ≤ ∑ i ∈ range d, α i*(prob (levelTilt i z)*(l i:ℝ)/2)
        then 1 else 0) ≤ 3*Real.exp (-T) := by
  let x : ℕ → (ℕ → ℕ) → ℝ := fun i l => prob (levelTilt i z)*(l i:ℝ)/2
  have hp (l : ℕ → ℕ) :
      (if T ≤ ∑ i ∈ range d, α i*x i l then (1:ℝ) else 0) ≤
        Real.exp (-T)*(∑ i ∈ range d, α i*Real.exp (x i l)) := by
    split_ifs with ht
    · have h := (Real.exp_le_exp.mpr ht).trans
        (finite_exp_average (range d) α (fun i => x i l) ha hs)
      have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-T)).le
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
      exact hh
    · exact mul_nonneg (Real.exp_pos (-T)).le
        (Finset.sum_nonneg (fun i hi => mul_nonneg (ha i hi) (Real.exp_pos _).le))
  have h := joint_mono d m m b le_rfl z hz.le _ _ hp
  rw [joint_scale d m m b le_rfl z hz.le,joint_sum d m m b le_rfl z hz.le] at h
  simp_rw [joint_scale d m m b le_rfl z hz.le] at h
  have hsum : (∑ i ∈ range d, α i*jointExpect d m m b z
      (fun l => Real.exp (x i l))) ≤ 3 := by
    calc
      _ ≤ ∑ i ∈ range d, α i*3 := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (ha i hi)
        dsimp [x]
        rw [joint_marginal d i m m b (Finset.mem_range.mp hi) le_rfl z hz.le
          (fun li => Real.exp (prob (levelTilt i z)*(li:ℝ)/2))]
        exact actual_scaled_lag_mgf i m b z hz hhi
      _ = 3 := by rw [← Finset.sum_mul,hs,one_mul]
  exact h.trans (by
    calc
      _ ≤ Real.exp (-T)*3 := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-T)).le
      _ = _ := by ring)

/-- Literal variance-loss proxy R=2 sum w_i^2 p_i l_i.
Weights w may be zero at omitted strides. -/
theorem actual_retained_bad_probability (d m b : ℕ) (z V : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) (w : ℕ → ℝ)
    (hS : 0 < ∑ i ∈ range d, w i^2) :
    let S := ∑ i ∈ range d, w i^2
    jointExpect d m m b z
      (fun l => if V/8 ≤ 2*∑ i ∈ range d, w i^2*prob (levelTilt i z)*(l i:ℝ)
        then 1 else 0) ≤ 3*Real.exp (-V/(32*S)) := by
  dsimp
  let S := ∑ i ∈ range d, w i^2
  let α : ℕ → ℝ := fun i => w i^2/S
  have hS' : 0 < S := hS
  have ha : ∀ i ∈ range d, 0 ≤ α i := by
    intro i _
    exact div_nonneg (sq_nonneg _) hS'.le
  have hs : ∑ i ∈ range d, α i = 1 := by
    dsimp [α]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hS')
  have h := actual_weighted_bad_probability d m b z (V/(32*S)) hz hhi α ha hs
  have he (l : ℕ → ℕ) :
      (∑ i ∈ range d, α i*(prob (levelTilt i z)*(l i:ℝ)/2)) =
        (∑ i ∈ range d, w i^2*prob (levelTilt i z)*(l i:ℝ))/(2*S) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [α]
    field_simp [ne_of_gt hS']
  have htest (l : ℕ → ℕ) :
      (V/(32*S) ≤ ∑ i ∈ range d, α i*(prob (levelTilt i z)*(l i:ℝ)/2)) ↔
      V/8 ≤ 2*∑ i ∈ range d, w i^2*prob (levelTilt i z)*(l i:ℝ) := by
    rw [he,div_le_div_iff₀ (by positivity : 0 < 32*S) (by positivity : 0 < 2*S)]
    constructor <;> intro hh
    · apply le_of_mul_le_mul_right _ hS'
      nlinarith only [hh]
    · have hh' := mul_le_mul_of_nonneg_right hh hS'.le
      nlinarith only [hh']
  simp_rw [htest] at h
  rw [← neg_div] at h
  exact h

/-- The cutoff in #143 follows from the actual dyadic variance and
squared-stride bounds. -/
theorem effective_count_exponent (N L V S : ℝ)
    (hN : 0 ≤ N) (hV : N*L^2/2 ≤ V) (hS : 0 < S)
    (hstride : S ≤ (256/3)*L^2) :
    3*Real.exp (-V/(32*S)) ≤ 3*Real.exp (-(3*N/16384)) := by
  have h := mul_le_mul_of_nonneg_left hstride hN
  have hratio : 3*N/16384 ≤ V/(32*S) := by
    apply (le_div_iff₀ (by positivity : 0 < 32*S)).2
    nlinarith only [h,hV]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  rw [neg_div]
  linarith

#print axioms actual_scaled_lag_mgf
#print axioms joint_marginal
#print axioms actual_retained_bad_probability
#print axioms effective_count_exponent

end Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss
