import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace Swarm.BBFM7.ModerateHighArcVolume
open MeasureTheory Set
open scoped Interval
noncomputable section

/-- The two high-frequency exponential payments remain valid after
multiplication by the actual normalization V^(3/2), on an unbounded
row band. This proves the volume step directly for the actual V. -/
theorem normalized_payment (V m M c vu : ℝ)
    (hM : 0 < M) (hm : M ≤ m) (hV : V ≤ vu*m)
    (hc : 2 ≤ c*M) :
    Real.exp (-c*m)*(Real.sqrt V)^3 ≤
      Real.exp (-c*M)*(Real.sqrt (vu*M))^3 := by
  let r := m/M
  have hr : 1 ≤ r := (le_div_iff₀ hM).2 (by simpa using hm)
  have hr0 : 0 ≤ r := by linarith
  have hrm : r*M = m := by dsimp [r]; field_simp
  have hdiff : 2*(r-1) ≤ c*(m-M) := by
    calc
      _ ≤ (c*M)*(r-1) := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hr)
      _ = c*(r*M-M) := by ring
      _ = _ := by rw [hrm]
  have hroot : Real.sqrt r ≤ r := by
    have hsq : r ≤ r^2 := by nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hr)]
    calc
      _ ≤ Real.sqrt (r^2) := Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq hr0
  have hroot3 : (Real.sqrt r)^3 ≤ r^2 := by
    rw [pow_succ,Real.sq_sqrt hr0]
    simpa [pow_two] using mul_le_mul_of_nonneg_left hroot hr0
  have hlin : r ≤ Real.exp (r-1) := by linarith only [Real.add_one_le_exp (r-1)]
  have hpow : r^2 ≤ Real.exp (2*(r-1)) := by
    calc
      _ ≤ Real.exp (r-1)^2 := pow_le_pow_left₀ hr0 hlin 2
      _ = _ := by rw [pow_two,← Real.exp_add]; congr 1; ring
  have he : Real.exp (-c*m)*(Real.sqrt r)^3 ≤ Real.exp (-c*M) := by
    calc
      _ ≤ Real.exp (-c*m)*r^2 := mul_le_mul_of_nonneg_left hroot3 (Real.exp_pos _).le
      _ ≤ Real.exp (-c*m)*Real.exp (2*(r-1)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-c*m+2*(r-1)) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hdiff])
  have hrootV : Real.sqrt V ≤ Real.sqrt (vu*m) := Real.sqrt_le_sqrt hV
  calc
    _ ≤ Real.exp (-c*m)*(Real.sqrt (vu*m))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hrootV 3) (Real.exp_pos _).le
    _ = (Real.exp (-c*m)*(Real.sqrt r)^3)*(Real.sqrt (vu*M))^3 := by
      have heq : vu*m = r*(vu*M) := by rw [← hrm]; ring
      rw [heq,Real.sqrt_mul hr0,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

/-- Signed high-arc contribution: the curvature weight is multiplied
by a negative lower envelope with its UPPER bound, never its lower
bound. Both rates are kept separately to match marginData. -/
theorem signed_high_integral (phase : ℝ → ℝ) (V m M c v vu : ℝ)
    (hM : 0<M) (hm : M≤m) (hV : V≤vu*m)
    (hc : 2≤c*M) (hv : 2≤v*M) (hcont : Continuous phase)
    (hphase : ∀ t ∈ Icc (1:ℝ) Real.pi,
      |phase t| ≤ Real.exp (-c*m)+Real.exp (-v*m)) :
    -(Real.exp (-c*M)+Real.exp (-v*M))*(Real.pi*Real.sqrt (vu*M))^3/3 ≤
      (Real.sqrt V)^3*(∫ t in (1:ℝ)..Real.pi, 2*(1-Real.cos t)*phase t) := by
  let B := Real.exp (-c*m)+Real.exp (-v*m)
  have hB : 0≤B := by dsimp [B]; positivity
  have hpi : (1:ℝ)≤Real.pi := by linarith [Real.two_le_pi]
  let f := fun t : ℝ => -(B*t^2)
  let g := fun t : ℝ => 2*(1-Real.cos t)*phase t
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hfg : ∀ t ∈ Icc (1:ℝ) Real.pi, f t≤g t := by
    intro t ht
    have hph : -B≤phase t := (abs_le.mp (hphase t ht)).1
    have hw0 : 0≤2*(1-Real.cos t) := by linarith only [Real.cos_le_one t]
    have hw1 : 2*(1-Real.cos t)≤t^2 := by
      linarith only [Real.one_sub_sq_div_two_le_cos (x:=t)]
    have h1 := mul_le_mul_of_nonneg_left hph hw0
    have h2 := mul_le_mul_of_nonneg_left hw1 hB
    dsimp [f,g]
    nlinarith only [h1,h2]
  have hfi : IntervalIntegrable f volume 1 Real.pi := hf.intervalIntegrable _ _
  have hgi : IntervalIntegrable g volume 1 Real.pi := hg.intervalIntegrable _ _
  have hint := intervalIntegral.integral_mono_on hpi hfi hgi hfg
  have hintf : (∫ t in (1:ℝ)..Real.pi,f t) = -B*(Real.pi^3-1)/3 := by
    unfold f
    simp_rw [neg_mul]
    rw [intervalIntegral.integral_const_mul]
    rw [integral_pow]
    norm_num
    ring
  rw [hintf] at hint
  have hlow : -B*Real.pi^3/3 ≤ (∫ t in (1:ℝ)..Real.pi,g t) := by
    linarith only [hint,hB]
  have hscaled := mul_le_mul_of_nonneg_left hlow
    (show 0≤(Real.sqrt V)^3 by positivity)
  have h1 := normalized_payment V m M c vu hM hm hV hc
  have h2 := normalized_payment V m M v vu hM hm hV hv
  have hs := mul_le_mul_of_nonneg_right (add_le_add h1 h2)
    (show 0≤Real.pi^3/3 by positivity)
  dsimp [B] at hscaled
  change _ ≤ (Real.sqrt V)^3*(∫ t in (1:ℝ)..Real.pi, g t)
  rw [mul_pow]
  nlinarith only [hscaled,hs]

end
#print axioms normalized_payment
#print axioms signed_high_integral
end Swarm.BBFM7.ModerateHighArcVolume
