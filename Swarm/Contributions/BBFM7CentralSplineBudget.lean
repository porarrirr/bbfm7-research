import BBFM.Binary.Results
import Mathlib.Tactic

open Finset

namespace Swarm.BBFM7.CentralSplineBudget

/-- Scalar inequality for the uniform dyadic lag moment bound. -/
lemma lag_moment_scalar (u : ℝ) (hu : 1 ≤ u) (hu2 : u^2 ≤ 2) :
    u * (2-u^2)^2 ≤ (2-u)^3 := by
  have h0 : 0 ≤ u := by linarith
  have h1 : u ≤ 2 := by nlinarith only [hu2, sq_nonneg (u-2)]
  have h2 := mul_le_mul_of_nonneg_left hu2 h0
  have h3 : u^3+2*u^2 ≤ 8 := by nlinarith only [h1,h2,hu2]
  have h4 := mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ 8-u^3-2*u^2 by linarith)
  nlinarith only [h4]

/-- Weighted range-variance bound, for arbitrary nonnegative weights. -/
theorem variance_range {α : Type*} (I : Finset α) (w x : α → ℝ)
    (lo hi : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : ∑ i ∈ I, w i = 1)
    (hx : ∀ i ∈ I, lo ≤ x i ∧ x i ≤ hi) :
    (∑ i ∈ I, w i * (x i)^2) - (∑ i ∈ I, w i * x i)^2
      ≤ (hi-lo)^2/4 := by
  have ht : (∑ i ∈ I, w i * (x i)^2) ≤
      ∑ i ∈ I, w i * ((lo+hi)*x i-lo*hi) := by
    apply sum_le_sum
    intro i hiI
    have h := hx i hiI
    apply mul_le_mul_of_nonneg_left _ (hw i hiI)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  have hr (i : α) : w i * ((lo+hi)*x i-lo*hi) =
      (lo+hi)*(w i*x i) - (lo*hi)*w i := by ring
  simp_rw [hr] at ht
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hs, mul_one] at ht
  nlinarith only [ht, sq_nonneg ((∑ i ∈ I, w i*x i)-(lo+hi)/2)]

/-- The control triples may be mixed with arbitrary weights; only the
score span is lost, not a separate full curvature estimate for every pair. -/
theorem mixture_curvature {α : Type*} (I : Finset α) (w x y : α → ℝ)
    (lo hi K : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : ∑ i ∈ I, w i = 1)
    (hx : ∀ i ∈ I, lo ≤ x i ∧ x i ≤ hi)
    (hk : ∀ i ∈ I, K ≤ (x i)^2-y i) :
    K-(hi-lo)^2/4 ≤
      (∑ i ∈ I, w i*x i)^2-(∑ i ∈ I, w i*y i) := by
  have hv := variance_range I w x lo hi hw hs hx
  have ht : (∑ i ∈ I, w i*K) ≤
      ∑ i ∈ I, w i*((x i)^2-y i) :=
    sum_le_sum fun i hiI => mul_le_mul_of_nonneg_left (hk i hiI) (hw i hiI)
  simp_rw [mul_sub] at ht
  rw [← sum_mul, hs, one_mul, sum_sub_distrib] at ht
  linarith

/-- Exact finite-grid Turan identity in centered first- and second-
difference coordinates. -/
lemma finite_grid_turan (H x y : ℝ) (hH : H ≠ 0) :
    H^2*(1-(1-x/H+y/(2*H^2))*(1+x/H+y/(2*H^2))) =
      x^2-y-y^2/(4*H^2) := by
  field_simp [hH] <;> ring

/-- Exact signed product for the normalized mixed-slope expression. -/
lemma finite_grid_mixed (H dx dy : ℝ) (hH : H ≠ 0) :
    H^2*((-dx/H+dy/(2*H^2))*(-dx/H-dy/(2*H^2))) =
      dx^2-dy^2/(4*H^2) := by
  field_simp [hH] <;> ring

/-- The strict normalized PC budget from the certified curvature margin. -/
lemma pc_budget (p H x y : ℝ) (hp : 3200 ≤ p) (hH : 0 < H)
    (hx : x^2 ≤ 16)
    (hg : 1/200 < x^2-y-y^2/(4*H^2)) :
    x^2-y^2/(4*H^2) < p*(x^2-y-y^2/(4*H^2)) := by
  have hp0 : 0 < p := by linarith
  have h1 := mul_lt_mul_of_pos_left hg hp0
  have h2 : 0 ≤ y^2/(4*H^2) := by positivity
  linarith

/-- The certificate's margin is robust to the discrete-grid correction. -/
lemma strict_grid_budget (H K S y : ℝ) (hH : 1000 ≤ H)
    (hy : y^2 ≤ 256) (hk : (9/4)*S^2+1/100 ≤ K) :
    2*S^2+1/200 < K-S^2/4-y^2/(4*H^2) := by
  have hpos : 0 < 4*H^2 := by positivity
  have hsq : (1000:ℝ)^2 ≤ H^2 := by
    nlinarith only [hH, mul_nonneg (sub_nonneg.mpr hH)
      (show 0 ≤ H+1000 by linarith)]
  have hd : y^2/(4*H^2) < 1/200 := by
    apply (div_lt_iff₀ hpos).2
    linarith
  linarith

#print axioms lag_moment_scalar
#print axioms variance_range
#print axioms mixture_curvature
#print axioms finite_grid_turan
#print axioms finite_grid_mixed
#print axioms pc_budget
#print axioms strict_grid_budget

end Swarm.BBFM7.CentralSplineBudget
