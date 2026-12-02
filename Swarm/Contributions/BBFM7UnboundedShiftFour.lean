import Swarm.Contributions.BBFM7AllTiltDisplacement

/-! Normalized capacity/moment interpolation for the unbounded effective
count range. The two caps use the SAME literal path law. -/

namespace Swarm.BBFM7.SourcePathKernel
open JointMoments SmallTilt AllTiltDisplacement
namespace UnboundedShiftFour

theorem normalized_two_caps (x A C N N0 : ℝ)
    (hx : 0 ≤ x) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hN0 : 0 < N0) (hN : N0 ≤ N)
    (hcap : x ≤ A*N) (hmom : x ≤ C) :
    x/Real.sqrt N ≤ min (C/Real.sqrt N0) (Real.sqrt (A*C)) := by
  have hn : 0 < N := lt_of_lt_of_le hN0 hN
  apply le_min
  · exact (div_le_div_of_nonneg_right hmom (Real.sqrt_nonneg N)).trans
      (div_le_div_of_nonneg_left hC (Real.sqrt_pos.2 hN0) (Real.sqrt_le_sqrt hN))
  · have hsq : x^2 ≤ (A*C)*N := by
      calc
        _ = x*x := by ring
        _ ≤ (A*N)*C := mul_le_mul hcap hmom hx (mul_nonneg hA hn.le)
        _ = _ := by ring
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hx, Real.sqrt_mul (mul_nonneg hA hC)] at hs
    exact (div_le_iff₀ (Real.sqrt_pos.2 hn)).2 hs

/-- Exact scaled capacity, retaining p rather than the larger tilt z. -/
theorem literal_scaled_capacity (i m b : ℕ) (z : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) :
    Real.sqrt (pathExpect i m m b z
      (fun l => (prob (levelTilt i z)*(l:ℝ))^2)) ≤
      prob (levelTilt i z)*(levelRow i m:ℝ) := by
  let p := prob (levelTilt i z)
  let C := p*(levelRow i m:ℝ)
  have hp : 0 ≤ p := prob_nonneg _ (tilt_all i z hz hhi).1.le
  have hC : 0 ≤ C := mul_nonneg hp (by positivity)
  have h := path_mono i m m b le_rfl z hz.le
    (fun l => (p*(l:ℝ))^2) (fun _ => C^2) (fun l hl =>
      pow_le_pow_left₀ (mul_nonneg hp (by positivity))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hp) 2)
  rw [path_const' i m b z hz.le] at h
  change Real.sqrt (pathExpect i m m b z (fun l => (p*(l:ℝ))^2)) ≤ C
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hC)

/-- Uniform normalized L2 control for each actual dyadic lag, for every
effective count above N0. No auxiliary independent path or bounded N. -/
theorem actual_normalized_scaled_lag (i m b : ℕ) (lambda N0 : ℝ)
    (hl : 0 < lambda) (hN0 : 0 < N0) (hN : N0 ≤ (m:ℝ)*lambda) :
    let t := lambda*(2:ℝ)^i
    let z := Real.exp (-lambda)
    let p := prob (levelTilt i z)
    let C := min (7/4:ℝ)
      (7/8+(45/32)*Real.exp (-t/2)+(1/2)*Real.exp (-t))
    Real.sqrt (pathExpect i m m b z (fun l => (p*(l:ℝ))^2)) /
        Real.sqrt ((m:ℝ)*lambda) ≤
      min (C/Real.sqrt N0) (Real.sqrt ((p/t)*C)) := by
  dsimp only
  let t := lambda*(2:ℝ)^i
  let z := Real.exp (-lambda)
  let p := prob (levelTilt i z)
  let C := min (7/4:ℝ)
    (7/8+(45/32)*Real.exp (-t/2)+(1/2)*Real.exp (-t))
  let Q := Real.sqrt (pathExpect i m m b z (fun l => (p*(l:ℝ))^2))
  change Q/Real.sqrt ((m:ℝ)*lambda) ≤
    min (C/Real.sqrt N0) (Real.sqrt ((p/t)*C))
  have hz : 0 < z := Real.exp_pos _
  have hhi : z ≤ 1 := by
    dsimp [z]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp : 0 ≤ p := prob_nonneg _ (tilt_all i z hz hhi).1.le
  have ht : 0 < t := by dsimp [t]; positivity
  have hC : 0 ≤ C := le_min (by norm_num) (by positivity)
  have hrow : (levelRow i m:ℝ)*(2:ℝ)^i ≤ (m:ℝ) := by
    exact_mod_cast level_capacity i m
  have hrow' : (levelRow i m:ℝ) ≤ (m:ℝ)*lambda/t := by
    apply (le_div_iff₀ ht).2
    calc
      _ = ((levelRow i m:ℝ)*(2:ℝ)^i)*lambda := by dsimp [t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrow hl.le
  have hcap : Q ≤ (p/t)*((m:ℝ)*lambda) := by
    calc
      Q ≤ p*(levelRow i m:ℝ) := literal_scaled_capacity i m b z hz hhi
      _ ≤ p*((m:ℝ)*lambda/t) := mul_le_mul_of_nonneg_left hrow' hp
      _ = _ := by ring
  have hmoment : Q ≤ C := by
    apply le_min
    · have h := Real.sqrt_le_sqrt (actual_scaled_lag_moments i m b z hz hhi).2
      have h3 := Real.sqrt_le_sqrt (show (3:ℝ) ≤ (7/4)^2 by norm_num)
      rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 7/4)] at h3
      exact h.trans h3
    · simpa only [Q,z,t,p,neg_mul] using actual_norm_budget i m b lambda hl.le
  exact normalized_two_caps Q (p/t) C ((m:ℝ)*lambda) N0
    (Real.sqrt_nonneg _) (div_nonneg hp ht.le) hC hN0 hN hcap hmoment

#print axioms actual_normalized_scaled_lag

end UnboundedShiftFour
end Swarm.BBFM7.SourcePathKernel
