import Swarm.Contributions.BBFM7DirectSourceShoulder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform tail payment for the direct original-numerator route.
The low and high pointwise characteristic estimates remain explicit;
no numerical transcendental tail acceptance is needed after those
estimates are established. -/

open MeasureTheory
open scoped Interval

namespace Swarm.BBFM7.UniformShoulderTail

open Swarm.BBFM7.DirectSourceShoulder

noncomputable section

theorem exp_neg_128_bound : Real.exp (-128) ≤ 1/(2:ℝ)^128 := by
  have he : (2:ℝ) ≤ Real.exp 1 := by
    linarith only [Real.add_one_le_exp (1:ℝ)]
  have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) he 128
  rw [← Real.exp_nat_mul] at hp
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by simpa using hp)

/-- The quadratic curvature weight is absorbed into one exponential,
uniformly over all N>=128. No incomplete Gamma integral is required. -/
theorem small_envelope (N t : ℝ) (hN : 128 ≤ N) (ht : 8 ≤ t) :
    4*t^2*Real.exp (-3*N*t/20) ≤ (8/(2:ℝ)^128)*Real.exp (-t) := by
  have ht0 : 0 ≤ t := by linarith
  have hpoly := Real.sum_le_exp_of_nonneg ht0 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hpoly
  have ht2 : t^2 ≤ 2*Real.exp t := by linarith only [hpoly, ht0]
  have hp := mul_nonneg (show 0 ≤ N-120 by linarith) ht0
  have harg : t+(-3*N*t/20) ≤ -128-t := by nlinarith only [hp, ht]
  calc
    _ ≤ (8*Real.exp t)*Real.exp (-3*N*t/20) :=
      mul_le_mul_of_nonneg_right (by linarith only [ht2]) (Real.exp_pos (-3*N*t/20)).le
    _ = 8*Real.exp (t+(-3*N*t/20)) := by rw [Real.exp_add]; ring
    _ ≤ 8*Real.exp (-128-t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
    _ = 8*Real.exp (-128)*Real.exp (-t) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ _ := by
      simpa only [one_div, one_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left exp_neg_128_bound (show 0 ≤ (8:ℝ) by norm_num))
          (Real.exp_pos (-t)).le

theorem exp_neg_integral (s : ℝ) :
    (∫ t in (8:ℝ)..s, Real.exp (-t)) = Real.exp (-8)-Real.exp (-s) := by
  have h := intervalIntegral.mul_integral_comp_mul_left
    (f := Real.exp) (a := (8:ℝ)) (b := s) (-1)
  simp only [neg_one_mul, integral_exp] at h
  linarith only [h]

theorem low_integral_lower (F : ℝ → ℝ) (hF : Continuous F)
    (N s : ℝ) (hN : 128 ≤ N) (hs : 8 ≤ s)
    (hlo : ∀ t ∈ Set.Icc (8:ℝ) s, -(4*t^2*Real.exp (-3*N*t/20)) ≤ F t) :
    -(1:ℝ)/10^11 ≤ ∫ t in (8:ℝ)..s, F t := by
  have hc : Continuous (fun t : ℝ => -((8/(2:ℝ)^128)*Real.exp (-t))) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on hs
    (hc.intervalIntegrable (μ := volume) (8:ℝ) s) (hF.intervalIntegrable (μ := volume) (8:ℝ) s)
    (fun t ht => (neg_le_neg (small_envelope N t hN ht.1)).trans (hlo t ht))
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hmono
  have he8 : Real.exp (-8) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hb : (∫ t in (8:ℝ)..s, Real.exp (-t)) ≤ 1 := by
    rw [exp_neg_integral]
    linarith only [he8, (Real.exp_pos (-s)).le]
  have hpay := mul_le_mul_of_nonpos_left hb
    (show -(8/(2:ℝ)^128) ≤ 0 by norm_num)
  have hnum : -(1:ℝ)/10^11 ≤ -(8/(2:ℝ)^128)*1 := by norm_num
  rw [← neg_mul] at hmono
  exact hnum.trans (hpay.trans hmono)

/-- The actual high-arc estimate pays an entire beta interval of
length at most m, even with the beta-squared curvature weight. -/
theorem high_integral_lower (F : ℝ → ℝ) (hF : Continuous F)
    (m s b : ℝ) (hm : 2048 ≤ m) (hs : 0 ≤ s) (hsb : s ≤ b) (hbm : b ≤ m)
    (hhi : ∀ t ∈ Set.Icc s b, -(2*m^2*Real.exp (-m/30)) ≤ F t) :
    -(1:ℝ)/10^11 ≤ ∫ t in s..b, F t := by
  have h := intervalIntegral.integral_mono_on hsb
    (continuous_const.intervalIntegrable (μ := volume) s b)
    (hF.intervalIntegrable s b) hhi
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  have hlen : b-s ≤ m := by linarith
  have hmul := mul_le_mul_of_nonpos_right hlen
    (show -(2*m^2*Real.exp (-m/30)) ≤ 0 by
      exact neg_nonpos.mpr (by positivity))
  have hscalar := high_tail_scalar_2048 m hm
  nlinarith only [h, hmul, hscalar]

theorem total_integral_lower (F : ℝ → ℝ) (hF : Continuous F)
    (m N s b : ℝ) (hm : 2048 ≤ m) (hN : 128 ≤ N)
    (hs : 8 ≤ s) (hsb : s ≤ b) (hbm : b ≤ m)
    (hlo : s = 8 ∨
      ∀ t ∈ Set.Icc (8:ℝ) s, -(4*t^2*Real.exp (-3*N*t/20)) ≤ F t)
    (hhi : ∀ t ∈ Set.Icc s b, -(2*m^2*Real.exp (-m/30)) ≤ F t) :
    -(2:ℝ)/10^11 ≤ ∫ t in (8:ℝ)..b, F t := by
  have hL : -(1:ℝ)/10^11 ≤ ∫ t in (8:ℝ)..s, F t := by
    rcases hlo with h | h
    · rw [h, intervalIntegral.integral_same]
      norm_num
    · exact low_integral_lower F hF N s hN hs h
  have hH := high_integral_lower F hF m s b hm (by linarith) hsb hbm hhi
  have h := add_le_add hL hH
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (8:ℝ) s) (hF.intervalIntegrable s b)] at h
  linarith only [h]

def curveWeight (lam t : ℝ) : ℝ :=
  2*(1-Real.cos (lam*t))/lam^2

theorem curveWeight_bounds (lam t : ℝ) (hl : 0 < lam) :
    0 ≤ curveWeight lam t ∧ curveWeight lam t ≤ t^2 := by
  have hd : 0 < lam^2 := pow_pos hl 2
  constructor
  · exact div_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Real.cos_le_one _))) hd.le
  · unfold curveWeight
    apply (div_le_iff₀ hd).2
    have hc := Real.one_sub_sq_div_two_le_cos (x := lam*t)
    nlinarith only [hc]

theorem weighted_lower (f g B w : ℝ) (hf : -B ≤ f) (hg : 0 ≤ g)
    (hgw : g ≤ w) (hB : 0 ≤ B) : -(w*B) ≤ g*f := by
  have h1 := mul_le_mul_of_nonpos_right hgw (neg_nonpos.mpr hB)
  have h2 := mul_le_mul_of_nonneg_left hf hg
  linarith only [h1,h2]

/-- The only remaining analytic premises are pointwise phase damping
on the two arcs. Once proved for the literal polynomial, the complete
scaled Fourier tail is paid by the fixed rational 2/10^11. The empty
low arc (lambda large enough that theta at beta=8 exceeds 1/2) is
handled explicitly. -/
theorem phase_tail_lower (f : ℝ → ℝ) (hf : Continuous f)
    (m N lam s b : ℝ) (hm : 2048 ≤ m) (hN : 128 ≤ N) (hl : 0 < lam)
    (hs : 8 ≤ s) (hsb : s ≤ b) (hbm : b ≤ m)
    (hlo : s = 8 ∨ ∀ t ∈ Set.Icc (8:ℝ) s,
      -(4*Real.exp (-3*N*t/20)) ≤ f t)
    (hhi : ∀ t ∈ Set.Icc s b, -(2*Real.exp (-m/30)) ≤ f t) :
    -(2:ℝ)/10^11 ≤ ∫ t in (8:ℝ)..b, curveWeight lam t*f t := by
  have hw : Continuous (curveWeight lam) := by unfold curveWeight; fun_prop
  apply total_integral_lower _ (hw.mul hf) m N s b hm hN hs hsb hbm
  · rcases hlo with he | h
    · exact Or.inl he
    · right
      intro t ht
      obtain ⟨h0,h1⟩ := curveWeight_bounds lam t hl
      have hp := weighted_lower (f t) (curveWeight lam t)
        (4*Real.exp (-3*N*t/20)) (t^2) (h t ht) h0 h1 (by positivity)
      change -(4*t^2*Real.exp (-3*N*t/20)) ≤ curveWeight lam t * f t
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hp
  · intro t ht
    obtain ⟨h0,h1⟩ := curveWeight_bounds lam t hl
    have ht0 : 0 ≤ t := by linarith only [ht.1,hs]
    have htm : t ≤ m := ht.2.trans hbm
    have hw' := h1.trans (pow_le_pow_left₀ ht0 htm 2)
    have hp := weighted_lower (f t) (curveWeight lam t)
      (2*Real.exp (-m/30)) (m^2) (hhi t ht) h0 hw' (by positivity)
    change -(2*m^2*Real.exp (-m/30)) ≤ curveWeight lam t * f t
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hp

end

end Swarm.BBFM7.UniformShoulderTail

#print axioms Swarm.BBFM7.UniformShoulderTail.phase_tail_lower
