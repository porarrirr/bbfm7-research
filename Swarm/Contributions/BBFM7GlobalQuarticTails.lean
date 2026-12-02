import Swarm.Contributions.BBFM7GlobalQuarticDamping

/-! Mid/high arc integral budget at effective count 20000.
Adapted from the verified OuterFourierDamping integral proof; the
middle exponential certificate is exp(5)^3, and the high tail uses
the ninth Taylor term instead of the eighth. -/
open Finset MeasureTheory Set Polynomial BinaryResearch
open scoped BigOperators Interval
namespace Swarm.BBFM7.GlobalQuarticDamping
open ReferenceVariance OuterReferenceMoments OuterFourierDamping
noncomputable section
set_option maxHeartbeats 2000000

theorem mid_arc_integral_bound_20k (m : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 20000 ≤ (m : ℝ) * lam) :
    (V m lam) ^ ((3 : ℝ) / 2) *
      (∫ theta in (9 * lam / 32)..(1 / 4 : ℝ),
        2 * (1 - Real.cos theta) * Real.exp (-(m : ℝ) * theta / 180 + 1 / 360)) ≤ 1 / 1000 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    by_contra hle; push Not at hle
    have : (m : ℝ) * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hl.le
    linarith only [hN, this]
  have hab : 9 * lam / 32 ≤ (1 / 4 : ℝ) := by linarith only [hl8]


















  let c := (m : ℝ) / 360
  have hc : 0 < c := by dsimp [c]; positivity
  have hpw : ∀ theta ∈ uIcc (9 * lam / 32) (1 / 4 : ℝ),
      2 * (1 - Real.cos theta) * Real.exp (-(m : ℝ) * theta / 180 + 1 / 360) ≤
        (4 * (360 / (m : ℝ)) ^ 2) * Real.exp (-c * theta) := by
    intro theta hmem
    rw [uIcc_of_le hab] at hmem
    have ht0 : 0 ≤ theta := by linarith only [hl, hmem.1]
    have hcos : 2 * (1 - Real.cos theta) ≤ theta ^ 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := theta); linarith only [this]
    have hsplit : Real.exp (-(m : ℝ) * theta / 180 + 1 / 360) =
        Real.exp (1 / 360) * Real.exp (-c * theta) * Real.exp (-c * theta) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [c]; ring
    have hexp_c : Real.exp (1 / 360 : ℝ) ≤ 2 := by
      have := (Real.exp_lt_two_add_div_two_sub (x := (1 / 360 : ℝ))
        (by norm_num) (by norm_num)).le
      linarith only [this]
    have hu_sq : (c * theta) ^ 2 * Real.exp (-c * theta) ≤ 2 := by
      have h1 := Real.sum_le_exp_of_nonneg (x := c * theta) (by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      have h2 : (c * theta) ^ 2 / 2 ≤ Real.exp (c * theta) := by
        have : 0 ≤ c * theta := by positivity
        linarith only [h1, this]
      have h3 : (c * theta) ^ 2 * Real.exp (-c * theta) ≤
          2 * Real.exp (c * theta) * Real.exp (-c * theta) :=
        mul_le_mul_of_nonneg_right (show (c * theta) ^ 2 ≤ 2 * Real.exp (c * theta) by linarith only [h2])
          (Real.exp_pos (-c * theta)).le
      have h4 : Real.exp (c * theta) * Real.exp (-c * theta) = 1 := by
        rw [← Real.exp_add]; simp
      linarith only [h3, h4]
    have htheta2 : theta ^ 2 * Real.exp (-c * theta) ≤ 2 * (360 / (m : ℝ)) ^ 2 := by
      have hrew : theta ^ 2 * Real.exp (-c * theta) =
          (360 / (m : ℝ)) ^ 2 * ((c * theta) ^ 2 * Real.exp (-c * theta)) := by
        dsimp [c]; field_simp [hm_pos.ne']
      rw [hrew]
      have := mul_le_mul_of_nonneg_left hu_sq (show 0 ≤ (360 / (m : ℝ)) ^ 2 by positivity)
      linarith only [this]
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right hcos (by positivity :
      0 ≤ Real.exp (1 / 360) * Real.exp (-c * theta) * Real.exp (-c * theta))
    have h2 : theta ^ 2 * (Real.exp (1 / 360) * Real.exp (-c * theta) * Real.exp (-c * theta)) =
        Real.exp (1 / 360) * (theta ^ 2 * Real.exp (-c * theta)) * Real.exp (-c * theta) := by ring
    rw [h2] at h1
    have h3 : Real.exp (1 / 360) * (theta ^ 2 * Real.exp (-c * theta)) ≤
        2 * (2 * (360 / (m : ℝ)) ^ 2) :=
      mul_le_mul hexp_c htheta2 (by positivity) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-c * theta)).le
    linarith only [h1, h4]
  have hint_lhs : IntervalIntegrable (fun theta =>
      2 * (1 - Real.cos theta) * Real.exp (-(m : ℝ) * theta / 180 + 1 / 360))
      volume (9 * lam / 32) (1 / 4) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hint_rhs : IntervalIntegrable (fun theta =>
      (4 * (360 / (m : ℝ)) ^ 2) * Real.exp (-c * theta))
      volume (9 * lam / 32) (1 / 4) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hint_le := intervalIntegral.integral_mono_on hab hint_lhs hint_rhs
    (fun theta h => hpw theta (by rwa [uIcc_of_le hab]))
  have hrhs_eval : (∫ theta in (9 * lam / 32)..(1 / 4 : ℝ),
        (4 * (360 / (m : ℝ)) ^ 2) * Real.exp (-c * theta)) ≤
      (4 * (360 / (m : ℝ)) ^ 3) * Real.exp (-(m : ℝ) * lam / 1280) := by
    rw [intervalIntegral.integral_const_mul]
    have hftc : (∫ theta in (9 * lam / 32)..(1 / 4 : ℝ), Real.exp (-c * theta)) =
        (Real.exp (-c * (9 * lam / 32)) - Real.exp (-c * (1 / 4))) / c := by
      let F : ℝ → ℝ := fun s => -Real.exp (-c * s) / c
      have hd : ∀ s ∈ uIcc (9 * lam / 32) (1 / 4 : ℝ), HasDerivAt F (Real.exp (-c * s)) s := by
        intro s _
        have h1 : HasDerivAt (fun x => -c * x) (-c * 1) s := (hasDerivAt_id s).const_mul (-c)
        exact (((Real.hasDerivAt_exp (-c * s)).comp s h1).neg.div_const c).congr_deriv
          (by field_simp [hc.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      dsimp [F]; ring
    rw [hftc]
    have hsub : (Real.exp (-c * (9 * lam / 32)) - Real.exp (-c * (1 / 4))) / c ≤
        Real.exp (-c * (9 * lam / 32)) / c := by
      apply div_le_div_of_nonneg_right _ hc.le
      linarith [Real.exp_pos (-c * (1 / 4))]
    have hca : -c * (9 * lam / 32) = -(m : ℝ) * lam / 1280 := by dsimp [c]; ring
    rw [hca] at hsub ⊢
    have h1 := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 4 * (360 / (m : ℝ)) ^ 2 by positivity)
    have hrew : 4 * (360 / (m : ℝ)) ^ 2 * (Real.exp (-(m : ℝ) * lam / 1280) / c) =
        4 * (360 / (m : ℝ)) ^ 3 * Real.exp (-(m : ℝ) * lam / 1280) := by
      dsimp [c]; field_simp [hm_pos.ne']
    linarith only [h1, hrew]

  have hV_hi : V m lam ≤ 2 * (m : ℝ) / lam := variance_small_upper m lam hl
  have hV_nn : 0 ≤ V m lam := by
    have := variance_small_lower_eighth m lam hl hl8 (by linarith only [hN])
    exact (by positivity : (0 : ℝ) ≤ (23 / 20 : ℝ) * (m : ℝ) / lam).trans this
  have hV32 : (V m lam) ^ ((3 : ℝ) / 2) ≤ 3 * (m : ℝ) ^ 3 / (20000 : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : (V m lam) ^ ((3 : ℝ) / 2) ≤ (2 * (m : ℝ) / lam) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hV_nn hV_hi (by norm_num)
    have h2 : 2 * (m : ℝ) / lam ≤ 2 * (m : ℝ) ^ 2 / 20000 := by
      rw [div_le_div_iff₀ hl (by norm_num)]
      nlinarith only [hN, hm_pos]
    have h3 : (2 * (m : ℝ) / lam) ^ ((3 : ℝ) / 2) ≤ (2 * (m : ℝ) ^ 2 / 20000) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : (2 * (m : ℝ) ^ 2 / 20000) ^ ((3 : ℝ) / 2) =
        (2 : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ^ 3 / (20000 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by norm_num),
        Real.mul_rpow (by norm_num) (sq_nonneg _),
        show ((m : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (m : ℝ) ^ 3 by
          rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le]
          norm_num]
    have h232 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
      have hnn : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
      nlinarith only [hsq, hnn]
    rw [h4] at h3
    have h5 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h232 (pow_nonneg hm_pos.le 3))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 20000) ((3 : ℝ) / 2))
    exact h1.trans (h3.trans h5)
  have h100k : (2800000 : ℝ) ≤ (20000 : ℝ) ^ ((3 : ℝ) / 2) := by
    have hsq : ((20000 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 20000 ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hnn : 0 ≤ (20000 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    nlinarith only [hsq, hnn]
  have hexp_N : Real.exp (-(m : ℝ) * lam / 1280) ≤ 1 / 1000000 := by
    have h1 : Real.exp (-(m : ℝ) * lam / 1280) ≤ Real.exp (-15) :=
      Real.exp_le_exp.mpr (by linarith only [hN])
    have h2 : (1000000 : ℝ) ≤ Real.exp 15 := by
      have h5 : (100 : ℝ) ≤ Real.exp 5 := by
        have h := Real.sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 8
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith only [h]
      have hcube := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) h5 3
      have heq : (Real.exp 5)^3 = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
      rw [heq] at hcube
      linarith only [hcube]
    have h3 : Real.exp (-15) ≤ 1 / 1000000 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
    exact h1.trans h3
  have hprod := mul_le_mul hV32 (hint_le.trans hrhs_eval)
    (intervalIntegral.integral_nonneg hab (fun theta _ => by
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
        (Real.exp_pos _).le))
    (by positivity)
  have hcancel : (3 * (m : ℝ) ^ 3 / (20000 : ℝ) ^ ((3 : ℝ) / 2)) *
      (4 * (360 / (m : ℝ)) ^ 3 * Real.exp (-(m : ℝ) * lam / 1280)) =
      (12 * 360 ^ 3 / (20000 : ℝ) ^ ((3 : ℝ) / 2)) * Real.exp (-(m : ℝ) * lam / 1280) := by
    field_simp [hm_pos.ne']
    ring
  rw [hcancel] at hprod
  have hcoef : 12 * (360 : ℝ) ^ 3 / (20000 : ℝ) ^ ((3 : ℝ) / 2) ≤ 200 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h100k]
  have hfin := mul_le_mul hcoef hexp_N (Real.exp_pos _).le (by norm_num)
  linarith only [hprod, hfin]

theorem high_arc_integral_bound_20k (m : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 20000 ≤ (m : ℝ) * lam) :
    (V m lam) ^ ((3 : ℝ) / 2) *
      (∫ theta in (1 / 4 : ℝ)..Real.pi,
        2 * (1 - Real.cos theta) * (2 * Real.exp (-(m : ℝ) / 200))) ≤ 1 / 1000 := by
  have hm_ge : (160000 : ℝ) ≤ (m : ℝ) := by nlinarith only [hN, hl8]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_ge]
  have hab : (1 / 4 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hint_le : (∫ theta in (1 / 4 : ℝ)..Real.pi,
      2 * (1 - Real.cos theta) * (2 * Real.exp (-(m : ℝ) / 200))) ≤
      32 * Real.exp (-(m : ℝ) / 200) := by
    have hpw : ∀ theta ∈ uIcc (1 / 4 : ℝ) Real.pi,
        2 * (1 - Real.cos theta) * (2 * Real.exp (-(m : ℝ) / 200)) ≤
          8 * Real.exp (-(m : ℝ) / 200) := by
      intro theta _
      have hc : 1 - Real.cos theta ≤ 2 := by linarith [Real.neg_one_le_cos theta]
      have := mul_le_mul_of_nonneg_right (show 2 * (1 - Real.cos theta) ≤ 4 by linarith only [hc])
        (show 0 ≤ 2 * Real.exp (-(m : ℝ) / 200) by positivity)
      linarith only [this]
    have h1 := intervalIntegral.integral_mono_on hab
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (intervalIntegrable_const (μ := volume)) (fun theta h => hpw theta (by rwa [uIcc_of_le hab]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hpi : Real.pi - 1 / 4 ≤ 4 := by linarith [Real.pi_lt_four]
    have h2 := mul_le_mul_of_nonneg_right hpi (show 0 ≤ 8 * Real.exp (-(m : ℝ) / 200) by positivity)
    linarith only [h1, h2]
  have hV_hi : V m lam ≤ 2 * (m : ℝ) / lam := variance_small_upper m lam hl
  have hV_nn : 0 ≤ V m lam := by
    have := variance_small_lower_eighth m lam hl hl8 (by linarith only [hN])
    exact (by positivity : (0 : ℝ) ≤ (23 / 20 : ℝ) * (m : ℝ) / lam).trans this
  have hV32 : (V m lam) ^ ((3 : ℝ) / 2) ≤ (m : ℝ) ^ 3 := by
    have h1 : (V m lam) ^ ((3 : ℝ) / 2) ≤ (2 * (m : ℝ) / lam) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hV_nn hV_hi (by norm_num)
    have h2 : 2 * (m : ℝ) / lam ≤ (m : ℝ) ^ 2 := by
      rw [div_le_iff₀ hl]; nlinarith only [hN, hm_pos]
    have h3 : (2 * (m : ℝ) / lam) ^ ((3 : ℝ) / 2) ≤ ((m : ℝ) ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : ((m : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (m : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le]; norm_num
    exact h1.trans (h3.trans h4.le)






  have hexp_m : 32000 * (m : ℝ) ^ 3 ≤ Real.exp ((m : ℝ) / 200) := by
    have h := Real.sum_le_exp_of_nonneg (x := (m : ℝ) / 200) (by positivity) 10
    have hterm9 : ((m : ℝ) / 200) ^ 9 / (Nat.factorial 9 : ℝ) ≤
        ∑ i ∈ range 10, ((m : ℝ) / 200) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => ((m : ℝ) / 200) ^ i / (Nat.factorial i : ℝ)) (fun i _ => by positivity) (by simp)
    have h6 : (800 : ℝ) ^ 6 ≤ ((m : ℝ) / 200) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hm_ge]) 6
    have hpow9 : ((m : ℝ) / 200) ^ 9 = ((m : ℝ) / 200) ^ 6 * ((m : ℝ) / 200) ^ 3 := by ring
    have hmul := mul_le_mul_of_nonneg_right h6 (show 0 ≤ ((m : ℝ) / 200) ^ 3 by positivity)
    have hfact : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [hpow9, hfact] at hterm9
    have hnum : 32000 * (m : ℝ) ^ 3 ≤ (800 : ℝ) ^ 6 * ((m : ℝ) / 200) ^ 3 / 362880 := by
      have heq : (800 : ℝ) ^ 6 * ((m : ℝ) / 200) ^ 3 / 362880 =
          ((800 : ℝ) ^ 6 / (200 ^ 3 * 362880)) * (m : ℝ) ^ 3 := by ring
      rw [heq]
      have hc : (32000 : ℝ) ≤ (800 : ℝ) ^ 6 / (200 ^ 3 * 362880) := by norm_num
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg hm_pos.le 3)
    linarith only [h, hterm9, hmul, hnum]
  have hprod := mul_le_mul hV32 hint_le
    (intervalIntegral.integral_nonneg hab (fun theta _ => by
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
        (by positivity)))
    (by positivity)
  have hfin : (m : ℝ) ^ 3 * (32 * Real.exp (-(m : ℝ) / 200)) ≤ 1 / 1000 := by
    rw [show -(m : ℝ) / 200 = -((m : ℝ) / 200) by ring, Real.exp_neg]
    have hpos : 0 < Real.exp ((m : ℝ) / 200) := Real.exp_pos _
    have h1 : (m : ℝ) ^ 3 * (32 * (Real.exp ((m : ℝ) / 200))⁻¹) =
        32 * (m : ℝ) ^ 3 / Real.exp ((m : ℝ) / 200) := by ring
    rw [h1, div_le_div_iff₀ hpos (by norm_num)]
    linarith only [hexp_m]
  exact hprod.trans hfin

#print axioms mid_arc_integral_bound_20k
#print axioms high_arc_integral_bound_20k
end
end Swarm.BBFM7.GlobalQuarticDamping
