import Swarm.Contributions.BBFM7JointLiteralPayoff

/-! Exact multilevel exponential change of measure for the literal
normalized binary path law.  The new ratios are positive but need not
be at most one.  No independence of actual lags is used. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.JointAngularTilt
open SourcePathKernel.JointMoments SourcePathKernel.JointMoments.AggregateLoss
open LiteralDyadicPaths AdaptivePhase JointLiteralPayoff

noncomputable section

def tiltWeights (r C : ℕ → ℝ) (w : ℕ) : ℝ :=
  r w * Real.exp (C w)

private lemma ratio_pos (z : ℝ) (hz : 0 ≤ z) (w : ℕ) :
    0 < tiltRatio z w := by
  unfold tiltRatio
  positivity

private lemma tilt_square (z : ℝ) (w : ℕ) :
    (z^w)^2 = z^(2*w) := by
  rw [← pow_mul, Nat.mul_comm w 2]

/-- Exact weighted transport for an arbitrary payoff of a SECOND
additive lag functional, even when C has mixed signs. Both functionals
are evaluated on the same actual path. -/
theorem joint_exp_payoff (z : ℝ) (hz : 0 ≤ z)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (C B : ℕ → ℝ) (F : ℝ → ℝ) (x y : ℝ) :
    cutMass (tiltRatio z) d m b a w *
      jointExpect d m a b (z^w) (fun l =>
        Real.exp (lagTotal C d w l y) * F (lagTotal B d w l x)) =
      Real.exp y * actualLagPay (tiltWeights (tiltRatio z) C) B F d m b a w x := by
  induction d generalizing m a b w x y with
  | zero => simp [cutMass, jointExpect, lagTotal, actualLagPay]
  | succ d ih =>
    have hd' : m/2 < 2^d := by rw [pow_succ] at hd; omega
    have hC := literal_cut_pos (tiltRatio z) (ratio_pos z hz) (d+1) m b a w hb
    rw [jointExpect, conditional_literal z hz d m a b w hd' ha hb,
      mul_comm (cutMass (tiltRatio z) (d+1) m b a w),
      div_mul_cancel₀ _ hC.ne', actualLagPay, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hidx : b+j ≤ m := by omega
    have hlag : m-(m-(b+j)) = b+j := by omega
    let L := m-(b+j)
    have h := ih (m := m/2) (a := (b+j)/2) (b := 0) (w := 2*w)
      (x := x+B w*(L:ℝ)) (y := y+C w*(L:ℝ))
      hd' (by omega) (by omega)
    rw [cutMass_zero_lo] at h
    simp only [lagTotal, consLag, hlag, tilt_square]
    rw [mul_assoc]
    change (tiltRatio z w)^L *
        (LiteralDyadicPaths.mass (tiltRatio z) d (m/2) ((b+j)/2) (2*w) *
          jointExpect d (m/2) ((b+j)/2) 0 (z^(2*w)) (fun tail =>
            Real.exp (lagTotal C d (2*w) tail (y+C w*(L:ℝ))) *
              F (lagTotal B d (2*w) tail (x+B w*(L:ℝ))))) =
      Real.exp y * ((tiltWeights (tiltRatio z) C w)^L *
        actualLagPay (tiltWeights (tiltRatio z) C) B F d (m/2) 0
          ((b+j)/2) (2*w) (x+B w*(L:ℝ)))
    -- The conditional normalizer cancels the actual continuation mass.
    rw [h, Real.exp_add, exp_nat_mul, tiltWeights, mul_pow]
    ring

/-- The exact partition-function ratio, including all multilevel
correlations and arbitrary initial exponent. -/
theorem joint_exp_ratio (z : ℝ) (hz : 0 ≤ z)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (C : ℕ → ℝ) (y : ℝ) :
    jointExpect d m a b (z^w) (fun l => Real.exp (lagTotal C d w l y)) =
      Real.exp y * cutMass (tiltWeights (tiltRatio z) C) d m b a w /
        cutMass (tiltRatio z) d m b a w := by
  have hC := literal_cut_pos (tiltRatio z) (ratio_pos z hz) d m b a w hb
  have h := joint_exp_payoff z hz d m a b w hd ha hb C (fun _ => 0)
    (fun _ => 1) 0 y
  simp only [mul_one, actualLagPay_const_one] at h
  apply (eq_div_iff hC.ne').2
  calc
    _ = cutMass (tiltRatio z) d m b a w *
      jointExpect d m a b (z^w) (fun l => Real.exp (lagTotal C d w l y)) := by ring
    _ = _ := h

/-- Exact weighted arbitrary payoff in normalized form. -/
theorem joint_exp_payoff_div (z : ℝ) (hz : 0 ≤ z)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (C B : ℕ → ℝ) (F : ℝ → ℝ) (x y : ℝ) :
    jointExpect d m a b (z^w) (fun l =>
      Real.exp (lagTotal C d w l y)*F (lagTotal B d w l x)) =
      Real.exp y * actualLagPay (tiltWeights (tiltRatio z) C) B F d m b a w x /
        cutMass (tiltRatio z) d m b a w := by
  have hC := literal_cut_pos (tiltRatio z) (ratio_pos z hz) d m b a w hb
  apply (eq_div_iff hC.ne').2
  rw [mul_comm]
  exact joint_exp_payoff z hz d m a b w hd ha hb C B F x y

/-- Weighted adverse positive part, paid by the exact weighted quadratic.
This is an actual-path inequality, not Cauchy--Schwarz on separate
damping and displacement bounds. The tilted ratio may exceed one. -/
theorem weighted_adverse (z : ℝ) (hz : 0 ≤ z)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (C B : ℕ → ℝ) (x y S t : ℝ) (ht : 0 < t) :
    (4*t)*jointExpect d m a b (z^w) (fun l =>
      Real.exp (lagTotal C d w l y)*max 0 (lagTotal B d w l x-S)) ≤
      Real.exp y * actualLagPay (tiltWeights (tiltRatio z) C) B
        (fun u => (u-(S-t))^2) d m b a w x /
        cutMass (tiltRatio z) d m b a w := by
  rw [← joint_scale d m a b ha (z^w) (pow_nonneg hz w)]
  calc
    _ ≤ jointExpect d m a b (z^w) (fun l =>
        Real.exp (lagTotal C d w l y)*(lagTotal B d w l x-(S-t))^2) := by
      apply joint_mono d m a b ha (z^w) (pow_nonneg hz w)
      intro l
      calc
        _ = Real.exp (lagTotal C d w l y)*
            ((4*t)*max 0 (lagTotal B d w l x-S)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (adverse_quadratic _ S t ht)
          (Real.exp_pos _).le
    _ = _ := joint_exp_payoff_div z hz d m a b w hd ha hb C B
      (fun u => (u-(S-t))^2) x y

end
end Swarm.BBFM7.JointAngularTilt
