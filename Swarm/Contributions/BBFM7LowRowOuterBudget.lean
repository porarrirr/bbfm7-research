import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
Scalar support for the original-source low-row outer budget.
The analytic law, Gaussian integral and interval replay are separate
proof obligations. No curvature of the actual source is assumed here.
-/
open scoped BigOperators
namespace Swarm.BBFM7.LowRowOuterBudget

noncomputable def affineLag (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0
  | n+1 => (affineLag g n + 1)/2 + g (n+1)

/-- The floor-child correction has exact constant 1-2^(-i), not 1.
The upper variables may be coupled; no independence is needed here. -/
theorem lag_le_affine (l e g : ℕ → ℝ)
    (hroot : l 0 ≤ e 0) (hex : ∀ i, e i ≤ g i)
    (hstep : ∀ i, l (i+1) ≤ (l i + 1)/2 + e (i+1)) :
    ∀ i, l i ≤ affineLag g i := by
  intro i
  induction i with
  | zero => exact hroot.trans (hex 0)
  | succ i ih =>
    rw [affineLag]
    linarith only [hstep i, ih, hex (i+1)]

theorem affineLag_eq (g : ℕ → ℝ) (i : ℕ) :
    affineLag g i = 1-(1/2:ℝ)^i +
      ∑ j ∈ Finset.range (i+1), (1/2:ℝ)^(i-j)*g j := by
  induction i with
  | zero => simp [affineLag]
  | succ n ih =>
    change (affineLag g n+1)/2 + g (n+1) =
      1-(1/2:ℝ)^(n+1) +
        ∑ j ∈ Finset.range (n+1+1), (1/2:ℝ)^(n+1-j)*g j
    have he : ∑ j ∈ Finset.range (n+1), (1/2:ℝ)^(n+1-j)*g j =
        (1/2:ℝ)*(∑ j ∈ Finset.range (n+1), (1/2:ℝ)^(n-j)*g j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := by
        have hh := Finset.mem_range.mp hj
        omega
      rw [show n+1-j=n-j+1 by omega, pow_succ]
      ring
    rw [Finset.sum_range_succ, ih, he, Nat.sub_self, pow_zero, one_mul, pow_succ]
    ring

/-- Signed Gaussian curvature divided by sqrt(pi/2), with t=b². -/
noncomputable def gaussianFactor (a t : ℝ) : ℝ :=
  (1-t/a)*Real.exp (-t/(2*a))/(a*Real.sqrt a)

/-- Exact change of variance normalization. In particular we can apply the
joint bound at a/c >= 16/25 even when a < 16/25. -/
theorem gaussianFactor_scale (a t c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    gaussianFactor a t = gaussianFactor (a/c) (t/c)/(c*Real.sqrt c) := by
  have hs : Real.sqrt a = Real.sqrt (a/c)*Real.sqrt c := by
    rw [← Real.sqrt_mul (div_nonneg ha.le hc.le), div_mul_cancel₀ _ hc.ne']
  have hden : (a/c*Real.sqrt (a/c))*(c*Real.sqrt c) = a*Real.sqrt a := by
    calc
      _ = (a/c*c)*(Real.sqrt (a/c)*Real.sqrt c) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hc.ne', ← hs]
  have hratio : t/c/(a/c) = t/a := by
    field_simp [ha.ne',hc.ne']
  have harg : -(t/c)/(2*(a/c)) = -t/(2*a) := by
    field_simp [ha.ne',hc.ne']
  unfold gaussianFactor
  rw [hratio,harg,div_div,hden]

/-- Algebraic transfer of the #344 scalar joint bound to a different
reference variance. The unscaled joint bound is an explicit premise,
not a global assumption or an assertion about the actual source. -/
theorem scaled_joint_lower (a t c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hjoint : (5:ℝ)/2-(3/2)*(a/c)-(13/5)*(t/c) ≤
      gaussianFactor (a/c) (t/c)) :
    ((5:ℝ)/2-(3/2)*(a/c)-(13/5)*(t/c))/(c*Real.sqrt c) ≤
      gaussianFactor a t := by
  rw [gaussianFactor_scale a t c ha hc]
  exact div_le_div_of_nonneg_right hjoint (by positivity)

end Swarm.BBFM7.LowRowOuterBudget

#print axioms Swarm.BBFM7.LowRowOuterBudget.lag_le_affine
#print axioms Swarm.BBFM7.LowRowOuterBudget.affineLag_eq
#print axioms Swarm.BBFM7.LowRowOuterBudget.gaussianFactor_scale
#print axioms Swarm.BBFM7.LowRowOuterBudget.scaled_joint_lower
