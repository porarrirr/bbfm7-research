import BBFM.Binary.Results
import Mathlib.Tactic

namespace Swarm.BBFM7.ShiftedUnitSaddle

/-- The exact top-lag shift coefficient has a first/second moment
cancellation. No assumption of an exactly geometric distribution is used. -/
theorem unit_shift_budget (z : ℝ) (hz : 0 ≤ z) :
    let a := 2 * (z/(1+z) - z^2/(1+z^2))
    let r := (1+z^2)/(1+z)^2
    a*(1+r) ≤ 2*(1-r) := by
  dsimp
  have h1 : 0 < 1+z := by linarith
  have h2 : 0 < 1+z^2 := by positivity
  have he :
      2*(1-(1+z^2)/(1+z)^2) -
        (2*(z/(1+z)-z^2/(1+z^2)))*(1+(1+z^2)/(1+z)^2) =
      4*z^2*(2*z^2+z+1)/((1+z)^3*(1+z^2)) := by
    field_simp [ne_of_gt h1, ne_of_gt h2]
    ring
  have hp : 0 ≤ 4*z^2*(2*z^2+z+1)/((1+z)^3*(1+z^2)) := by
    positivity
  linarith

/-- If the top lag tail contracts by r, its uncentered first and second
moments obey the stated relation. The algebra below converts that
relation into a centered square bound without losing the mean term. -/
theorem shifted_second_moment (a r M₁ M₂ : ℝ)
    (ha : 0 ≤ a) (hr : r < 1) (hm : 0 ≤ M₁)
    (hgeo : (1-r)*M₂ ≤ (1+r)*M₁)
    (hshift : a*(1+r) ≤ 2*(1-r)) :
    a^2*M₂ - 2*a*M₁ + 1 ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left hgeo (sq_nonneg a)
  have h' := mul_le_mul_of_nonneg_right hshift (mul_nonneg ha hm)
  have he : (1-r)*(a^2*M₂) ≤ (1-r)*(2*a*M₁) := by
    nlinarith only [h, h']
  have hpos : 0 < 1-r := by linarith
  have hf : a^2*M₂ ≤ 2*a*M₁ := by
    by_contra! hn
    have hp := mul_lt_mul_of_pos_left hn hpos
    exact (not_lt_of_ge he) hp
  linarith

/-- Pay the relative Turan margin from the two real Fourier integrals. -/
theorem shifted_integral_ratio (g b d : ℝ) (hg : 6/5 < g)
    (hb₁ : g-21/100 ≤ b) (hb₂ : b ≤ g+21/100)
    (hd₁ : g-113/100 ≤ d) (hd₂ : d ≤ g+113/100) :
    0 < b ∧ b/21 ≤ d ∧ d ≤ 3*b := by
  constructor
  · linarith
  constructor <;> linarith

/-- Scalar edge budget with the exact geometric ratio retained. -/
theorem sharper_edge_budget (u t : ℝ)
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (ht : 0 ≤ t)
    (h : 8*t ≤ u) :
    0 ≤ 1-3*t ∧ 1-u ≤ (1-u/4)*(1-3*t)^2 := by
  constructor
  · linarith
  have h₁ : 1-6*t ≤ (1-3*t)^2 := by
    nlinarith only [sq_nonneg t]
  have hp : 0 ≤ 1-u/4 := by linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp
  have h₃ : 1-u ≤ (1-u/4)*(1-6*t) := by
    nlinarith only [h, mul_nonneg hu ht]
  exact h₃.trans h₂

end Swarm.BBFM7.ShiftedUnitSaddle

#print axioms Swarm.BBFM7.ShiftedUnitSaddle.unit_shift_budget
#print axioms Swarm.BBFM7.ShiftedUnitSaddle.shifted_second_moment
#print axioms Swarm.BBFM7.ShiftedUnitSaddle.shifted_integral_ratio
#print axioms Swarm.BBFM7.ShiftedUnitSaddle.sharper_edge_budget
