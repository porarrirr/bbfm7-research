import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Scalar certificates for the relative advance-curvature argument

The source-level transport calculation is in
`research/BBFM7/notes/advance-curvature-payment.md`.
This file isolates its division-free algebra. It does not assert the
source-level transport theorem or the main conjecture.
-/

namespace Swarm.BBFM7.AdvanceCurvature

/-- The two neighboring raw binomial wedges pay for the middle wedge.
The positive factors are the products of adjacent binomial indices. -/
theorem interior_wedge_budget
    (x y l w r : ℝ)
    (hx : 0 < x) (hy : 0 < y)
    (hl : 0 ≤ l) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hL : x * w ≤ 4 * y * l) (hR : y * w ≤ 4 * x * r) :
    w ≤ 2 * (l + r) := by
  have h := mul_le_mul hL hR (mul_nonneg hy.le hw)
    (show 0 ≤ 4 * y * l by positivity)
  have h' : (x * y) * w^2 ≤ (x * y) * (16*l*r) := by
    calc
      (x*y)*w^2 = (x*w)*(y*w) := by ring
      _ ≤ (4*y*l)*(4*x*r) := h
      _ = (x*y)*(16*l*r) := by ring
  have hs := (mul_le_mul_iff_right₀ (mul_pos hx hy)).mp h'
  by_contra! hn
  have hp := mul_pos (show 0 < w - 2*(l+r) by linarith)
    (show 0 < w + 2*(l+r) by linarith)
  nlinarith only [hs, hp, sq_nonneg (l-r)]

/-- After summing the cut budgets, the three posterior-flux terms have
a uniform relative curvature bound. X is the cross determinant of H. -/
theorem aggregate_flux_budget
    (a b c d L M R X : ℝ)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcb : c ≤ 3*b) (hdc : d ≤ 3*c)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R) (_hX : 0 ≤ X)
    (hLX : L ≤ X) (hRX : R ≤ X) (hMLR : M ≤ 5*(L+R)) :
    c*(c+d)*L + (a+b)*(c+d)*M + b*(a+b)*R ≤ 94*b*c*X := by
  have hcd : c+d ≤ 12*b := by linarith
  have hab' : a+b ≤ 2*b := by linarith
  have hcd' : c+d ≤ 4*c := by linarith
  have hab'' : a+b ≤ 2*c := by linarith
  have hMX : M ≤ 10*X := by linarith
  have h1 : c*(c+d)*L ≤ 12*b*c*X := by
    calc
      c*(c+d)*L = c*((c+d)*L) := by ring
      _ ≤ c*((12*b)*X) := mul_le_mul_of_nonneg_left
        (mul_le_mul hcd hLX hL (by positivity)) hc
      _ = 12*b*c*X := by ring
  have h2 : (a+b)*(c+d)*M ≤ 80*b*c*X := by
    calc
      (a+b)*(c+d)*M ≤ (2*b)*(4*c)*(10*X) :=
        mul_le_mul (mul_le_mul hab' hcd' (by positivity) (by positivity))
          hMX hM (by positivity)
      _ = 80*b*c*X := by ring
  have h3 : b*(a+b)*R ≤ 2*b*c*X := by
    calc
      b*(a+b)*R = b*((a+b)*R) := by ring
      _ ≤ b*((2*c)*X) := mul_le_mul_of_nonneg_left
        (mul_le_mul hab'' hRX hR (by positivity)) hb
      _ = 2*b*c*X := by ring
  linarith only [h1,h2,h3]

/-- Exact normalized two-component curvature identity. -/
theorem mixture_curvature
    (α β uA vA uB vB : ℝ) (h : α+β=1) :
    1-(α*uA+β*uB)*(α*vA+β*vB) =
      α*(1-uA*vA)+β*(1-uB*vB)-α*β*(uA-uB)*(vB-vA) := by
  have h' : β = 1-α := by linarith
  rw [h']
  ring

/-- Difference of component curvatures controls the forward-ratio
difference when combined with the mixed-slope budget. -/
theorem ratio_difference_identity (uA vA uB vB : ℝ) :
    uB*(vB-vA)^2 =
      (vB-vA)*((1-uA*vA)-(1-uB*vB)) +
      vA*(uA-uB)*(vB-vA) := by
  ring

/-- Small component curvature case: no division by a possibly vanishing
component curvature. The forward ratios are bounded by T. -/
theorem small_component_drift
    (T x y uB vA vB da db : ℝ)
    (hT : 0 ≤ T) (hvA : 0 ≤ vA) (hvB : 0 ≤ vB)
    (hA : vA ≤ T) (hB : vB ≤ T) (hy : |y| ≤ T)
    (hda : 0 ≤ da) (hdb : 0 ≤ db) (hsmall : db ≤ 1/2)
    (hcomp : uB*vB = 1-db)
    (hid : uB*y^2 = y*(da-db)+vA*x*y)
    (hmix : 2*x*y ≤ db) :
    y^2 ≤ T^2*(2*da+3*db) := by
  have habs : y*(da-db) ≤ |y| * (da+db) := by
    by_cases h : 0 ≤ y
    · rw [abs_of_nonneg h]
      nlinarith only [mul_nonneg h hdb]
    · rw [abs_of_neg (lt_of_not_ge h)]
      nlinarith only [mul_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))) hda]
  have hmix' : x*y ≤ db/2 := by linarith
  have hmain : uB*y^2 ≤ |y| * (da+db)+vA*(db/2) := by
    have hh := mul_le_mul_of_nonneg_left hmix' hvA
    nlinarith only [hid,habs,hh]
  have hpay := mul_le_mul_of_nonneg_left hmain hvB
  have h1 : vB * |y| ≤ T^2 := by
    calc
      vB * |y| ≤ T*T := mul_le_mul hB hy (abs_nonneg _) hT
      _ = T^2 := by ring
  have h2 : vB * vA ≤ T^2 := by
    calc
      vB * vA ≤ T*T := mul_le_mul hB hA hvA hT
      _ = T^2 := by ring
  have h3 := mul_le_mul_of_nonneg_right h1 (add_nonneg hda hdb)
  have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ db/2 by positivity)
  have h5 := mul_le_mul_of_nonneg_right
    (show (1:ℝ)/2 ≤ 1-db by linarith) (sq_nonneg y)
  have h6 : vB*(uB*y^2) = (1-db)*y^2 := by
    calc
      vB*(uB*y^2) = (uB*vB)*y^2 := by ring
      _ = (1-db)*y^2 := by rw [hcomp]
  nlinarith only [hpay,h3,h4,h5,h6]

/-- Weight the component drift by the actual mixing fractions. This
converts a component-curvature estimate into an estimate using the
curvature of the whole lower row. -/
theorem weighted_small_drift (α β T y da db dq : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α+β=1)
    (hda : 0 ≤ da) (hdb : 0 ≤ db)
    (hQ : α*da+β*db/2 ≤ dq)
    (hy : y^2 ≤ T^2*(2*da+3*db)) :
    (α*β*y)^2 ≤ 6*T^2*α*β*dq := by
  have ha1 : α ≤ 1 := by linarith
  have hb1 : β ≤ 1 := by linarith
  have h1 : α*β*da ≤ α*da := by
    have hh := mul_le_mul_of_nonneg_right hb1 (mul_nonneg hα hda)
    nlinarith only [hh]
  have h2 : α*β*db ≤ β*db := by
    have hh := mul_le_mul_of_nonneg_right ha1 (mul_nonneg hβ hdb)
    nlinarith only [hh]
  have h3 : α*β*(2*da+3*db) ≤ 6*dq := by
    nlinarith only [h1,h2,hQ,mul_nonneg hα hda]
  calc
    (α*β*y)^2 = (α*β)^2*y^2 := by ring
    _ ≤ (α*β)^2*(T^2*(2*da+3*db)) :=
      mul_le_mul_of_nonneg_left hy (sq_nonneg _)
    _ = (T^2*α*β)*(α*β*(2*da+3*db)) := by ring
    _ ≤ (T^2*α*β)*(6*dq) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 6*T^2*α*β*dq := by ring

/-- Large component curvature case: use the trivial ratio-difference
bound, so the estimate never divides by a zero backward ratio. -/
theorem weighted_large_drift (α β T y da db dq : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α+β=1)
    (hT : 0 ≤ T) (hda : 0 ≤ da) (hdb : 1/2 ≤ db)
    (hQ : α*da+β*db/2 ≤ dq) (hy : |y| ≤ T) :
    (α*β*y)^2 ≤ 6*T^2*α*β*dq := by
  have ha1 : α ≤ 1 := by linarith
  have h1 : α*β ≤ β := by
    have hh := mul_le_mul_of_nonneg_right ha1 hβ
    nlinarith only [hh]
  have h2 : β ≤ 4*dq := by
    have hh := mul_le_mul_of_nonneg_left hdb hβ
    nlinarith only [hh,hQ,mul_nonneg hα hda]
  have h3 : y^2 ≤ T^2 := by
    by_cases hy0 : 0 ≤ y
    · rw [abs_of_nonneg hy0] at hy
      have hh := mul_le_mul hy hy hy0 hT
      nlinarith only [hh]
    · rw [abs_of_neg (lt_of_not_ge hy0)] at hy
      have hh := mul_le_mul hy hy (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hy0))) hT
      nlinarith only [hh]
  have h4 : α*β ≤ 6*dq := by linarith [h1,h2]
  calc
    (α*β*y)^2 = (α*β)^2*y^2 := by ring
    _ ≤ (α*β)^2*T^2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = (T^2*α*β)*(α*β) := by ring
    _ ≤ (T^2*α*β)*(6*dq) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 6*T^2*α*β*dq := by ring

#print axioms interior_wedge_budget
#print axioms aggregate_flux_budget
#print axioms mixture_curvature
#print axioms ratio_difference_identity
#print axioms small_component_drift
#print axioms weighted_small_drift
#print axioms weighted_large_drift

end Swarm.BBFM7.AdvanceCurvature
