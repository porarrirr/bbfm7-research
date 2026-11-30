import Swarm.Contributions.BBFM7VariationSlopeReduction
import BBFM.Binary.SourceEdge

/-!
# Boundary case of the corrected-source variation obstruction

The reverse-Bernoulli variation budget is automatic at `k = 0` whenever the
first corrected-source gap is positive.  For `(1+X)*residual (2*r)`, positivity
follows from the exact first-moment balance: the first coefficient is less than
`4*r` times the constant coefficient, which is enough to dominate the explicit
reverse-Bernoulli envelope at parameter `4*r+2`.

The resulting terminal reduction removes the boundary index from the first
family in `VariationAndSlopeObstructions`, leaving only interior variation
indices and slope proximity.
-/

open Polynomial BinaryResearch Finset
namespace Swarm.BBFM7.VariationBoundary
open Swarm.BBFM7.ReverseBernoulli

theorem variationBudget_zero_of_gap_pos (p : ℤ) (P : ℤ[X])
    (h : 0 < polyGap p P 0) : VariationBudget p P 0 := by
  unfold polyGap gap envSeq at h
  simp [back] at h
  unfold VariationBudget polyGap variation diff back gap envSeq
  simp [back]
  rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
  linarith

lemma envelope_lt_left_of_ratio (p x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hp : 2 < p)
    (hr : y < (p - 2) * x) : envelope p x y < x := by
  have hxy : 0 < x+y := add_pos hx hy
  have hp2 : 0 < p-2 := sub_pos.mpr hp
  have hsq : (x-y)^2 < (x+y)^2 := by nlinarith [mul_pos hx hy]
  have hcore : y*(x-y)^2 < (p-2)*x*(x+y)^2 := by
    calc
      y*(x-y)^2 < y*(x+y)^2 := mul_lt_mul_of_pos_left hsq hy
      _ < ((p-2)*x)*(x+y)^2 := mul_lt_mul_of_pos_right hr (pow_pos hxy 2)
  unfold envelope
  have hdef : x - (x*y/(x+y)+x*y*(x-y)^2/((p-2)*(x+y)^3)) =
      x^2/(x+y) - x*y*(x-y)^2/((p-2)*(x+y)^3) := by
    field_simp [ne_of_gt hxy]
    ring
  have hpos : 0 < x^2/(x+y) - x*y*(x-y)^2/((p-2)*(x+y)^3) := by
    have hmul : x*y*(x-y)^2 < x^2*(p-2)*(x+y)^2 := by
      calc
        x*y*(x-y)^2 = x*(y*(x-y)^2) := by ring
        _ < x*((p-2)*x*(x+y)^2) := mul_lt_mul_of_pos_left hcore hx
        _ = x^2*(p-2)*(x+y)^2 := by ring
    have hdiv := div_lt_div_of_pos_right hmul (mul_pos hp2 (pow_pos hxy 3))
    have heq : x^2/(x+y) = x^2*(p-2)*(x+y)^2/((p-2)*(x+y)^3) := by
      field_simp [ne_of_gt hxy,ne_of_gt hp2]
    rw [heq]
    linarith
  nlinarith

theorem corrected_variation_budget_zero (r : ℕ) (hr : 2 ≤ r) :
    VariationBudget (4*(r : ℤ)+2) ((1+X)*residual (2*r)) 0 := by
  let P : ℤ[X] := (1+X)*residual (2*r)
  have hcen : 1 < center (2*r) := by rw [center_double]; omega
  have h1 : P.coeff 1 = (numB (2*r)).coeff 1 := by
    dsimp [P]
    exact (numB_coeff_off_center (2*r) 1 (by omega)).symm
  have hsumpos : 0 < ∑ j ∈ range (2*r), b j := by
    apply sum_pos
    · intro j hj; exact b_pos j
    · exact ⟨0, mem_range.mpr (by omega)⟩
  have hb := b_pos (2*r)
  have hbal := first_balance_even r
  have hstrong : (numB (2*r)).coeff 1 < (2*(r:ℤ))*b (2*r) := by
    linarith
  have hweak : (numB (2*r)).coeff 1 < (4*(r:ℤ))*b (2*r) := by
    nlinarith
  apply variationBudget_zero_of_gap_pos
  unfold polyGap gap envSeq
  simp [back]
  rw [residual_coeff_zero (2*r) (by omega), h1]
  have hwR : ((numB (2*r)).coeff 1 : ℝ) < (4*(r : ℝ))*(b (2*r) : ℝ) := by
    exact_mod_cast hweak
  have hratio : ((numB (2*r)).coeff 1 : ℝ) <
      (4*(r : ℝ)+2-2)*(b (2*r) : ℝ) := by
    rw [show 4*(r : ℝ)+2-2=4*(r : ℝ) by ring]
    exact hwR
  have hx : (0:ℝ) < b (2*r) := by exact_mod_cast hb
  have hy : (0:ℝ) < (numB (2*r)).coeff 1 := by
    have hi : 0 < (numB (2*r)).coeff 1 := numB_coeff_pos (2*r) (by omega) 1 (by omega)
    exact_mod_cast hi
  have hpz : (2:ℤ) < 4*(r:ℤ)+2 := by omega
  exact envelope_lt_left_of_ratio _ _ _ hx hy (by exact_mod_cast hpz) hratio

theorem terminal_variation_budget_zero (m : ℕ) (hm : 50 ≤ m) :
    VariationBudget (4*(m : ℤ)-2) ((1+X)*residual (2*(m-1))) 0 := by
  have hr : 2 ≤ m-1 := by omega
  have h := corrected_variation_budget_zero (m-1) hr
  have hp : (4*((m-1 : ℕ) : ℤ)+2)=4*(m : ℤ)-2 := by omega
  rwa [hp] at h

#print axioms corrected_variation_budget_zero
#print axioms terminal_variation_budget_zero

def InteriorVariationAndSlopeObstructions : Prop :=
  (∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k →
    2 * k ≤ 2 * center (2 * (m - 1)) - 1 →
    VariationBudget (4 * (m : ℤ) - 2) ((1 + X) * residual (2 * (m - 1))) k) ∧
  (∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ center (2 * m) →
    let A := jump (m - 1) * numB (2 * (m - 1))
    let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
    2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
        (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
      (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1)))

theorem revisedConjecture7_of_interior_variation_and_slope
    (h : InteriorVariationAndSlopeObstructions) : BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7.VariationSlopeReduction.revisedConjecture7_of_variation_and_slope
  constructor
  · intro m hm k hk
    by_cases hk0 : k=0
    · subst k
      exact terminal_variation_budget_zero m hm
    · exact h.1 m hm k (by omega) hk
  · exact h.2

#print axioms revisedConjecture7_of_interior_variation_and_slope

end Swarm.BBFM7.VariationBoundary
