import Swarm.Contributions.BBFM7VariationBoundary
import Swarm.Contributions.BBFM7StructuralReduction

/-!
# Center case of the mixed slope obstruction

The two exact recurrence summands have the same symmetric center.  At that
center reflection makes the two slope-discrepancy factors negatives of one
another, so the mixed slope inequality is unconditional.  The remaining
slope input is therefore needed only strictly below the center.
-/

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.CenterSlope

/-- At the exact center, reflection makes the two slope-discrepancy factors
opposite signs.  Consequently the slope-proximity inequality is automatic
whenever both inputs have the same symmetric shape center. -/
theorem slope_proximity_center (A B : ℤ[X]) (c : ℕ) (hc : 1 ≤ c)
    (hAsh : HasShape A (2 * c)) (hBsh : HasShape B (2 * c)) :
    2 * (A.coeff (c - 1) * B.coeff c - B.coeff (c - 1) * A.coeff c) *
        (B.coeff (c + 1) * A.coeff c - A.coeff (c + 1) * B.coeff c) ≤
      (A.coeff c) ^ 2 * ((B.coeff c) ^ 2 - B.coeff (c - 1) * B.coeff (c + 1)) := by
  have hcA : A.coeff (c + 1) = A.coeff (c - 1) := by
    have h := hAsh.symm (c + 1) (by omega)
    rwa [show 2 * c - (c + 1) = c - 1 by omega] at h
  have hcB : B.coeff (c + 1) = B.coeff (c - 1) := by
    have h := hBsh.symm (c + 1) (by omega)
    rwa [show 2 * c - (c + 1) = c - 1 by omega] at h
  have hB : B.coeff (c - 1) * B.coeff (c + 1) ≤ (B.coeff c) ^ 2 :=
    Swarm.BBFM7Structural.coefficientLC_center_of_shape B c hc hBsh
  rw [hcB] at hB
  rw [hcA, hcB]
  have hleft :
      2 * (A.coeff (c - 1) * B.coeff c - B.coeff (c - 1) * A.coeff c) *
          (B.coeff (c - 1) * A.coeff c - A.coeff (c - 1) * B.coeff c) ≤ 0 := by
    have hsq : 0 ≤ (A.coeff (c - 1) * B.coeff c - B.coeff (c - 1) * A.coeff c) ^ 2 :=
      sq_nonneg _
    nlinarith
  have hright :
      0 ≤ (A.coeff c) ^ 2 * ((B.coeff c) ^ 2 - B.coeff (c - 1) * B.coeff (c - 1)) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hB)
  exact hleft.trans hright

/-- The central index of the exact slope-proximity obligation is proved
unconditionally for the literal recurrence summands. -/
theorem slope_proximity_center_source (m : ℕ) (hm : 50 ≤ m) :
    let A := jump (m - 1) * numB (2 * (m - 1))
    let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
    let c := center (2 * m)
    2 * (A.coeff (c - 1) * B.coeff c - B.coeff (c - 1) * A.coeff c) *
        (B.coeff (c + 1) * A.coeff c - A.coeff (c + 1) * B.coeff c) ≤
      (A.coeff c) ^ 2 * ((B.coeff c) ^ 2 - B.coeff (c - 1) * B.coeff (c + 1)) := by
  let A := jump (m - 1) * numB (2 * (m - 1))
  let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
  let c := center (2 * m)
  have hs := source_recurrence_summands_shape (m - 1) (by omega)
  have hAsh : HasShape A (2 * c) := by
    dsimp [A, c]
    simpa only [show 2 * (m - 1) + 2 = 2 * m by omega] using hs.1
  have hBsh : HasShape B (2 * c) := by
    dsimp [B, c]
    simpa only [show 2 * (m - 1) + 2 = 2 * m by omega,
      show m - 1 + 1 = m by omega] using hs.2
  change 2 * (A.coeff (c - 1) * B.coeff c - B.coeff (c - 1) * A.coeff c) *
      (B.coeff (c + 1) * A.coeff c - A.coeff (c + 1) * B.coeff c) ≤
    (A.coeff c) ^ 2 * ((B.coeff c) ^ 2 - B.coeff (c - 1) * B.coeff (c + 1))
  have hcpos : 1 ≤ c := by
    dsimp [c]
    have hw := center_window (2 * m) (by omega)
    omega
  exact slope_proximity_center A B c hcpos hAsh hBsh

/-- The residual-PC terminal route with the mixed slope input compressed to
the strict lower interior. -/
theorem revisedConjecture7_of_residualPC_and_strictSlope
    (hres : ∀ m : ℕ, 50 ≤ m →
      PowerConcave (4 * (m : ℤ) - 2) (residual (2 * (m - 1))))
    (hslope : ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k < center (2 * m) →
      let A := jump (m - 1) * numB (2 * (m - 1))
      let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
      2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
          (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
        (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1))) :
    BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7.ResidualSlopeReduction.revisedConjecture7_of_residualPC_and_slope hres
  intro m hm k hk1 hk
  by_cases hlt : k < center (2 * m)
  · exact hslope m hm k hk1 hlt
  · have hk_eq : k = center (2 * m) := by omega
    subst k
    exact slope_proximity_center_source m hm

/-- Corrected-source variation control together with strict-interior slope
proximity suffices for the registered conjecture; the reflected center is not
part of the remaining slope input. -/
theorem revisedConjecture7_of_variation_and_strictSlope
    (hv : ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ,
      2 * k ≤ 2 * center (2 * (m - 1)) - 1 →
      Swarm.BBFM7.ReverseBernoulli.VariationBudget (4 * (m : ℤ) - 2)
        ((1 + X) * residual (2 * (m - 1))) k)
    (hslope : ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k < center (2 * m) →
      let A := jump (m - 1) * numB (2 * (m - 1))
      let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
      2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
          (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
        (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1))) :
    BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7.VariationSlopeReduction.revisedConjecture7_of_variation_and_slope
  constructor
  · exact hv
  · intro m hm k hk1 hk
    by_cases hlt : k < center (2 * m)
    · exact hslope m hm k hk1 hlt
    · have hk_eq : k = center (2 * m) := by omega
      subst k
      exact slope_proximity_center_source m hm

/-- The compressed terminal frontier after the boundary and reflected-center
cases: interior negative variation of the corrected source, together with
strict-interior slope proximity. -/
def InteriorNegativeVariationAndStrictSlopeObstructions : Prop :=
  (∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k →
    2 * k ≤ 2 * center (2 * (m - 1)) - 1 →
    Swarm.BBFM7.VariationBoundary.negVariation
      (Swarm.BBFM7.ReverseBernoulli.polyGap (4 * (m : ℤ) - 2)
        ((1 + X) * residual (2 * (m - 1)))) k ≤
      Swarm.BBFM7.ReverseBernoulli.polyGap (4 * (m : ℤ) - 2)
        ((1 + X) * residual (2 * (m - 1))) k) ∧
  (∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k < center (2 * m) →
    let A := jump (m - 1) * numB (2 * (m - 1))
    let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
    2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
        (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
      (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1)))

/-- The registered conjecture follows from the two strict-interior
quantitative families.  This is a reduction, not a terminal proof. -/
theorem revisedConjecture7_of_interiorNegativeVariation_and_strictSlope
    (h : InteriorNegativeVariationAndStrictSlopeObstructions) :
    BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7.VariationBoundary.revisedConjecture7_of_negativeVariation_and_slope
  constructor
  · exact h.1
  · intro m hm k hk1 hk
    by_cases hlt : k < center (2 * m)
    · exact h.2 m hm k hk1 hlt
    · have hk_eq : k = center (2 * m) := by omega
      subst k
      exact slope_proximity_center_source m hm

#print axioms slope_proximity_center_source
#print axioms revisedConjecture7_of_residualPC_and_strictSlope
#print axioms revisedConjecture7_of_variation_and_strictSlope
#print axioms revisedConjecture7_of_interiorNegativeVariation_and_strictSlope

end Swarm.BBFM7.CenterSlope
