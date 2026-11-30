import Swarm.Contributions.BBFM7GeometricPower
import Swarm.Contributions.BBFM7DoublePC
import Swarm.Contributions.BBFM7ResidualSlopeReduction
import BBFM.Binary.BlockMonotonicity
import Swarm.Contributions.BBFM7StructuralReduction

open Polynomial Finset BinaryShape BinaryResearch

namespace Swarm.BBFM7DoublePCStructure

/-- The geometric summand is exactly the sum of all lower unrolled source blocks. -/
theorem geometric_eq_lower_blocks (m : ℕ) (hm : 1 ≤ m) :
    jump (m - 1) * numB (2 * (m - 1)) =
      ∑ i ∈ range m, sourceBlock m i := by
  have hp := sourceBlock_prefix m (m - 1) (by omega)
  have htail : tailFactor m (m - 1) = jump (m - 1) := by
    unfold tailFactor
    have hI : Ico (m - 1) m = {m - 1} := by
      ext x
      simp only [mem_Ico, mem_singleton]
      omega
    rw [hI, prod_singleton]
  rw [htail, show m - 1 + 1 = m by omega] at hp
  exact hp.symm

/-- The top unrolled block is exactly the smoothing summand. -/
theorem smoothing_eq_top_block (m : ℕ) :
    (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2) = sourceBlock m m := by
  rw [sourceBlock, tailFactor_self, one_mul]

/-- Every lower block is coefficientwise below the top block. -/
theorem lower_block_le_top (m i : ℕ) (hi : i ≤ m) (k : ℕ) :
    (sourceBlock m i).coeff k ≤ (sourceBlock m m).coeff k := by
  have chain : ∀ d : ℕ, i + d ≤ m →
      (sourceBlock m i).coeff k ≤ (sourceBlock m (i + d)).coeff k := by
    intro d
    induction d with
    | zero =>
        intro hid
        exact le_rfl
    | succ d ih =>
        intro hid
        exact (ih (by omega)).trans (sourceBlock_mono m (i + d) (by omega) k)
  have hm : i + (m - i) = m := by omega
  have hchain := chain (m - i) (by omega)
  rwa [hm] at hchain

/-- Aggregating the coefficientwise block order gives a uniform mass comparison
between the geometric summand and the smoothing block.  This is only a mass
bound, not the slope synchronization needed for the mixture theorem. -/
theorem geometric_coeff_le_mul_smoothing (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    (jump (m - 1) * numB (2 * (m - 1))).coeff k ≤
      (m : ℤ) * ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff k := by
  rw [geometric_eq_lower_blocks m hm, smoothing_eq_top_block]
  rw [finsetSum_coeff]
  calc
    (∑ x ∈ range m, (sourceBlock m x).coeff k) ≤
        ∑ _x ∈ range m, (sourceBlock m m).coeff k := by
          apply sum_le_sum
          intro x hx
          have hxm : x < m := Finset.mem_range.mp hx
          exact lower_block_le_top m x (by omega) k
    _ = (m : ℤ) * (sourceBlock m m).coeff k := by simp

/-- At the exact center, reflection makes the two slope-discrepancy factors
opposite signs.  Consequently the slope-proximity inequality is automatic
whenever the smoothing block is locally log-concave at the center. -/
theorem slope_proximity_center (A B : ℤ[X]) (c : ℕ) (hc : 1 ≤ c)
    (hAsh : HasShape A (2 * c)) (hBsh : HasShape B (2 * c)) :
    2 * (A.coeff (c - 1) * B.coeff c - B.coeff (c - 1) * A.coeff c) *
        (B.coeff (c + 1) * A.coeff c - A.coeff (c + 1) * B.coeff c) ≤
      (A.coeff c) ^ 2 * ((B.coeff c) ^ 2 - B.coeff (c - 1) * B.coeff (c + 1)) := by
  have hcA : A.coeff (c + 1) = A.coeff (c - 1) := by
    have h := hAsh.symm (c + 1) (by omega)
    rw [show 2 * c - (c + 1) = c - 1 by omega] at h
    exact h
  have hcB : B.coeff (c + 1) = B.coeff (c - 1) := by
    have h := hBsh.symm (c + 1) (by omega)
    rw [show 2 * c - (c + 1) = c - 1 by omega] at h
    exact h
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
      0 ≤ (A.coeff c) ^ 2 * ((B.coeff c) ^ 2 - B.coeff (c - 1) * B.coeff (c - 1)) := by
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hB)
  exact hleft.trans hright

/-- The central index of the exact slope-proximity obligation is proved
unconditionally.  Thus the open inequality is needed only in the strict
lower interior `k < center (2*m)`. -/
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
  have hcen := center_window (2 * m) (by omega)
  exact slope_proximity_center A B c (by omega) hAsh hBsh

/-- The first-residual transfer plus reflection at the center compresses the
mixed slope-proximity obstruction to the strict lower interior.  Unlike the
mass comparison above, this is a terminal-route reduction: no quantitative
slope inequality is required at the reflected center itself. -/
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

#print axioms revisedConjecture7_of_residualPC_and_strictSlope

end Swarm.BBFM7DoublePCStructure
