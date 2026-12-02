import BBFM.Binary.Positivity
import BBFM.Binary.SourceCentralLCFinite
import BBFM.Binary.GeometricLC

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7Residual

/-- The length-two uniform polynomial is exactly the residual smoothing factor. -/
lemma one_add_X_eq_uniform_two : (1 + X : ℤ[X]) = uniform 2 := by
  have h := uniform_double 1
  simp [uniform] at h ⊢
  exact h

/-- Log-concavity of the signed-central residual upgrades to log-concavity of
the full binary numerator.  The two positions adjacent to the center are the
already-proved central edge cases; at the center itself symmetry and
unimodality suffice.  Every other coefficient triple is unchanged by the
central spike. -/
theorem numB_logconcave_of_residual_even (m : ℕ) (hm : 49 ≤ m)
    (hR : BinaryResearch.CoeffLogConcave (residual (2 * m))) :
    BinaryResearch.CoeffLogConcave (numB (2 * m)) := by
  let n := 2 * m
  have hn6 : 6 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hm5 : 5 ≤ m := by omega
  have hshape : HasShape (residual n) (2 * center n - 1) := by
    exact (strong_even m (by omega)).residualShape
  have hpos : ∀ k, k ≤ 2 * center n - 1 → 0 < (residual n).coeff k := by
    intro k hk
    exact residual_coeff_pos_even m hm5 k hk
  have hsm : ∀ k : ℕ, 1 ≤ k →
      ((1 + X) * residual n).coeff (k - 1) * ((1 + X) * residual n).coeff (k + 1) ≤
        (((1 + X) * residual n).coeff k) ^ 2 := by
    intro k hk
    rw [one_add_X_eq_uniform_two]
    exact BinaryLC.logconcave_uniform_mul (residual n) (2 * center n - 1) 2
      (residual_support n) hpos hR k hk
  intro k hk
  change (numB n).coeff (k - 1) * (numB n).coeff (k + 1) ≤ ((numB n).coeff k) ^ 2
  by_cases hkc1 : k = center n - 1
  · subst k
    have hc : 2 ≤ center n := by
      have := center_window n (by omega)
      omega
    have h := (source_adjacent_to_center_logconcavity_all n hn6).1
    rw [show center n - 1 - 1 = center n - 2 by omega,
      show center n - 1 + 1 = center n by omega]
    exact h
  · by_cases hkc2 : k = center n + 1
    · subst k
      have h := (source_adjacent_to_center_logconcavity_all n hn6).2
      rw [show center n + 1 - 1 = center n by omega,
        show center n + 1 + 1 = center n + 2 by omega]
      exact h
    · by_cases hkc : k = center n
      · subst k
        have hsymm : (numB n).coeff (center n + 1) = (numB n).coeff (center n - 1) := by
          have hc : 1 ≤ center n := by
            have := center_window n (by omega)
            omega
          have hs := (numB_shape n hn2).symm (center n + 1) (by
            have hsupport := (numB_shape n hn2).support
            by_cases hle : center n + 1 ≤ 2 * center n
            · exact hle
            · omega)
          rw [show 2 * center n - (center n + 1) = center n - 1 by omega] at hs
          exact hs
        have hmono : (numB n).coeff (center n - 1) ≤ (numB n).coeff (center n) := by
          have hmono := (numB_shape n hn2).mono (center n - 1) (by omega)
          simpa only [show center n - 1 + 1 = center n by omega] using hmono
        have hnonneg : 0 ≤ (numB n).coeff (center n - 1) := numB_nonneg n _
        rw [hsymm]
        nlinarith [mul_self_le_mul_self hnonneg hmono]
      · have h1 : k - 1 ≠ center n := by omega
        have h2 : k ≠ center n := hkc
        have h3 : k + 1 ≠ center n := by omega
        rw [numB_coeff_off_center n (k - 1) h1,
          numB_coeff_off_center n (k + 1) h3,
          numB_coeff_off_center n k h2]
        exact hsm k hk

#print axioms numB_logconcave_of_residual_even

end Swarm.BBFM7Residual
