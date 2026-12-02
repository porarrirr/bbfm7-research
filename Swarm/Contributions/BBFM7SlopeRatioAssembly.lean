import Swarm.Contributions.BBFM7RatioError

/-!
# Assembly of ratio envelopes into slope proximity

The real ratio estimates of `BBFM7RatioError` are converted here back into the
integer two-difference slope inequality for the exact recurrence summands.
-/

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.SlopeEnvelope Swarm.BBFM7.RatioError

namespace Swarm.BBFM7.SlopeRatioAssembly

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

noncomputable def geom (m : ℕ) : ℤ[X] := jump (m-1) * numB (2*(m-1))
noncomputable def smooth (m : ℕ) : ℤ[X] := (1+X)^(2*m) * (numB m).comp (X^2)

lemma geometric_coeff_eq_lowerMass (m j : ℕ) (hm : 1 ≤ m) :
    (geom m).coeff j = lowerMass m j := by
  unfold geom lowerMass
  rw [Swarm.BBFM7DoublePCStructure.geometric_eq_lower_blocks m hm, finsetSum_coeff]

lemma smoothing_coeff_eq_topBlock (m j : ℕ) :
    (smooth m).coeff j = (sourceBlock m m).coeff j := by
  unfold smooth
  rw [Swarm.BBFM7DoublePCStructure.smoothing_eq_top_block]

theorem slope_proximity_real_of_normalized (A0 A1 A2 B0 B1 B2 : ℝ)
    (hA0 : 0 < A0) (hA1 : 0 < A1) (hB0 : 0 < B0) (hB1 : 0 < B1)
    (hnorm : 2*(((B1/B0-A1/A0)/(A1/A0)))*(B2/B1-A2/A1) ≤
      B1/B0-B2/B1) :
    2*(A0*B1-B0*A1)*(B2*A1-A2*B1) ≤ A1^2*(B1^2-B0*B2) := by
  have ha : 0 < A1/A0 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hnorm ha.le
  have hid0 : (A1/A0)*(2*(((B1/B0-A1/A0)/(A1/A0)))*(B2/B1-A2/A1)) =
      2*(B1/B0-A1/A0)*(B2/B1-A2/A1) := by
    field_simp [ne_of_gt hA0, ne_of_gt hA1]
  have hcore : 2*(B1/B0-A1/A0)*(B2/B1-A2/A1) ≤
      (A1/A0)*(B1/B0-B2/B1) := by
    rwa [hid0] at hmul
  let F := A0^2*B0^2*(A1/A0)*(B1/B0)
  have hF : 0 < F := by dsimp [F]; positivity
  have hh := mul_le_mul_of_nonneg_left hcore hF.le
  have hidL : F*(2*(B1/B0-A1/A0)*(B2/B1-A2/A1)) =
      2*(A0*B1-B0*A1)*(B2*A1-A2*B1) := by
    dsimp [F]
    field_simp [ne_of_gt hA0,ne_of_gt hB0,ne_of_gt hA1,ne_of_gt hB1]
  have hidR : F*((A1/A0)*(B1/B0-B2/B1)) =
      A1^2*(B1^2-B0*B2) := by
    dsimp [F]
    field_simp [ne_of_gt hA0,ne_of_gt hB0,ne_of_gt hA1,ne_of_gt hB1]
  rwa [hidL,hidR] at hh

lemma ratio_scale_lower (m k : ℝ) (hk : 512 ≤ k) (hm : 1024*k ≤ m) :
    m/k ≤ (2*m-k+1)/k - 5*m/k^2 := by
  have hk0 : 0 < k := by linarith
  rw [div_le_iff₀ hk0]
  have hring : ((2*m-k+1)/k - 5*m/k^2)*k = 2*m-k+1-5*m/k := by
    field_simp [ne_of_gt hk0]
  rw [hring]
  have hsmall : 5*m/k ≤ m-k+1 := by
    rw [div_le_iff₀ hk0]
    have hs := mul_nonneg (sub_nonneg.mpr hm) (by nlinarith : 0 ≤ k-6)
    nlinarith [sq_nonneg k, hs]
  nlinarith

theorem growing_slope_proximity (m k : ℕ)
    (hk : 512 ≤ k) (hm : 1024*(k+1) ≤ m)
    (hc : 256*k^3 ≤ m^2) (htc : k+1 ≤ center (2*m))
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i)) :
    2*((geom m).coeff (k-1)*(smooth m).coeff k -
        (smooth m).coeff (k-1)*(geom m).coeff k) *
      ((smooth m).coeff (k+1)*(geom m).coeff k -
        (geom m).coeff (k+1)*(smooth m).coeff k) ≤
    ((geom m).coeff k)^2 *
      ((smooth m).coeff k^2 - (smooth m).coeff (k-1)*(smooth m).coeff (k+1)) := by
  have hm50 : 50 ≤ m := by omega
  have hk4 : 4 ≤ k := by omega
  have hkR : (512 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmR : 1024*(k : ℝ) ≤ (m : ℝ) := by
    have hh : ((1024*(k+1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at hh
    nlinarith
  have hm1R : 1024*((k : ℝ)+1) ≤ (m : ℝ) := by
    have hh : ((1024*(k+1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at hh
    exact hh
  have hcR : 256*(k : ℝ)^3 ≤ (m : ℝ)^2 := by
    have hh : ((256*k^3 : ℕ) : ℝ) ≤ ((m^2 : ℕ) : ℝ) := by exact_mod_cast hc
    simpa using hh
  let A0 : ℝ := ((geom m).coeff (k-1) : ℤ)
  let A1 : ℝ := ((geom m).coeff k : ℤ)
  let A2 : ℝ := ((geom m).coeff (k+1) : ℤ)
  let B0 : ℝ := ((smooth m).coeff (k-1) : ℤ)
  let B1 : ℝ := ((smooth m).coeff k : ℤ)
  let B2 : ℝ := ((smooth m).coeff (k+1) : ℤ)
  have hA0i : 0 < (geom m).coeff (k-1) := geometric_pos m (k-1) hm50 (by omega)
  have hA1i : 0 < (geom m).coeff k := geometric_pos m k hm50 (by omega)
  have hB0i : 0 < (smooth m).coeff (k-1) := smoothing_pos m (k-1) hm50 (by omega)
  have hB1i : 0 < (smooth m).coeff k := smoothing_pos m k hm50 (by omega)
  have hA0 : 0 < A0 := by dsimp [A0]; exact_mod_cast hA0i
  have hA1 : 0 < A1 := by dsimp [A1]; exact_mod_cast hA1i
  have hB0 : 0 < B0 := by dsimp [B0]; exact_mod_cast hB0i
  have hB1 : 0 < B1 := by dsimp [B1]; exact_mod_cast hB1i
  have he0 := growing_ratio_error m k hk (by omega) (by omega) hpc
  rw [← geometric_coeff_eq_lowerMass m k (by omega),
    ← geometric_coeff_eq_lowerMass m (k-1) (by omega),
    ← smoothing_coeff_eq_topBlock m k,
    ← smoothing_coeff_eq_topBlock m (k-1)] at he0
  have he1 := growing_ratio_error m (k+1) (by omega) (by omega) (by omega) hpc
  have hk1 : k+1-1 = k := by omega
  rw [hk1] at he1
  rw [← geometric_coeff_eq_lowerMass m (k+1) (by omega),
    ← geometric_coeff_eq_lowerMass m k (by omega),
    ← smoothing_coeff_eq_topBlock m (k+1),
    ← smoothing_coeff_eq_topBlock m k] at he1
  have hbound1 : 3+5*(m : ℝ)/((k : ℝ)+1)^2 ≤ 3+5*(m : ℝ)/(k : ℝ)^2 := by
    have hmpos : 0 ≤ 5*(m : ℝ) := by positivity
    have hkpos : 0 < (k : ℝ) := by positivity
    have hsq : (k : ℝ)^2 ≤ ((k : ℝ)+1)^2 := by nlinarith [sq_nonneg ((k : ℝ)+1)]
    have hdiv : 5*(m : ℝ)/((k : ℝ)+1)^2 ≤ 5*(m : ℝ)/(k : ℝ)^2 := by
      rw [div_le_div_iff₀ (by positivity : 0 < ((k : ℝ)+1)^2) (by positivity : 0 < (k : ℝ)^2)]
      exact mul_le_mul_of_nonneg_left hsq hmpos
    nlinarith only [hdiv]
  push_cast at he1
  have he1 := he1.trans hbound1
  have hcurv0 := smoothing_ratio_curvature_pc m k hk (by omega) (by omega) hpc
  rw [← smoothing_coeff_eq_topBlock m k,
    ← smoothing_coeff_eq_topBlock m (k-1),
    ← smoothing_coeff_eq_topBlock m (k+1)] at hcurv0
  have haL := geometric_ratio_lower m k hm50 hk4 (by omega) hpc
  rw [← geometric_coeff_eq_lowerMass m k (by omega),
    ← geometric_coeff_eq_lowerMass m (k-1) (by omega)] at haL
  have herr := lag_error_part (m : ℝ) (k : ℝ) hkR hmR
  have hscale := ratio_scale_lower (m : ℝ) (k : ℝ) hkR hmR
  have ha : (m : ℝ)/(k : ℝ) ≤
      (((geom m).coeff k : ℝ)/((geom m).coeff (k-1) : ℝ)) := by
    have hbase : (2*(m : ℝ)-(k : ℝ)+1)/(k : ℝ)-5*(m : ℝ)/(k : ℝ)^2 ≤
        ((geom m).coeff k : ℝ)/((geom m).coeff (k-1) : ℝ) := by
      nlinarith only [haL,herr]
    exact hscale.trans hbase
  have hnorm := slope_of_error_budget (m : ℝ) (k : ℝ)
    (((geom m).coeff k : ℝ)/((geom m).coeff (k-1) : ℝ))
    (((geom m).coeff (k+1) : ℝ)/((geom m).coeff k : ℝ))
    (((smooth m).coeff k : ℝ)/((smooth m).coeff (k-1) : ℝ))
    (((smooth m).coeff (k+1) : ℝ)/((smooth m).coeff k : ℝ))
    hkR hmR hcR ha he0 he1 hcurv0
  have hreal := slope_proximity_real_of_normalized
    ((geom m).coeff (k-1) : ℝ) ((geom m).coeff k : ℝ) ((geom m).coeff (k+1) : ℝ)
    ((smooth m).coeff (k-1) : ℝ) ((smooth m).coeff k : ℝ) ((smooth m).coeff (k+1) : ℝ)
    (by exact_mod_cast hA0i) (by exact_mod_cast hA1i)
    (by exact_mod_cast hB0i) (by exact_mod_cast hB1i) hnorm
  exact_mod_cast hreal


/-- The exact integer slope-proximity inequality at one coefficient position. -/
def slopeInequality (m k : ℕ) : Prop :=
  2*((geom m).coeff (k-1)*(smooth m).coeff k -
      (smooth m).coeff (k-1)*(geom m).coeff k) *
    ((smooth m).coeff (k+1)*(geom m).coeff k -
      (geom m).coeff (k+1)*(smooth m).coeff k) ≤
  ((geom m).coeff k)^2 *
    ((smooth m).coeff k^2 - (smooth m).coeff (k-1)*(smooth m).coeff (k+1))

/-- Residual slope positions outside the verified growing envelope. -/
def GrowingSlopeComplement : Prop :=
  ∀ m k : ℕ, 50 ≤ m → 1 ≤ k → k ≤ center (2*m) →
    (k < 512 ∨ m < 1024*(k+1) ∨ m^2 < 256*k^3 ∨ center (2*m) < k+1) →
    slopeInequality m k

/-- The verified envelope discharges its region and leaves exactly the
complement above as the slope obstruction. -/
theorem slopeProximity_of_growing_complement (m : ℕ)
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i))
    (hcomp : GrowingSlopeComplement) :
    ∀ k : ℕ, 50 ≤ m → 1 ≤ k → k ≤ center (2*m) → slopeInequality m k := by
  intro k hm hk hkc
  by_cases hk512 : 512 ≤ k
  · by_cases hmline : 1024*(k+1) ≤ m
    · by_cases hcube : 256*k^3 ≤ m^2
      · by_cases htc : k+1 ≤ center (2*m)
        · exact growing_slope_proximity m k hk512 hmline hcube htc
            (fun i hi him => hpc i hi him)
        · exact hcomp m k hm hk hkc (Or.inr (Or.inr (Or.inr (not_le.mp htc))))
      · exact hcomp m k hm hk hkc (Or.inr (Or.inr (Or.inl (not_le.mp hcube))))
    · exact hcomp m k hm hk hkc (Or.inr (Or.inl (not_le.mp hmline)))
  · exact hcomp m k hm hk hkc (Or.inl (not_le.mp hk512))

#print axioms slopeProximity_of_growing_complement

#print axioms growing_slope_proximity

end Swarm.BBFM7.SlopeRatioAssembly
