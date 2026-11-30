import Swarm.Contributions.BBFM7OneSidedRatio
import Swarm.Contributions.BBFM7SlopeRatioAssembly

/-!
# Total-cap consequence of the growing ratio envelope

The independent mixed slope inequality is stronger than what the addition step
needs.  This module verifies the weaker five-coefficient `TotalCap` in the
same growing edge envelope.  In ratio variables it is exactly the square-error
inequality controlled by smoothing curvature.
-/

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.SlopeEnvelope Swarm.BBFM7.RatioError Swarm.BBFM7.SlopeRatioAssembly

namespace Swarm.BBFM7.TotalCapEnvelope

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- Real algebra converting a square ratio-error bound into the exact total cap. -/
theorem totalCap_real_of_square_error (A0 A1 B0 B1 B2 E : ℝ)
    (hA0 : 0 < A0) (hB0 : 0 < B0) (hB1 : 0 < B1)
    (herr : (B1/B0-A1/A0)^2 ≤ E^2)
    (hbudget : E^2 ≤ (B1/B0)*(B1/B0-B2/B1)) :
    (A0+B0)*(A1^2+A0*B2) ≤ A0*(A1+B1)^2 := by
  let x : ℝ := A0/B0
  let r : ℝ := A1/A0
  let s : ℝ := B1/B0
  let t : ℝ := B2/B1
  have hx : 0 < x := by dsimp [x]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have herrst : (s-r)^2 ≤ s*(s-t) := by
    have hh : (s-r)^2 ≤ E^2 := by
      dsimp [s,r]
      exact herr
    exact hh.trans hbudget
  have hcurvnonneg : 0 ≤ s*(s-t) := by
    exact (sq_nonneg (s-r)).trans herrst
  have hmargin : 0 ≤ s*(s-t)-(s-r)^2 := sub_nonneg.mpr herrst
  have hnorm0 : 0 ≤ x*(s*(s-t)-(s-r)^2) := mul_nonneg hx.le hmargin
  have hnorm : 0 ≤ (x+1)*s*(s-t)-x*(s-r)^2 := by
    nlinarith only [hnorm0, hcurvnonneg]
  let F : ℝ := A0*B0^2
  have hF : 0 < F := by dsimp [F]; positivity
  have hscaled := mul_nonneg hF.le hnorm
  have hid : F*((x+1)*s*(s-t)-x*(s-r)^2) =
      A0*(A1+B1)^2-(A0+B0)*(A1^2+A0*B2) := by
    dsimp [F,x,r,s,t]
    field_simp [ne_of_gt hA0, ne_of_gt hB0, ne_of_gt hB1]
    ring
  rw [hid] at hscaled
  exact sub_nonneg.mp hscaled

lemma edge_error_square_budget (m k : ℝ) (hk : 512 ≤ k)
    (hm0 : 0 ≤ m) (hcube : 256*k^3 ≤ m^2) :
    (3+5*m/k^2)^2 ≤ ((2*m-k+1)/k)*(m/(3*k^2)) := by
  have hk0 : 0 < k := by linarith
  let z : ℝ := m/k^2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzk : z^2*k = m^2/k^3 := by
    dsimp [z]
    field_simp [ne_of_gt hk0]
  have hzk256 : 256 ≤ z^2*k := by
    have hdiv : 256 ≤ m^2/k^3 := by
      rw [le_div_iff₀ (by positivity : 0 < k^3)]
      calc
        256*k^3 ≤ m^2 := hcube
        _ = m^2 := rfl
    rwa [hzk]
  have hsleft : (3/2)*m/k ≤ (2*m-k+1)/k := by
    rw [div_le_div_iff₀ hk0 hk0]
    nlinarith
  have hrightlow : ((3/2)*m/k)*(m/(3*k^2)) ≤
      ((2*m-k+1)/k)*(m/(3*k^2)) := by
    have hnonneg : 0 ≤ m/(3*k^2) := by positivity
    exact mul_le_mul_of_nonneg_right hsleft hnonneg
  have hmain : (3+5*z)^2 ≤ ((3/2)*m/k)*(m/(3*k^2)) := by
    have hprodid : ((3/2)*m/k)*(m/(3*k^2)) = (z^2*k)/2 := by
      dsimp [z]
      field_simp [ne_of_gt hk0]
    rw [hprodid]
    by_cases hz1 : z ≤ 1
    · have herr : 3+5*z ≤ 8 := by nlinarith
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 3+5*z) herr 2
      have h128 : 128 ≤ (z^2*k)/2 := by nlinarith
      norm_num at hsq ⊢
      nlinarith
    · have hz1' : 1 ≤ z := le_of_not_ge hz1
      have herr : 3+5*z ≤ 8*z := by nlinarith
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 3+5*z) herr 2
      have h64 : 64*z^2 ≤ 256*z^2 := by nlinarith [sq_nonneg z]
      have hkz : 256*z^2 ≤ (z^2*k)/2 := by
        have hk256 : (512:ℝ) ≤ k := hk
        nlinarith [mul_nonneg (sq_nonneg z) hk0.le]
      nlinarith
  have hzrewrite : (3+5*m/k^2)^2 = (3+5*z)^2 := by
    dsimp [z]
    ring
  rw [hzrewrite]
  exact hmain.trans hrightlow

/-- The exact integer total cap in the growing edge envelope. -/
theorem growing_totalCap (m k : ℕ)
    (hk : 512 ≤ k) (hm : 1024*k ≤ m) (hcube : 256*k^3 ≤ m^2)
    (htc : k ≤ center (2*m))
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i)) :
    Swarm.BBFM7.OneSidedRatio.TotalCap ((geom m).coeff (k-1)) ((geom m).coeff k)
      ((smooth m).coeff (k-1)) ((smooth m).coeff k)
      ((smooth m).coeff (k+1)) := by
  have hm50 : 50 ≤ m := by omega
  have hk4 : 4 ≤ k := by omega
  have hkR : (512 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmR : 1024*(k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcR : 256*(k : ℝ)^3 ≤ (m : ℝ)^2 := by
    have hh : ((256*k^3 : ℕ) : ℝ) ≤ ((m^2 : ℕ) : ℝ) := by exact_mod_cast hcube
    simpa using hh
  have hA0i : 0 < (geom m).coeff (k-1) := geometric_pos m (k-1) hm50 (by omega)
  have hA1i : 0 < (geom m).coeff k := geometric_pos m k hm50 (by omega)
  have hB0i : 0 < (smooth m).coeff (k-1) := smoothing_pos m (k-1) hm50 (by omega)
  have hB1i : 0 < (smooth m).coeff k := smoothing_pos m k hm50 (by omega)
  have he0 := growing_ratio_error m k hk hm (by omega) hpc
  rw [← geometric_coeff_eq_lowerMass m k (by omega),
    ← geometric_coeff_eq_lowerMass m (k-1) (by omega),
    ← smoothing_coeff_eq_topBlock m k,
    ← smoothing_coeff_eq_topBlock m (k-1)] at he0
  have hcurv := smoothing_ratio_curvature_pc m k hk (by omega) htc hpc
  rw [← smoothing_coeff_eq_topBlock m k,
    ← smoothing_coeff_eq_topBlock m (k-1),
    ← smoothing_coeff_eq_topBlock m (k+1)] at hcurv
  have hslow := smoothing_ratio_lower m k hm50 hk4 (by omega)
  rw [← smoothing_coeff_eq_topBlock m k,
    ← smoothing_coeff_eq_topBlock m (k-1)] at hslow
  let E : ℝ := 3+5*(m : ℝ)/(k : ℝ)^2
  have herr : ((((smooth m).coeff k : ℝ)/((smooth m).coeff (k-1) : ℝ)) -
      (((geom m).coeff k : ℝ)/((geom m).coeff (k-1) : ℝ)))^2 ≤ E^2 := by
    have hEnonneg : 0 ≤ E := by dsimp [E]; positivity
    have hEabs : |E| = E := abs_of_nonneg hEnonneg
    have he0' : |(((smooth m).coeff k : ℝ)/((smooth m).coeff (k-1) : ℝ)) -
        (((geom m).coeff k : ℝ)/((geom m).coeff (k-1) : ℝ))| ≤ |E| := by
      simpa [E, hEabs] using he0
    exact sq_le_sq.mpr he0'
  have hbudget0 := edge_error_square_budget (m : ℝ) (k : ℝ) hkR (by positivity) hcR
  have hbudget : E^2 ≤
      (((smooth m).coeff k : ℝ)/((smooth m).coeff (k-1) : ℝ)) *
      ((((smooth m).coeff k : ℝ)/((smooth m).coeff (k-1) : ℝ)) -
        (((smooth m).coeff (k+1) : ℝ)/((smooth m).coeff k : ℝ))) := by
    have hprod : E^2 ≤ ((2*(m : ℝ)-(k : ℝ)+1)/(k : ℝ))*((m : ℝ)/(3*(k : ℝ)^2)) := by
      dsimp [E]
      exact hbudget0
    have hslow' : (2*(m : ℝ)-(k : ℝ)+1)/(k : ℝ) ≤
        (((smooth m).coeff k : ℝ)/((smooth m).coeff (k-1) : ℝ)) := hslow
    have hcurvnn : 0 ≤ (m : ℝ)/(3*(k : ℝ)^2) := by positivity
    have hsnn : 0 ≤ (((smooth m).coeff k : ℝ)/((smooth m).coeff (k-1) : ℝ)) := by
      exact div_nonneg (by exact_mod_cast hB1i.le) (by exact_mod_cast hB0i.le)
    exact hprod.trans (mul_le_mul hslow' hcurv hcurvnn hsnn)
  have hreal := totalCap_real_of_square_error
    (((geom m).coeff (k-1) : ℤ) : ℝ) (((geom m).coeff k : ℤ) : ℝ)
    (((smooth m).coeff (k-1) : ℤ) : ℝ) (((smooth m).coeff k : ℤ) : ℝ)
    (((smooth m).coeff (k+1) : ℤ) : ℝ) E
    (by exact_mod_cast hA0i) (by exact_mod_cast hB0i) (by exact_mod_cast hB1i) herr hbudget
  unfold Swarm.BBFM7.OneSidedRatio.TotalCap
  exact_mod_cast hreal


lemma geom_succ (m : ℕ) :
    geom (m+1) = jump m * numB (2*m) := by
  unfold geom
  congr 1

lemma smooth_succ (m : ℕ) :
    smooth (m+1) = (1+X)^(2*m+2)*(numB (m+1)).comp (X^2) := by
  unfold smooth
  congr 1

/-- The growing envelope at the literal `SourceTotalCap` indexing. -/
theorem source_totalCap_growing (m k : ℕ)
    (hk : 512 ≤ k) (hm : 1024*k ≤ m+1) (hcube : 256*k^3 ≤ (m+1)^2)
    (htc : k ≤ center (2*m+2))
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m+1 → PowerConcave (2*(i : ℤ)-1) (numB i)) :
    let A := jump m * numB (2*m)
    let B := (1+X)^(2*m+2)*(numB (m+1)).comp (X^2)
    Swarm.BBFM7.OneSidedRatio.TotalCap (A.coeff (k-1)) (A.coeff k)
      (B.coeff (k-1)) (B.coeff k) (B.coeff (k+1)) := by
  let A := jump m * numB (2*m)
  let B := (1+X)^(2*m+2)*(numB (m+1)).comp (X^2)
  change Swarm.BBFM7.OneSidedRatio.TotalCap (A.coeff (k-1)) (A.coeff k)
    (B.coeff (k-1)) (B.coeff k) (B.coeff (k+1))
  have hcenter : k ≤ center (2*(m+1)) := by
    dsimp [center] at htc ⊢
    omega
  have hg := growing_totalCap (m+1) k hk hm hcube hcenter hpc
  rw [geom_succ m, smooth_succ m] at hg
  exact hg

#print axioms source_totalCap_growing

#print axioms totalCap_real_of_square_error
#print axioms growing_totalCap

end Swarm.BBFM7.TotalCapEnvelope
