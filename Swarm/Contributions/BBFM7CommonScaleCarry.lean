import Swarm.Contributions.BBFM7ShiftStream
import Swarm.Contributions.BBFM7CentralUnconditionalCurvature

/-!
# Common-scale carry factorization

At each original row all nested source layers share the full dyadic
Bernoulli reference denominator. Every mask becomes a product of at most
three-term subprobability polynomials. The carry uses the NEW child
layer without any rescaling or convolution. These identities are on the
literal protected numerator and its prefixes.
-/

open Polynomial BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.LiteralDeficiency (coeffZ)

namespace Swarm.BBFM7.CommonScaleCarry
open Swarm.BBFM7.ShiftStream

set_option maxHeartbeats 2000000

noncomputable section

/-- Full reference mass, with TWO factors at every dyadic level. -/
def reference : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | d+1, m, z => (1+z)^(2*m)*reference d (m/2) (z^2)

/-- Ratio of two consecutive full reference masses; only carry levels
contribute. -/
def stepDenom : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | d+1, m, z => (1+z)^2 *
      (if m%2=0 then 1 else stepDenom d (m/2) (z^2))

theorem reference_pos (d m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 < reference d m z := by
  induction d generalizing m z with
  | zero => simp [reference]
  | succ d ih =>
    rw [reference]
    exact mul_pos (pow_pos (by linarith) _) (ih _ _ (sq_nonneg z))

theorem stepDenom_pos (d m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 < stepDenom d m z := by
  induction d generalizing m z with
  | zero => simp [stepDenom]
  | succ d ih =>
    rw [stepDenom]
    apply mul_pos (pow_pos (by linarith) _)
    split
    · norm_num
    · exact ih _ _ (sq_nonneg z)

theorem reference_step (d m : ℕ) (z : ℝ) :
    reference d (m+1) z = stepDenom d m z * reference d m z := by
  induction d generalizing m z with
  | zero => simp [reference, stepDenom]
  | succ d ih =>
    rw [reference, reference, stepDenom, show 2*(m+1)=2*m+2 by omega, pow_add]
    by_cases he : m%2=0
    · rw [ite_eq_left he, show (m+1)/2=m/2 by omega]
      ring
    · rw [ite_eq_right he, show (m+1)/2=m/2+1 by omega, ih]
      ring

theorem reference_zero (d : ℕ) (z : ℝ) : reference d 0 z = 1 := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => simp [reference, ih]

lemma jump_even_local (m : ℕ) (h : m%2=0) :
    jump m = 1+X^2 := by
  rw [show m=2*(m/2) by omega, jump_even_index]

lemma jump_odd_local (m : ℕ) (h : m%2≠0) :
    jump m = (1+X^2)*(jump (m/2)).comp (X^2) := by
  have he : m=2*(m/2)+1 := by omega
  conv_lhs => rw [he, jump_odd_index]

/-- H = ((1+zX)/(1+z))²; K = (1+z²X²)/(1+z)².
K is H with the positive middle monomial deleted. -/
def localFactor (r : ℕ) (z : ℝ) : ℝ[X] :=
  C (((1+z)^2)⁻¹) *
    (if r=0 then tiltedPoly (1+X^2) z else tiltedPoly ((1+X)^2) z)

def normalizedMask : ℕ → ℕ → ℕ → ℝ → ℝ[X]
  | 0, _, _, _ => 1
  | d+1, r, m, z => localFactor r z *
      (if m%2=0 then 1 else
        (normalizedMask d (r-1) (m/2) (z^2)).comp (X^2))

theorem localFactor_expanded (r : ℕ) (z : ℝ) :
    localFactor r z =
      C (((1+z)^2)⁻¹) + C (if r=0 then 0 else 2*z*((1+z)^2)⁻¹)*X +
        C (z^2*((1+z)^2)⁻¹)*X^2 := by
  cases r with
  | zero =>
    simp only [localFactor, ite_true, tiltedPoly_one_add_X_sq, mul_pow, ← map_pow,
      map_zero, zero_mul, add_zero]
    rw [map_mul]
    ring
  | succ r =>
    simp only [localFactor, Nat.succ_ne_zero, ite_false, tiltedPoly_pow, tiltedPoly_one_add_X]
    have he : C (2*z*((1+z)^2)⁻¹) =
        2*C z*C (((1+z)^2)⁻¹) := by
      rw [map_mul, map_mul]
      have htwo : C (2 : ℝ) = (2 : ℝ[X]) := by
        simpa only [map_one, one_add_one_eq_two] using
          (map_add (C : ℝ →+* ℝ[X]) (1 : ℝ) (1 : ℝ))
      rw [htwo]
    rw [he, map_mul, map_pow]
    ring

theorem localFactor_mass (r : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ polyMass (localFactor r z) ∧ polyMass (localFactor r z) ≤ 1 := by
  have hd : 0 < (1+z)^2 := pow_pos (by linarith) _
  have he : polyMass (localFactor r z) =
      ((1+z)^2)⁻¹ + (if r=0 then 0 else 2*z*((1+z)^2)⁻¹) +
      z^2*((1+z)^2)⁻¹ := by
    rw [localFactor_expanded]
    simp [polyMass]
  rw [he]
  split_ifs
  · have h : ((1+z)^2)⁻¹ + 0 + z^2*((1+z)^2)⁻¹ =
        (1+z^2)/(1+z)^2 := by rw [div_eq_mul_inv]; ring
    rw [h]
    exact ⟨by positivity, (div_le_iff₀ hd).2 (by nlinarith)⟩
  · have h : ((1+z)^2)⁻¹ + 2*z*((1+z)^2)⁻¹ + z^2*((1+z)^2)⁻¹ = 1 := by
      field_simp [hd.ne']
      ring
    rw [h]
    norm_num

theorem normalizedMask_mass (d r m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ polyMass (normalizedMask d r m z) ∧
      polyMass (normalizedMask d r m z) ≤ 1 := by
  induction d generalizing r m z with
  | zero => simp [normalizedMask, polyMass]
  | succ d ih =>
    have h := localFactor_mass r z hz
    rw [normalizedMask, polyMass_mul]
    by_cases he : m%2=0
    · simpa [he, polyMass] using h
    · rw [ite_eq_right he, polyMass_comp_X_pow]
      have hh := ih (r-1) (m/2) (z^2) (sq_nonneg z)
      exact ⟨mul_nonneg h.1 hh.1,
        (mul_le_mul h.2 hh.2 hh.1 (by norm_num : (0:ℝ) ≤ 1)).trans_eq (one_mul 1)⟩

/-- The normalized sparse mask is exactly the actual source mask divided
by the common consecutive-row reference ratio, not a lower approximation. -/
theorem normalizedMask_eq (d r m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hm : m+1 < 2^d) :
    normalizedMask d r m z =
      C ((stepDenom d m z)⁻¹)*tiltedPoly (mask r m) z := by
  induction d generalizing r m z with
  | zero => norm_num at hm
  | succ d ih =>
    by_cases he : m%2=0
    · have hJ := jump_even_local m he
      cases r with
      | zero => simp [normalizedMask, stepDenom, localFactor, mask, hJ, he]
      | succ r => simp [normalizedMask, stepDenom, localFactor, mask, he]
    · have hhalf : m/2+1 < 2^d := by rw [pow_succ] at hm; omega
      have hJ := jump_odd_local m he
      have hD := stepDenom_pos d (m/2) (z^2) (sq_nonneg z)
      have h1 : (1+z)^2 ≠ 0 := (pow_pos (by linarith) _ : 0 < (1+z)^2).ne'
      have hC : C ((stepDenom (d+1) m z)⁻¹) =
          C (((1+z)^2)⁻¹)*C ((stepDenom d (m/2) (z^2))⁻¹) := by
        rw [stepDenom, ite_eq_right he, ← map_mul]
        congr 1
        field_simp [h1, hD.ne']
      rw [normalizedMask, ite_eq_right he, ih (r-1) (m/2) (z^2) (sq_nonneg z) hhalf,
        mul_comp, C_comp, hC]
      cases r with
      | zero =>
        simp only [localFactor, ite_true, Nat.zero_sub, mask, hJ, tiltedPoly_mul,
          tiltedPoly_comp_X_sq]
        ring
      | succ r =>
        simp only [localFactor, Nat.succ_ne_zero, ite_false, mask, he,
          Nat.succ_sub_one, tiltedPoly_mul, tiltedPoly_comp_X_sq]
        ring

/-- All live layers share the SAME denominator. -/
def scaledLayer (d r m : ℕ) (z : ℝ) : ℝ[X] :=
  C ((reference d m z)⁻¹)*tiltedPoly (row r m) z

theorem scaledLayer_zero (d r : ℕ) (z : ℝ) :
    scaledLayer d r 0 z = 1 := by
  simp [scaledLayer, reference_zero, row_zero_index, tiltedPoly]

theorem scaledLayer_root (d m : ℕ) (z : ℝ) :
    scaledLayer d 0 m z =
      C ((reference d m z)⁻¹)*tiltedPoly (numB (2*m)) z := rfl

/-- Actual all-depth sparse recurrence. The new child is simply added,
with coefficient one: no large polynomial multiplication is hidden here. -/
theorem scaledLayer_step (d r m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hm : m+1 < 2^d) :
    scaledLayer d r (m+1) z =
      normalizedMask d r m z * scaledLayer d r m z +
        if carry r m then scaledLayer d (r+1) (m+1) z else 0 := by
  have hC : C ((reference d (m+1) z)⁻¹) =
      C ((stepDenom d m z)⁻¹)*C ((reference d m z)⁻¹) := by
    rw [reference_step, ← map_mul]
    congr 1
    field_simp [(stepDenom_pos d m z hz).ne', (reference_pos d m z hz).ne']
  rw [normalizedMask_eq d r m z hz hm]
  unfold scaledLayer
  rw [row_step r m, tiltedPoly_add, tiltedPoly_mul]
  cases hc : carry r m with
  | false =>
    simp only [Bool.false_eq_true, ite_false, tiltedPoly_zero, add_zero]
    rw [hC]
    ring
  | true =>
    simp only [ite_true]
    rw [hC]
    ring

/-- Beyond the largest live dyadic level there are no carry additions. -/
theorem carry_false_of_small (r m : ℕ) (h : m+1 < 2^r) :
    carry r m = false := by
  induction r generalizing m with
  | zero => norm_num at h
  | succ r ih =>
    by_cases he : m%2=0
    · simp [carry, he]
    · have ht : m/2+1 < 2^r := by rw [pow_succ] at h; omega
      simp [carry, he, ih _ ht]

/-- The full normalization is compatible with the original prefix
numerator. The tail is normalized by its own positive mass. -/
def prefixScaled (d M a : ℕ) (z : ℝ) : ℝ[X] :=
  C ((reference d a z * mass z (tailFactor M a))⁻¹) *
    tiltedPoly (prefixNumerator M a) z

lemma tailMass_pos (M a : ℕ) (ha : a ≤ M) (z : ℝ) (hz : 0 ≤ z) :
    0 < mass z (tailFactor M a) := by
  apply mass_positive_of_constant z hz _ (tailFactor_nonneg M a)
  rw [(tailFactor_low_coefficients M a ha).1]
  norm_num

lemma jumpMass_pos (m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 < mass z (jump m) := by
  apply mass_positive_of_constant z hz _ (fun k => (jump_coeff_bounded m k).1)
  rw [jump_coeff_zero]
  norm_num

def normJump (m : ℕ) (z : ℝ) : ℝ[X] :=
  C ((mass z (jump m))⁻¹)*tiltedPoly (jump m) z

theorem prefixScaled_start (d a : ℕ) (z : ℝ) :
    prefixScaled d a a z = scaledLayer d 0 a z := by
  simp [prefixScaled, scaledLayer, prefixNumerator, tailFactor_self, row]

theorem prefixScaled_step (d M a : ℕ) (ha : a ≤ M) (z : ℝ) (hz : 0 ≤ z) :
    prefixScaled d (M+1) a z = normJump M z * prefixScaled d M a z := by
  have hR := reference_pos d a z hz
  have hT := tailMass_pos M a ha z hz
  have hJ := jumpMass_pos M z hz
  unfold prefixScaled normJump prefixNumerator
  rw [tailFactor_top_step M a ha, map_mul, tiltedPoly_mul, tiltedPoly_mul]
  have he : (reference d a z * (mass z (tailFactor M a)*mass z (jump M)))⁻¹ =
      (mass z (jump M))⁻¹*(reference d a z*mass z (tailFactor M a))⁻¹ := by
    field_simp [hR.ne', hT.ne', hJ.ne']
  rw [he, map_mul, tiltedPoly_mul]
  ring

/-- Positive scale cancels from the exact signed envelope required by #345. -/
theorem prefixScaled_henv (d M a : ℕ) (ha : a ≤ M) (z B R xi : ℝ)
    (hz : 0 ≤ z) (j : ℤ)
    (h : polyMass (prefixScaled d M a z)*B*(R-((j:ℝ)-xi)^2) ≤
      second (coeffZ (prefixScaled d M a z)) j) :
    polyMass (tiltedPoly (prefixNumerator M a) z)*B*(R-((j:ℝ)-xi)^2) ≤
      second (coeffZ (tiltedPoly (prefixNumerator M a) z)) j := by
  let c := (reference d a z * mass z (tailFactor M a))⁻¹
  let P := tiltedPoly (prefixNumerator M a) z
  have hc : 0 < c := inv_pos.mpr
    (mul_pos (reference_pos d a z hz) (tailMass_pos M a ha z hz))
  change polyMass (C c*P)*B*(R-((j:ℝ)-xi)^2) ≤ second (coeffZ (C c*P)) j at h
  rw [polyMass_mul, show polyMass (C c) = c by simp [polyMass]] at h
  have he : coeffZ (C c*P) = fun i => c*coeffZ P i :=
    funext (CentralUnconditionalCurvature.coeffZ_C_mul c P)
  rw [he, CentralUnconditionalCurvature.second_smul] at h
  change polyMass P*B*(R-((j:ℝ)-xi)^2) ≤ second (coeffZ P) j
  apply (mul_le_mul_iff_of_pos_left hc).mp
  simpa [mul_assoc] using h

end

#print axioms reference_step
#print axioms normalizedMask_eq
#print axioms scaledLayer_step
#print axioms prefixScaled_step
#print axioms prefixScaled_henv

end Swarm.BBFM7.CommonScaleCarry
