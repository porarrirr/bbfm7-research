import Swarm.Contributions.BBFM7CentralUnconditionalCurvature

/-!
Full even-reference scaling. In contrast to normalizing each row by its
own numerator mass, this normalization is independent of the numerator.
Each carry factor is fused into a single subprobability polynomial; the
half-row contribution needs no additional scalar correction. This is the
semantic recurrence of the fused packed evaluator.
-/

open Polynomial BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss

namespace Swarm.BBFM7.CentralFusedReference

noncomputable section

def reference : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | d+1, m, z => (1+z)^(2*m)*reference d (m/2) (z^2)

def carryDen : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | d+1, m, z =>
      (1+z)^2 * (if m%2 = 0 then 1 else carryDen d (m/2) (z^2))

lemma reference_pos (d m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 < reference d m z := by
  induction d generalizing m z with
  | zero => norm_num [reference]
  | succ d ih =>
    rw [reference]
    exact mul_pos (by positivity) (ih _ _ (sq_nonneg z))

lemma carryDen_pos (d m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 < carryDen d m z := by
  induction d generalizing m z with
  | zero => norm_num [carryDen]
  | succ d ih =>
    rw [carryDen]
    apply mul_pos (by positivity)
    split_ifs
    · norm_num
    · exact ih _ _ (sq_nonneg z)

lemma reference_zero (d : ℕ) (z : ℝ) : reference d 0 z = 1 := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => simp [reference, ih]

/-- Carry alignment for the reference product, including odd carries. -/
theorem reference_step (d m : ℕ) (z : ℝ) (hm : m+1 < 2^d) :
    reference d (m+1) z = carryDen d m z * reference d m z := by
  induction d generalizing m z with
  | zero => omega
  | succ d ih =>
    rw [pow_succ] at hm
    have hpow : 2*(m+1) = 2*m+2 := by omega
    by_cases h : m%2 = 0
    · have hhalf : (m+1)/2 = m/2 := by omega
      simp only [reference, carryDen, ite_eq_left h, mul_one, hhalf, hpow, pow_add]
      ring
    · have hhalf : (m+1)/2 = m/2+1 := by omega
      have hh : m/2+1 < 2^d := by omega
      have hi := ih (m/2) (z^2) hh
      simp only [reference, carryDen, ite_eq_right h, hhalf, hpow, pow_add]
      rw [hi]
      ring

def scaledRow (d m : ℕ) (z : ℝ) : ℝ[X] :=
  C ((reference d m z)⁻¹) * tiltedPoly (numB (2*m)) z

def scaledJump (d m : ℕ) (z : ℝ) : ℝ[X] :=
  C ((carryDen d m z)⁻¹) * tiltedPoly (jump m) z

def scaledBit (z : ℝ) : ℝ[X] :=
  C (((1+z)^2)⁻¹) * tiltedPoly (1+X^2) z

def bern (z : ℝ) : ℝ[X] :=
  C ((1+z)⁻¹) * tiltedPoly (1+X) z

private lemma inv_prod (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a*b)⁻¹ = a⁻¹*b⁻¹ := by
  field_simp [ha.ne', hb.ne']

theorem scaledRow_zero (d : ℕ) (z : ℝ) : scaledRow d 0 z = 1 := by
  simp [scaledRow, reference_zero, numB_zero, tiltedPoly]

/-- An odd row increment has exactly one fused carry factor. -/
theorem scaledJump_even (d t : ℕ) (z : ℝ) :
    scaledJump (d+1) (2*t) z = scaledBit z := by
  have h : (2*t)%2 = 0 := by omega
  rw [scaledJump, carryDen, ite_eq_left h, mul_one, jump_even_index, scaledBit]

/-- An even row increment has the same fused factor and a recursively
dilated carry factor. The recursion uses the literal source jump. -/
theorem scaledJump_odd (d t : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    scaledJump (d+1) (2*t+1) z =
      scaledBit z * (scaledJump d t (z^2)).comp (X^2) := by
  have h : ¬ (2*t+1)%2 = 0 := by omega
  have hd : (2*t+1)/2 = t := by omega
  unfold scaledJump scaledBit
  rw [carryDen, ite_eq_right h, hd, jump_odd_index, tiltedPoly_mul,
    tiltedPoly_comp_X_sq, Polynomial.mul_comp, Polynomial.C_comp,
    inv_prod _ _ (by positivity : 0 < (1+z)^2)
      (carryDen_pos d t (z^2) (sq_nonneg z)), Polynomial.C_mul]
  ring

/-- The rational factor actually used in the packed implementation. -/
theorem scaledBit_eq (z : ℝ) :
    scaledBit z =
      C (((1+z)^2)⁻¹) + C (z^2/((1+z)^2))*X^2 := by
  unfold scaledBit
  rw [tiltedPoly_one_add_X_sq, mul_pow, ← Polynomial.C_pow, mul_add, mul_one,
    ← mul_assoc, ← Polynomial.C_mul]
  rw [div_eq_mul_inv, mul_comm (z^2)]

theorem bern_eq (z : ℝ) :
    bern z = C ((1+z)⁻¹)+C (z/(1+z))*X := by
  unfold bern
  rw [tiltedPoly_one_add_X, mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul]
  rw [div_eq_mul_inv, mul_comm z]

/-- The main source recurrence: no mixture mass division, and no separate
alpha or beta rounding. The coefficient of the half-row summand is one. -/
theorem scaledRow_step (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hm : m+1 < 2^(d+1)) :
    scaledRow (d+1) (m+1) z =
      scaledJump (d+1) m z * scaledRow (d+1) m z +
      (bern z)^(2*(m+1)) * (scaledRow d ((m+1)/2) (z^2)).comp (X^2) := by
  have hn : numB (2*(m+1)) =
      jump m * numB (2*m) +
      (1+X)^(2*(m+1)) * (numB (2*((m+1)/2))).comp (X^2) := by
    rw [show 2*(m+1)=2*m+2 by omega, numB_even_recurrence, numB_even_part (m+1)]
  have hL : (reference (d+1) (m+1) z)⁻¹ =
      (carryDen (d+1) m z)⁻¹ * (reference (d+1) m z)⁻¹ := by
    rw [reference_step (d+1) m z hm]
    exact inv_prod _ _ (carryDen_pos _ _ _ hz) (reference_pos _ _ _ hz)
  have hR : (reference (d+1) (m+1) z)⁻¹ =
      ((1+z)⁻¹)^(2*(m+1)) * (reference d ((m+1)/2) (z^2))⁻¹ := by
    rw [reference, inv_prod _ _ (by positivity : 0 < (1+z)^(2*(m+1)))
      (reference_pos _ _ _ (sq_nonneg z)), inv_pow]
  unfold scaledRow scaledJump bern
  rw [hn, tiltedPoly_add, mul_add]
  simp only [tiltedPoly_mul, tiltedPoly_pow, tiltedPoly_one_add_X,
    tiltedPoly_comp_X_sq, Polynomial.mul_comp, Polynomial.C_comp,
    mul_pow, ← Polynomial.C_pow]
  congr 1
  · rw [hL, Polynomial.C_mul]
    ring
  · rw [hR, Polynomial.C_mul]
    ring

lemma jumpMass_pos (m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 < SourcePathKernel.mass z (jump m) := by
  apply mass_positive_of_constant z hz
  · intro k
    exact (jump_coeff_bounded m k).1
  · rw [jump_coeff_zero]
    norm_num

lemma tailMass_pos (M a : ℕ) (ha : a ≤ M) (z : ℝ) (hz : 0 ≤ z) :
    0 < SourcePathKernel.mass z (tailFactor M a) := by
  induction M, ha using Nat.le_induction with
  | base => simp [tailFactor_self]
  | succ m hm ih =>
    rw [tailFactor_top_step m a hm, map_mul]
    exact mul_pos ih (jumpMass_pos m z hz)

/-- Prefixes can retain the scaled row mass by using unit-mass tail factors. -/
def scaledPrefix (d M a : ℕ) (z : ℝ) : ℝ[X] :=
  C ((SourcePathKernel.mass z (tailFactor M a))⁻¹) *
    tiltedPoly (tailFactor M a) z * scaledRow d a z

theorem scaledPrefix_eq (d M a : ℕ) (ha : a ≤ M) (z : ℝ) (hz : 0 ≤ z) :
    scaledPrefix d M a z =
      C ((SourcePathKernel.mass z (tailFactor M a)*reference d a z)⁻¹) *
        tiltedPoly (prefixNumerator M a) z := by
  unfold scaledPrefix scaledRow prefixNumerator
  rw [tiltedPoly_mul,
    inv_prod _ _ (tailMass_pos M a ha z hz) (reference_pos d a z hz),
    Polynomial.C_mul]
  ring

theorem scaledPrefix_mass (d M a : ℕ) (ha : a ≤ M) (z : ℝ) (hz : 0 ≤ z) :
    polyMass (scaledPrefix d M a z) = polyMass (scaledRow d a z) := by
  unfold scaledPrefix
  rw [polyMass_mul, polyMass_mul, polyMass_tiltedPoly]
  have hc : polyMass (C ((SourcePathKernel.mass z (tailFactor M a))⁻¹)) =
      (SourcePathKernel.mass z (tailFactor M a))⁻¹ := by simp [polyMass]
  rw [hc]
  field_simp [(tailMass_pos M a ha z hz).ne']

/-- Positive scaling cancels exactly in the henv inequality of #345. -/
theorem rescale_henv (P : ℝ[X]) (a B R xi : ℝ) (ha : 0 < a) (j : ℤ)
    (h : polyMass (C a*P)*B*(R-((j:ℝ)-xi)^2) ≤ second (coeffZ (C a*P)) j) :
    polyMass P*B*(R-((j:ℝ)-xi)^2) ≤ second (coeffZ P) j := by
  rw [polyMass_mul, show polyMass (C a)=a by simp [polyMass]] at h
  have hf : coeffZ (C a*P) = fun k => a*coeffZ P k :=
    funext (coeffZ_C_mul a P)
  rw [hf, Swarm.BBFM7.CentralUnconditionalCurvature.second_smul] at h
  apply (mul_le_mul_iff_of_pos_left ha).mp
  ring_nf at h ⊢
  exact h

theorem scaledPrefix_henv (d M a : ℕ) (ha : a ≤ M) (z B R xi : ℝ)
    (hz : 0 ≤ z) (j : ℤ)
    (h : polyMass (scaledPrefix d M a z)*B*(R-((j:ℝ)-xi)^2) ≤
      second (coeffZ (scaledPrefix d M a z)) j) :
    polyMass (tiltedPoly (prefixNumerator M a) z)*B*(R-((j:ℝ)-xi)^2) ≤
      second (coeffZ (tiltedPoly (prefixNumerator M a) z)) j := by
  rw [scaledPrefix_eq d M a ha z hz] at h
  apply rescale_henv _ _ B R xi _ j h
  exact inv_pos.mpr (mul_pos (tailMass_pos M a ha z hz) (reference_pos d a z hz))

end

#print axioms reference_step
#print axioms scaledJump_odd
#print axioms scaledRow_step
#print axioms scaledPrefix_henv

end Swarm.BBFM7.CentralFusedReference
