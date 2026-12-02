import Swarm.Contributions.BBFM7CentralAdaptiveAssembly

/-!
Converse of the #367 reference checker. A sound optimized checker need
not execute the reference checker: a real envelope on the actual tilted
prefix proves its Boolean equality by exact cross-multiplication.
Together with the packed scheduling bridge this is the target interface
for the independent source and guard soundness proofs.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.CentralExactCertificate
open Swarm.BBFM7.PackedCentralSource
open Swarm.BBFM7.CentralSourceEnvelope
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralConcreteBand
open scoped BigOperators

namespace Swarm.BBFM7.AdaptiveReferenceComplete

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- A genuine lower bound on all signed coefficients of the actual
tilted prefix implies the executable reference acceptance. No evaluation
of the reference check is used in this proof. -/
theorem referenceCheck_complete (a d n B R2 xi : ℕ)
    (hB : 0 < B) (hxi : xi ≤ prefixDegree a d)
    (henv : ∀ j : ℤ,
      let A := tiltedPoly (prefixNumerator (a+d) a) ((n : ℝ)/4096)
      polyMass A * ((B : ℝ)/2^60) * ((R2 : ℝ)-((j : ℝ)-(xi : ℝ))^2) ≤
        second (coeffZ A) j) :
    referenceCheck a d n B R2 xi = true := by
  let A := tiltedPoly (prefixNumerator (a+d) a) ((n : ℝ)/4096)
  let D := prefixDegree a d
  let w := CentralExactCertificate.tiltWeight (packedCoeff a d) D n 4096
  have hsupp (i : ℕ) (hi : D < i) : A.coeff i = 0 := by
    dsimp [A]
    rw [tiltedPoly_coeff,
      PackedCentralSource.prefix_support (a+d) a i (by omega)
        (by simpa [D, prefixDegree] using hi)]
    simp
  have hcast (i : ℕ) : (packedCoeff a d i : ℝ) =
      ((prefixNumerator (a+d) a).coeff i : ℝ) := by
    exact_mod_cast packedCoeff_eq a d i
  have hw (i : ℤ) : (w i : ℝ) = (4096 : ℝ)^D * coeffZ A i := by
    by_cases hi : 0 ≤ i
    · by_cases hid : i.toNat ≤ D
      · have h := CentralExactCertificate.tiltWeight_at
          (packedCoeff a d) D n 4096 i.toNat hid (by decide)
        rw [Int.toNat_of_nonneg hi] at h
        simpa [w, A, coeffZ, hi, tiltedPoly_coeff, hcast] using h
      · have hD : (D : ℤ) < i := by omega
        have h := CentralExactCertificate.tiltWeight_zero
          (packedCoeff a d) D n 4096 i (Or.inr hD)
        change (CentralExactCertificate.tiltWeight (packedCoeff a d) D n 4096 i : ℝ) = _
        rw [h, coeffZ, ite_eq_left hi, hsupp i.toNat (by omega)]
        simp
    · have h := CentralExactCertificate.tiltWeight_zero
        (packedCoeff a d) D n 4096 i (Or.inl (by omega))
      change (CentralExactCertificate.tiltWeight (packedCoeff a d) D n 4096 i : ℝ) = _
      rw [h, coeffZ, ite_eq_right hi]
      simp
  have hsum : (∑ i ∈ Finset.range (D+1), A.coeff i) = polyMass A := by
    unfold polyMass
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [one_pow, mul_one]
    symm
    apply Finset.sum_subset
    · intro i hi
      apply Finset.mem_range.mpr
      by_contra! h
      exact (Polynomial.mem_support_iff.mp hi) (hsupp i (by omega))
    · intro i _ hi
      exact Polynomial.notMem_support_iff.mp hi
  have hm : (CentralExactCertificate.mass D w : ℝ) =
      (4096 : ℝ)^D * polyMass A := by
    unfold CentralExactCertificate.mass
    push_cast
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw]
    simp [coeffZ]
  have hA : 0 < polyMass A := by
    have hp := polyMass_prefixFamily_pos (a+d) a 0 (by omega) (by decide)
      (by simp) ((n : ℝ)/4096) (by positivity)
    simpa [A, prefixFamily] using hp
  have hmR : 0 < (CentralExactCertificate.mass D w : ℝ) := by
    rw [hm]
    positivity
  have hmZ : 0 < CentralExactCertificate.mass D w := by exact_mod_cast hmR
  change checkWeights D w (2^60) (B : ℤ) (R2 : ℤ) (xi : ℤ) = true
  unfold checkWeights
  apply decide_eq_true
  refine ⟨by norm_num, by exact_mod_cast hB, hmZ, by positivity,
    by exact_mod_cast hxi, ?_⟩
  intro i _
  let j : ℤ := (i : ℤ)-1
  have h := henv j
  change polyMass A * ((B : ℝ)/2^60) * ((R2 : ℝ)-((j : ℝ)-(xi : ℝ))^2) ≤
    second (coeffZ A) j at h
  have hsc : 0 ≤ (4096 : ℝ)^D*(2 : ℝ)^60 := by positivity
  have hh := mul_le_mul_of_nonneg_left h hsc
  have hR : (B : ℝ)*((R2 : ℝ)-((j : ℝ)-(xi : ℝ))^2)*
      (CentralExactCertificate.mass D w : ℝ) ≤
    (2 : ℝ)^60*(2*(w j : ℝ)-(w (j-1) : ℝ)-(w (j+1) : ℝ)) := by
    rw [hm, hw j, hw (j-1), hw (j+1)]
    unfold second at hh
    convert hh using 1 <;> ring
  change (B : ℤ)*((R2 : ℤ)-(j-(xi : ℤ))^2)*
      CentralExactCertificate.mass D w ≤ (2 : ℤ)^60*delta w j
  unfold delta
  exact_mod_cast hR

end Swarm.BBFM7.AdaptiveReferenceComplete
