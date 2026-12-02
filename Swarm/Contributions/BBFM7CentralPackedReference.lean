import Swarm.Contributions.BBFM7CentralPackedEngine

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
open Swarm.BBFM7.CentralPackedEngine
open scoped BigOperators

namespace Swarm.BBFM7.CentralPackedReference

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
    ring_nf at hh ⊢
    exact hh
  change (B : ℤ)*((R2 : ℤ)-(j-(xi : ℤ))^2)*
      CentralExactCertificate.mass D w ≤ (2 : ℤ)^60*delta w j
  unfold delta
  exact_mod_cast hR

/-- A direct real-envelope proof on each concrete packed acceptance is
enough for the full reference equality, including every one of the 33
source prefixes. The optimized proof can use any rigorous lower array,
rather than reproduce the uncompressed reference calculation. -/
theorem packed_sound_of_envelopes
    (H : ∀ (g : ℕ × List Task) (M : ℕ) (i : Fin (concreteRow M).length),
      g ∈ schedule 13 0 allTasks → g.1 = taskTilt (M,i.val) →
      (M,i.val) ∈ g.2 → taskInGroup g (M,i.val) = true →
      ∀ p : Fin 33,
        let w := atWitness (concreteRow M) i.val
        let d := 32-p.val
        let a := M-d
        let A := tiltedPoly (prefixNumerator (a+d) a) ((w.n : ℝ)/4096)
        0 < w.B ∧ w.modeAt p.val ≤ prefixDegree a d ∧
          ∀ j : ℤ, polyMass A * ((w.B : ℝ)/2^60) *
            ((w.R2 : ℝ)-((j : ℝ)-(w.modeAt p.val : ℝ))^2) ≤
              second (coeffZ A) j) :
    ReplaySound := by
  intro g M i hg hn ht hc p
  have hp := H g M i hg hn ht hc p
  exact referenceCheck_complete _ _ _ _ _ _ hp.1 hp.2.1 hp.2.2

end Swarm.BBFM7.CentralPackedReference

#print axioms Swarm.BBFM7.CentralPackedReference.referenceCheck_complete
#print axioms Swarm.BBFM7.CentralPackedReference.packed_sound_of_envelopes
