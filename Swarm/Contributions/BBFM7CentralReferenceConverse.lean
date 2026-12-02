import Swarm.Contributions.BBFM7CentralSourceEnvelope

/-!
# Converse transport to the exact reference checker

A real signed envelope on the literal source implies the original exact
integer Boolean. No evaluation of the slow reference checker is needed.
Together with the verified forward theorem this identifies the exact
semantic contract of the finite certificate.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.PackedCentralSource
open Swarm.BBFM7.CentralExactCertificate
open Swarm.BBFM7.CentralSourceEnvelope

namespace Swarm.BBFM7.CentralReferenceConverse

noncomputable section

theorem reference_of_henv (a d n B R2 xi : ℕ)
    (hB : 0 < B) (hxi : xi ≤ prefixDegree a d)
    (h : ∀ j : ℤ,
      let A := tiltedPoly (prefixNumerator (a+d) a) ((n : ℝ)/4096)
      polyMass A * ((B : ℝ)/2^60) * ((R2 : ℝ)-((j : ℝ)-(xi : ℝ))^2) ≤
        second (coeffZ A) j) :
    referenceCheck a d n B R2 xi = true := by
  let A := tiltedPoly (prefixNumerator (a+d) a) ((n : ℝ)/4096)
  let D := prefixDegree a d
  let w := Swarm.BBFM7.CentralExactCertificate.tiltWeight (packedCoeff a d) D n 4096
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
      · have h := Swarm.BBFM7.CentralExactCertificate.tiltWeight_at (packedCoeff a d) D n 4096 i.toNat hid (by decide)
        rw [Int.toNat_of_nonneg hi] at h
        simpa [w, A, coeffZ, hi, tiltedPoly_coeff, hcast] using h
      · have hD : (D : ℤ) < i := by omega
        have h := Swarm.BBFM7.CentralExactCertificate.tiltWeight_zero (packedCoeff a d) D n 4096 i (Or.inr hD)
        change (Swarm.BBFM7.CentralExactCertificate.tiltWeight (packedCoeff a d) D n 4096 i : ℝ) = _
        rw [h, coeffZ, ite_eq_left hi, hsupp i.toNat (by omega)]
        simp
    · have h := Swarm.BBFM7.CentralExactCertificate.tiltWeight_zero (packedCoeff a d) D n 4096 i (Or.inl (by omega))
      change (Swarm.BBFM7.CentralExactCertificate.tiltWeight (packedCoeff a d) D n 4096 i : ℝ) = _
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
  have hm : (Swarm.BBFM7.CentralExactCertificate.mass D w : ℝ) = (4096 : ℝ)^D * polyMass A := by
    unfold Swarm.BBFM7.CentralExactCertificate.mass
    push_cast
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw]
    simp [coeffZ]
  have hApos : 0 < polyMass A := by
    have hh := polyMass_prefixFamily_pos (a+d) a 0 (by omega) (by decide) trivial
      ((n:ℝ)/4096) (by positivity)
    rw [prefixFamily, ite_eq_left rfl] at hh
    exact hh
  have hmpos : 0 < mass D w := by
    have hh : (0:ℝ) < (mass D w:ℝ) := by rw [hm]; positivity
    exact_mod_cast hh
  change checkWeights D w (2^60) (B:ℤ) (R2:ℤ) (xi:ℤ) = true
  unfold checkWeights
  apply decide_eq_true
  refine ⟨by norm_num, by exact_mod_cast hB, hmpos, by positivity, ?_, ?_⟩
  · exact_mod_cast hxi
  · intro i hi
    let j : ℤ := (i:ℤ)-1
    have hj := h j
    change polyMass A * ((B:ℝ)/2^60) * ((R2:ℝ)-((j:ℝ)-(xi:ℝ))^2) ≤
      second (coeffZ A) j at hj
    have hmul := mul_le_mul_of_nonneg_left hj
      (show 0 ≤ (4096:ℝ)^D*(2:ℝ)^60 by positivity)
    have hL : (4096:ℝ)^D*(2:ℝ)^60*
        (polyMass A*((B:ℝ)/(2:ℝ)^60)*((R2:ℝ)-((j:ℝ)-(xi:ℝ))^2)) =
        (B:ℝ)*((R2:ℝ)-((j:ℝ)-(xi:ℝ))^2)*(mass D w:ℝ) := by
      rw [hm]
      ring
    have hR : (4096:ℝ)^D*(2:ℝ)^60*second (coeffZ A) j =
        (2:ℝ)^60*(2*(w j:ℝ)-(w (j-1):ℝ)-(w (j+1):ℝ)) := by
      rw [hw j, hw (j-1), hw (j+1)]
      unfold second
      ring
    rw [hL,hR] at hmul
    have hI : (B:ℤ)*((R2:ℤ)-(j-(xi:ℤ))^2)*mass D w ≤
        (2:ℤ)^60*delta w j := by
      unfold delta
      exact_mod_cast hmul
    exact hI

end

#print axioms reference_of_henv

end Swarm.BBFM7.CentralReferenceConverse
