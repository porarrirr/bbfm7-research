import BBFM.Binary.Results
import BBFM.Binary.Unimodality.PackedBinary
import BBFM.Binary.BlockMonotonicity

open Polynomial BinaryResearch BinaryCertificate

namespace Swarm.BBFM7BulkSlope
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Extract an individual coefficient from the verified carry-free numerator
evaluation, without trusting an externally supplied coefficient list. -/
theorem numerator_coeff_packed_digit (m b k : ℕ)
    (hbase : packedEven m 1 < b) :
    (numB (2 * m)).coeff k =
      ((packedEven m b / b ^ k % b : ℕ) : ℤ) := by
  let q := coeffList (numB (2 * m)) (2 * center (2 * m))
  have heq : listPoly q = numB (2 * m) :=
    listPoly_coeffList _ _ (numB_support _) (numB_nonneg _)
  have hev (a : ℕ) : Nat.ofDigits a q = packedEven m a := by
    have h : ((Nat.ofDigits a q : ℕ) : ℤ) = (packedEven m a : ℤ) := by
      rw [← listPoly_eval, heq, numB_eval_packed]
    exact_mod_cast h
  have hb : 0 < b := by omega
  have hq : ∀ a ∈ q, a < b := by
    intro a ha
    have h := mem_le_ofDigits_one q ha
    rw [hev] at h
    omega
  calc
    (numB (2 * m)).coeff k = (listPoly q).coeff k := congrArg (fun P : ℤ[X] => P.coeff k) heq.symm
    _ = ((Nat.ofDigits b q / b ^ k % b : ℕ) : ℤ) := by
      rw [listPoly_coeff, getD_eq_packed_digit q b hb hq k]
    _ = ((packedEven m b / b ^ k % b : ℕ) : ℤ) := by rw [hev]

private def base : ℕ := 2 ^ 320
private def digit (v k : ℕ) : ℕ := v / base ^ k % base
private lemma base78 : packedEven 78 1 < base := by decide +kernel
private lemma base79 : packedEven 79 1 < base := by decide +kernel

private lemma witness :
    let u := packedEven 78 base
    let v := packedEven 79 base
    (digit u 453 + digit u 451) * digit v 452 >
      (digit u 452 + digit u 450) * digit v 453 := by
  decide +kernel

private noncomputable def A : ℤ[X] := jump 78 * numB 156
private noncomputable def B : ℤ[X] := (1 + X) ^ 158 * (numB 79).comp (X ^ 2)

private lemma row_identity : numB 158 = A + B := by
  exact numB_even_recurrence 78

private lemma geom_coeff (k : ℕ) (hk : 2 ≤ k) :
    A.coeff k = (numB 156).coeff k + (numB 156).coeff (k - 2) := by
  unfold A
  rw [show jump 78 = 1 + X ^ 2 from jump_even_index 39,
    add_mul, one_mul, coeff_add, coeff_X_pow_mul']
  simp [hk]

/-- Adjacent ratio ordering fails even in the induction range m >= 50.
This refutes a proposed sufficient method, not revised Conjecture 7. -/
theorem recurrence_ratio_rises_at_m79 :
    A.coeff 453 * B.coeff 452 > A.coeff 452 * B.coeff 453 := by
  have h450 : (numB 156).coeff 450 = (digit (packedEven 78 base) 450 : ℤ) :=
    numerator_coeff_packed_digit 78 base 450 base78
  have h451 : (numB 156).coeff 451 = (digit (packedEven 78 base) 451 : ℤ) :=
    numerator_coeff_packed_digit 78 base 451 base78
  have h452 : (numB 156).coeff 452 = (digit (packedEven 78 base) 452 : ℤ) :=
    numerator_coeff_packed_digit 78 base 452 base78
  have h453 : (numB 156).coeff 453 = (digit (packedEven 78 base) 453 : ℤ) :=
    numerator_coeff_packed_digit 78 base 453 base78
  have hv452 : (numB 158).coeff 452 = (digit (packedEven 79 base) 452 : ℤ) :=
    numerator_coeff_packed_digit 79 base 452 base79
  have hv453 : (numB 158).coeff 453 = (digit (packedEven 79 base) 453 : ℤ) :=
    numerator_coeff_packed_digit 79 base 453 base79
  have ha452 : A.coeff 452 = (numB 156).coeff 452 + (numB 156).coeff 450 :=
    geom_coeff 452 (by decide)
  have ha453 : A.coeff 453 = (numB 156).coeff 453 + (numB 156).coeff 451 :=
    geom_coeff 453 (by decide)
  have hNat :
      (digit (packedEven 78 base) 453 + digit (packedEven 78 base) 451) *
          digit (packedEven 79 base) 452 >
      (digit (packedEven 78 base) 452 + digit (packedEven 78 base) 450) *
          digit (packedEven 79 base) 453 := witness
  have hInt :
      ((digit (packedEven 78 base) 453 : ℤ) + (digit (packedEven 78 base) 451 : ℤ)) *
          (digit (packedEven 79 base) 452 : ℤ) >
      ((digit (packedEven 78 base) 452 : ℤ) + (digit (packedEven 78 base) 450 : ℤ)) *
          (digit (packedEven 79 base) 453 : ℤ) := by
    exact_mod_cast hNat
  rw [← h450, ← h451, ← h452, ← h453, ← hv452, ← hv453, ← ha452, ← ha453] at hInt
  rw [row_identity, coeff_add, coeff_add] at hInt
  nlinarith only [hInt]

/-- The actual universal left-half ratio-ordering claim in the induction range
has a counterexample. -/
theorem no_uniform_decreasing_ratio :
    ¬ (∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k + 1 ≤ center (2 * m) →
      (jump (m - 1) * numB (2 * (m - 1))).coeff (k + 1) *
          ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff k ≤
      (jump (m - 1) * numB (2 * (m - 1))).coeff k *
          ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff (k + 1)) := by
  intro h
  have hc : 453 ≤ center 158 := by decide +kernel
  have hle : A.coeff 453 * B.coeff 452 ≤ A.coeff 452 * B.coeff 453 :=
    h 79 (by decide) 452 (by decide) hc
  exact (not_le_of_gt recurrence_ratio_rises_at_m79) hle

end Swarm.BBFM7BulkSlope

#print axioms Swarm.BBFM7BulkSlope.no_uniform_decreasing_ratio
