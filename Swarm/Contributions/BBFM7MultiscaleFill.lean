import BBFM.Binary.BlockMonotonicity
import BBFM.Binary.UniformProducts
import BBFM.Binary.Results

open Polynomial BinaryResearch BinaryShape

namespace Swarm.BBFM7.MultiscaleFill
noncomputable section

/-- Half of the jump after removing its first sparse binary factor. -/
def halfJump (m : ℕ) : ℤ[X] :=
  if m % 2 = 0 then 1 else (jump (m / 2)).comp (X ^ 2)

lemma halfJump_even (r : ℕ) : halfJump (2 * r) = 1 := by
  simp [halfJump, show (2 * r) % 2 = 0 by omega]

lemma halfJump_odd (r : ℕ) :
    halfJump (2 * r + 1) = (jump r).comp (X ^ 2) := by
  simp [halfJump, show (2 * r + 1) % 2 = 1 by omega,
    show (2 * r + 1) / 2 = r by omega]

lemma jump_factor (m : ℕ) : jump m = (1 + X ^ 2) * halfJump m := by
  rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
  · rw [hr, jump_even_index, halfJump_even, mul_one]
  · rw [hr, jump_odd_index, halfJump_odd]

def smoothing (m : ℕ) : ℤ[X] :=
  (1 + X) ^ (2 * m + 2) * (numB (m + 1)).comp (X ^ 2)

def firstGeom (m : ℕ) : ℤ[X] :=
  (1 + X) ^ 2 * halfJump m * numB (2 * m)

def firstRemainder (m : ℕ) : ℤ[X] :=
  smoothing m - 2 * X * halfJump m * numB (2 * m)

def freshBlock (r : ℕ) : ℤ[X] :=
  (1 + X) ^ (2 * (2 * r + 1) + 2) * (1 + X ^ 2) ^ (2 * r + 2) *
    (numB (r + 1)).comp (X ^ 4)

lemma source_step (m : ℕ) :
    numB (2 * (m + 1)) = (1 + X ^ 2) * halfJump m * numB (2 * m) +
      smoothing m := by
  rw [show 2 * (m + 1) = 2 * m + 2 by omega,
    numB_even_recurrence m, jump_factor m, smoothing]

lemma first_fill (m : ℕ) :
    numB (2 * m + 2) = firstGeom m + firstRemainder m := by
  rw [numB_even_recurrence m, jump_factor m, firstGeom, firstRemainder, smoothing]
  ring

lemma smoothing_even_step (r : ℕ) :
    smoothing (2 * r + 2) = (1 + X) ^ 2 * smoothing (2 * r + 1) := by
  unfold smoothing
  have h := numB_odd (r + 1)
  rw [show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by omega,
    show 2 * (r + 1) = 2 * r + 1 + 1 by omega] at h
  rw [h, show 2 * (2 * r + 2) + 2 = 2 + (2 * (2 * r + 1) + 2) by omega,
    pow_add, mul_assoc]

lemma smoothing_odd_step (r : ℕ) :
    smoothing (2 * r + 1) =
      (1 + X) ^ 2 * (jump r).comp (X ^ 2) * smoothing (2 * r) +
        freshBlock r := by
  unfold smoothing freshBlock
  rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega,
    numB_even_recurrence r, numB_odd r]
  simp only [add_comp, mul_comp, pow_comp, one_comp, X_comp, comp_assoc, ← pow_mul]
  norm_num
  have hp : (1 + X : ℤ[X]) ^ (2 * (2 * r + 1) + 2) =
      (1 + X) ^ 2 * (1 + X) ^ (2 * (2 * r) + 2) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [hp]
  ring

/-- At an even previous index the half jump is trivial; the old remainder
acquires exactly one stride-two Bernoulli factor. -/
theorem remainder_even_step (r : ℕ) :
    firstRemainder (2 * r + 2) =
      (1 + X ^ 2) * firstRemainder (2 * r + 1) := by
  have hh := halfJump_even (r + 1)
  rw [show 2 * (r + 1) = 2 * r + 2 by omega] at hh
  have hs := source_step (2 * r + 1)
  rw [show 2 * r + 1 + 1 = 2 * r + 2 by omega] at hs
  unfold firstRemainder
  rw [hh, smoothing_even_step, hs]
  ring

/-- At the other parity the remainder grows by a positive block on the
quarter-index grid. Unlike its original definition, this recurrence contains
no subtraction. -/
theorem remainder_odd_step (r : ℕ) :
    firstRemainder (2 * r + 1) =
      (1 + X ^ 2) * (jump r).comp (X ^ 2) * firstRemainder (2 * r) +
        freshBlock r := by
  unfold firstRemainder
  simp only [halfJump_even, halfJump_odd, smoothing_odd_step,
    source_step (2 * r), mul_one]
  ring

lemma remainder_zero : firstRemainder 0 = 1 + X ^ 2 := by
  have h1 : numB 1 = 1 := by
    simpa only [Nat.zero_mul, Nat.zero_add, numB_zero] using numB_odd 0
  norm_num [firstRemainder, smoothing, halfJump, h1, numB_zero]
  <;> ring

/-- A positive multiscale quotient. All stride-two factors common to the
first-fill remainder are removed before analyzing its curvature. -/
def quotient : ℕ → ℤ[X]
  | 0 => 1
  | r + 1 => (jump r).comp (X ^ 2) * quotient r +
      (1 + X) ^ (2 * (2 * r + 1) + 2) * (numB (r + 1)).comp (X ^ 4)

theorem quotient_nonneg (r : ℕ) (k : ℕ) : 0 ≤ (quotient r).coeff k := by
  induction r generalizing k with
  | zero =>
    simp only [quotient, coeff_one]
    split_ifs <;> norm_num
  | succ r ih =>
    rw [quotient, coeff_add]
    apply add_nonneg
    · exact coeff_mul_nonneg _ _
        (nonneg_comp_X_pow _ 2 (by decide) (fun j => (jump_coeff_bounded r j).1)) ih k
    · exact coeff_mul_nonneg _ _ (binomial_coeff_nonneg _)
        (nonneg_comp_X_pow _ 4 (by decide) (numB_nonneg _)) k

theorem remainder_factor_even (r : ℕ) :
    firstRemainder (2 * r) = (1 + X ^ 2) ^ (2 * r + 1) * quotient r := by
  induction r with
  | zero => simpa [quotient] using remainder_zero
  | succ r ih =>
    have hp : (1 + X ^ 2 : ℤ[X]) ^ (2 * r + 2) =
        (1 + X ^ 2) * (1 + X ^ 2) ^ (2 * r + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hq : (1 + X ^ 2 : ℤ[X]) ^ (2 * r + 2 + 1) =
        (1 + X ^ 2) * (1 + X ^ 2) ^ (2 * r + 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, remainder_even_step,
      remainder_odd_step, ih, quotient, freshBlock]
    simp only [hq, hp]
    ring

theorem remainder_factor_odd (r : ℕ) :
    firstRemainder (2 * r + 1) =
      (1 + X ^ 2) ^ (2 * r + 2) * quotient (r + 1) := by
  have hp : (1 + X ^ 2 : ℤ[X]) ^ (2 * r + 2) =
      (1 + X ^ 2) * (1 + X ^ 2) ^ (2 * r + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [remainder_odd_step, remainder_factor_even, quotient, freshBlock]
  simp only [hp]
  ring

/-- Exact all-index factorization of the first-fill remainder. -/
theorem remainder_factor (m : ℕ) :
    firstRemainder m = (1 + X ^ 2) ^ (m + 1) * quotient ((m + 1) / 2) := by
  rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
  · rw [hr, remainder_factor_even, show (2 * r + 1) / 2 = r by omega]
  · rw [hr, remainder_factor_odd, show (2 * r + 1 + 1) / 2 = r + 1 by omega]
    congr 2
    omega

/-- In particular the factorization is coefficientwise positive for all
parameters, including the small bases. -/
theorem remainder_nonneg (m k : ℕ) : 0 ≤ (firstRemainder m).coeff k := by
  rw [remainder_factor]
  apply coeff_mul_nonneg
  · have h := nonneg_comp_X_pow ((1 + X : ℤ[X]) ^ (m + 1)) 2
        (by decide) (binomial_coeff_nonneg _)
    simpa only [pow_comp, add_comp, one_comp, X_comp] using h
  · exact quotient_nonneg _

/-- Half of the source induction steps need no separate sparse-geometric
curvature hypothesis: their first-fill geometric factor is an ordinary
two-fold Bernoulli convolution. -/
theorem even_firstGeom_pc (r : ℕ) (hr : 1 ≤ r) (p : ℤ) (hp : 1 ≤ p)
    (hpc : PowerConcave p (numB (2 * (2 * r)))) :
    PowerConcave (p + 2) (firstGeom (2 * r)) := by
  have hs := shape_interval_positive (numB (2 * (2 * r))) (2 * center (2 * (2 * r)))
    (numB_shape _ (by omega)) (numB_coeff_pos _ (by omega) 0 (by omega))
  have h := (BinaryPowerClosure.binomial_preserves (numB (2 * (2 * r))) 0
    ((2 * center (2 * (2 * r)) : ℕ) : ℤ) p hp hs hpc 2).2
  simpa only [firstGeom, halfJump_even, mul_one, Nat.cast_ofNat] using h

/-- Mixed power defect for the exact first-fill pair. -/
def MixedPC (p : ℤ) (P Q : ℤ[X]) : Prop :=
  ∀ z : ℤ,
    let a := intCoeff P (z - 1)
    let b := intCoeff P z
    let c := intCoeff P (z + 1)
    let A := intCoeff Q (z - 1)
    let B := intCoeff Q z
    let C := intCoeff Q (z + 1)
    (b - a) * (C - B) + (B - A) * (c - b) ≤ p * (2 * b * B - a * C - A * c)

theorem add_pc (p : ℤ) (P Q : ℤ[X]) (hP : PowerConcave p P)
    (hQ : PowerConcave p Q) (hM : MixedPC p P Q) : PowerConcave p (P + Q) := by
  intro z
  have h₁ := hP z
  have h₂ := hQ z
  have h₃ := hM z
  dsimp at h₃
  simp only [intCoeff_add]
  unfold PowerConcaveAt at *
  nlinarith only [h₁, h₂, h₃]

/-- The even-prior-index step reduces to the positive remainder and mixed
curvature at the actual pair; the geometric PC conclusion is unconditional
under the previous source PC invariant. -/
theorem even_first_fill_step (r : ℕ) (hr : 1 ≤ r)
    (hP : PowerConcave ((4 * (r : ℤ)) - 1) (numB (2 * (2 * r))))
    (hR : PowerConcave (4 * (r : ℤ) + 1) (firstRemainder (2 * r)))
    (hM : MixedPC (4 * (r : ℤ) + 1) (firstGeom (2 * r)) (firstRemainder (2 * r))) :
    PowerConcave (4 * (r : ℤ) + 1) (numB (2 * (2 * r) + 2)) := by
  have hg := even_firstGeom_pc r hr (4 * (r : ℤ) - 1) (by omega) hP
  rw [show 4 * (r : ℤ) - 1 + 2 = 4 * (r : ℤ) + 1 by ring] at hg
  rw [first_fill]
  exact add_pc _ _ _ hg hR hM

end
end Swarm.BBFM7.MultiscaleFill
