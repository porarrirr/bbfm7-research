import BBFM.Binary.BlockMonotonicity
import BBFM.Binary.Results

open Polynomial BinaryResearch

namespace Swarm.BBFM7.ScaleHierarchy
noncomputable section

/-- A two-parameter exact source-block recursion. The scale d controls
the stretched jump and half-source; A is an arbitrary ordinary mask. -/
def scaled (d : ℕ) (A : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | m + 1 => (jump m).comp (X ^ d) * scaled d A m +
      A ^ (m + 1) * (numB (m + 1)).comp (X ^ (2 * d))

def sparse (d : ℕ) : ℤ[X] := 1 + X ^ (2 * d)
def half (d r : ℕ) : ℤ[X] := (jump r).comp (X ^ (2 * d))
def smooth (d : ℕ) (A : ℤ[X]) (m : ℕ) : ℤ[X] :=
  A ^ m * (numB m).comp (X ^ (2 * d))

lemma jump_comp_even (d r : ℕ) :
    (jump (2 * r)).comp (X ^ d) = sparse d := by
  rw [jump_even_index, sparse]
  simp only [add_comp, one_comp, pow_comp, X_comp, ← pow_mul, Nat.mul_comm d 2]

lemma jump_comp_odd (d r : ℕ) :
    (jump (2 * r + 1)).comp (X ^ d) = sparse d * half d r := by
  rw [jump_odd_index, sparse, half]
  simp only [mul_comp, add_comp, one_comp, pow_comp, X_comp, comp_assoc,
    ← pow_mul, Nat.mul_comm d 2]

lemma raw_even (d : ℕ) (A : ℤ[X]) (r : ℕ) :
    scaled d A (2 * r + 1) =
      sparse d * scaled d A (2 * r) + smooth d A (2 * r + 1) := by
  change (jump (2 * r)).comp (X ^ d) * scaled d A (2 * r) +
    smooth d A (2 * r + 1) = _
  rw [jump_comp_even]

lemma raw_odd (d : ℕ) (A : ℤ[X]) (r : ℕ) :
    scaled d A (2 * r + 2) =
      sparse d * half d r * scaled d A (2 * r + 1) +
        smooth d A (2 * r + 2) := by
  change (jump (2 * r + 1)).comp (X ^ d) * scaled d A (2 * r + 1) +
    smooth d A (2 * r + 2) = _
  rw [jump_comp_odd]

lemma smooth_even_odd (d : ℕ) (A : ℤ[X]) (r : ℕ) :
    smooth d A (2 * r + 1) = A * smooth d A (2 * r) := by
  simp only [smooth, numB_odd, pow_succ', mul_assoc]

lemma smooth_odd_even (d : ℕ) (A : ℤ[X]) (r : ℕ) :
    smooth d A (2 * r + 2) =
      A * half d r * smooth d A (2 * r + 1) +
      sparse d ^ (2 * r + 2) *
        ((A ^ 2) ^ (r + 1) * (numB (r + 1)).comp (X ^ (4 * d))) := by
  rw [smooth, smooth, numB_even_recurrence r, numB_odd r, sparse, half]
  simp only [add_comp, mul_comp, pow_comp, one_comp, X_comp, comp_assoc, ← pow_mul]
  simp only [show 2 * (r + 1) = 2 * r + 2 by omega,
    show 2 * d * 2 = 4 * d by omega]
  have hp : A ^ (2 * r + 2) = A * A ^ (2 * r + 1) := by
    exact pow_succ' A (2 * r + 1)
  simp only [hp]
  ring

lemma doubled_step (d : ℕ) (A : ℤ[X]) (r : ℕ) :
    scaled (2 * d) (A ^ 2) (r + 1) =
      half d r * scaled (2 * d) (A ^ 2) r +
        (A ^ 2) ^ (r + 1) * (numB (r + 1)).comp (X ^ (4 * d)) := by
  rw [scaled, half, show 2 * (2 * d) = 4 * d by omega]

/-- Switching from a sparse mask B to an ordinary mask A can be done
without subtraction once the next remainder is introduced. -/
lemma switch (A B H q old S R : ℤ[X])
    (hraw : q = B * H * old + S) (hnew : q = A * H * old + R) :
    B * q + A * S = A * q + B * R := by
  calc
    B * q + A * S = B * q + A * (q - B * H * old) := by rw [hraw]; ring
    _ = A * q + B * (q - A * H * old) := by ring
    _ = A * q + B * R := by rw [hnew]; ring

lemma split_odd_from_even (d : ℕ) (A : ℤ[X]) (r : ℕ)
    (he : scaled d A (2 * r + 1) =
      A * scaled d A (2 * r) + sparse d ^ (2 * r + 1) *
        scaled (2 * d) (A ^ 2) r) :
    scaled d A (2 * r + 2) =
      A * half d r * scaled d A (2 * r + 1) +
      sparse d ^ (2 * r + 2) * scaled (2 * d) (A ^ 2) (r + 1) := by
  have hsw := switch A (sparse d) 1 (scaled d A (2 * r + 1))
    (scaled d A (2 * r)) (smooth d A (2 * r + 1))
    (sparse d ^ (2 * r + 1) * scaled (2 * d) (A ^ 2) r)
    (by simpa only [mul_one] using raw_even d A r)
    (by simpa only [mul_one] using he)
  calc
    scaled d A (2 * r + 2) =
        half d r * (sparse d * scaled d A (2 * r + 1) +
          A * smooth d A (2 * r + 1)) +
        sparse d ^ (2 * r + 2) *
          ((A ^ 2) ^ (r + 1) * (numB (r + 1)).comp (X ^ (4 * d))) := by
      rw [raw_odd, smooth_odd_even]
      ring
    _ = _ := by
      rw [hsw, doubled_step,
        show sparse d ^ (2 * r + 2) = sparse d * sparse d ^ (2 * r + 1) by
          exact pow_succ' (sparse d) (2 * r + 1)]
      ring

lemma split_even_from_previous_odd (d : ℕ) (A : ℤ[X]) (r : ℕ)
    (ho : scaled d A (2 * r + 2) =
      A * half d r * scaled d A (2 * r + 1) +
      sparse d ^ (2 * r + 2) * scaled (2 * d) (A ^ 2) (r + 1)) :
    scaled d A (2 * (r + 1) + 1) =
      A * scaled d A (2 * (r + 1)) +
      sparse d ^ (2 * (r + 1) + 1) * scaled (2 * d) (A ^ 2) (r + 1) := by
  have hsw := switch A (sparse d) (half d r) (scaled d A (2 * r + 2))
    (scaled d A (2 * r + 1)) (smooth d A (2 * r + 2))
    (sparse d ^ (2 * r + 2) * scaled (2 * d) (A ^ 2) (r + 1))
    (raw_odd d A r) ho
  rw [raw_even, smooth_even_odd,
    show 2 * (r + 1) = 2 * r + 2 by omega, hsw,
    show sparse d ^ (2 * r + 2 + 1) = sparse d * sparse d ^ (2 * r + 2) by
      exact pow_succ' (sparse d) (2 * r + 2), mul_assoc]

lemma split_zero (d : ℕ) (A : ℤ[X]) :
    scaled d A (2 * 0 + 1) =
      A * scaled d A (2 * 0) +
        sparse d ^ (2 * 0 + 1) * scaled (2 * d) (A ^ 2) 0 := by
  have h1 : numB 1 = 1 := by
    have hodd := numB_odd 0
    norm_num at hodd
    exact hodd.trans numB_zero
  rw [raw_even]
  simp [smooth, scaled, h1]
  ring

/-- Exact two-parity positive splitting at every scale. The doubled-scale
recursion has half the index and the squared ordinary mask. -/
theorem split_pair (d : ℕ) (A : ℤ[X]) (r : ℕ) :
    (scaled d A (2 * r + 1) =
      A * scaled d A (2 * r) + sparse d ^ (2 * r + 1) *
        scaled (2 * d) (A ^ 2) r) ∧
    (scaled d A (2 * r + 2) =
      A * half d r * scaled d A (2 * r + 1) +
        sparse d ^ (2 * r + 2) * scaled (2 * d) (A ^ 2) (r + 1)) := by
  induction r with
  | zero =>
    have he := split_zero d A
    exact ⟨he, split_odd_from_even d A 0 he⟩
  | succ r ih =>
    have he := split_even_from_previous_odd d A r ih.2
    exact ⟨he, split_odd_from_even d A (r + 1) he⟩

def scaledHalf (d m : ℕ) : ℤ[X] :=
  if m % 2 = 0 then 1 else half d (m / 2)

/-- All-index hierarchy: every step adds a genuine positive contribution at
the next dyadic scale. This identity has no curvature assumptions. -/
theorem split (d : ℕ) (A : ℤ[X]) (m : ℕ) :
    scaled d A (m + 1) =
      A * scaledHalf d m * scaled d A m +
      sparse d ^ (m + 1) * scaled (2 * d) (A ^ 2) ((m + 1) / 2) := by
  rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
  · rw [hr]
    simpa only [scaledHalf, show (2 * r) % 2 = 0 by omega,
      ite_eq_left rfl, ite_true, mul_one, show (2 * r + 1) / 2 = r by omega] using (split_pair d A r).1
  · rw [hr]
    simpa only [scaledHalf, show (2 * r + 1) % 2 = 1 by omega,
      one_ne_zero, ite_false, show (2 * r + 1) / 2 = r by omega,
      show (2 * r + 1 + 1) / 2 = r + 1 by omega] using (split_pair d A r).2

/-- The hierarchy starts with the literal public source, not a surrogate
coefficient sequence. -/
theorem source_identification (m : ℕ) :
    scaled 1 ((1 + X) ^ 2) m = numB (2 * m) := by
  induction m with
  | zero => simp [scaled, numB_zero]
  | succ m ih =>
    rw [scaled, ih, ← pow_mul,
      show 2 * (m + 1) = 2 * m + 2 by omega, numB_even_recurrence m]
    simp

lemma coeff_power_nonneg (A : ℤ[X]) (hA : ∀ k : ℕ, 0 ≤ A.coeff k)
    (n k : ℕ) : 0 ≤ (A ^ n).coeff k := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg _ _ ih hA k

theorem scaled_nonneg (d : ℕ) (hd : 0 < d) (A : ℤ[X])
    (hA : ∀ k : ℕ, 0 ≤ A.coeff k) (m k : ℕ) :
    0 ≤ (scaled d A m).coeff k := by
  induction m generalizing k with
  | zero =>
    simp only [scaled, coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [scaled, coeff_add]
    apply add_nonneg
    · exact coeff_mul_nonneg _ _
        (nonneg_comp_X_pow _ d hd (fun j => (jump_coeff_bounded m j).1)) ih k
    · exact coeff_mul_nonneg _ _ (coeff_power_nonneg A hA _)
        (nonneg_comp_X_pow _ (2 * d) (by omega) (numB_nonneg _)) k

end
end Swarm.BBFM7.ScaleHierarchy
