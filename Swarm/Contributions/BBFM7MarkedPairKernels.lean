import BBFM.Binary.Results
import BBFM.Binary.BlockMonotonicity
import Mathlib.Algebra.Polynomial.Derivative

open Polynomial Finset BinaryResearch

namespace Swarm.BBFM7.MarkedPairs

noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def Z : ℤ[X] := (1 + X)^2
def Y : ℤ[X] := 1 + X^2

/-- The complete homogeneous sum in the two degree-two masks. -/
def pairSum : ℕ → ℤ[X]
  | 0 => 1
  | s+1 => Z * pairSum s + Y^(s+1)

/-- All members with a+s=m have the same degree 2m. -/
def kernel (a s : ℕ) : ℤ[X] := Z^a * pairSum s

def oneMarked (a s : ℕ) : ℤ[X] := Z^a * Y^s

def good (a s : ℕ) : ℤ[X] := Z^(a+s+1) - Z^a * Y^(s+1)

lemma Z_sub_Y : Z - Y = C (2 : ℤ) * X := by
  unfold Z Y
  norm_num <;> ring

lemma Z_nonneg (k : ℕ) : 0 ≤ Z.coeff k := binomial_coeff_nonneg 2 k

lemma Y_nonneg (k : ℕ) : 0 ≤ Y.coeff k := by
  simp only [Y, coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> norm_num

lemma coeff_pow_nonneg (P : ℤ[X]) (hP : ∀ k, 0 ≤ P.coeff k) (r : ℕ) :
    ∀ k, 0 ≤ (P^r).coeff k := by
  induction r with
  | zero =>
      intro k
      simp only [pow_zero, coeff_one]
      split_ifs <;> norm_num
  | succ r ih =>
      intro k
      rw [pow_succ]
      exact coeff_mul_nonneg _ _ ih hP k

lemma pairSum_nonneg (s : ℕ) : ∀ k, 0 ≤ (pairSum s).coeff k := by
  induction s with
  | zero =>
      intro k
      simp only [pairSum, coeff_one]
      split_ifs <;> norm_num
  | succ s ih =>
      intro k
      rw [pairSum, coeff_add]
      exact add_nonneg (coeff_mul_nonneg _ _ Z_nonneg ih k)
        (coeff_pow_nonneg _ Y_nonneg _ k)

lemma kernel_nonneg (a s k : ℕ) : 0 ≤ (kernel a s).coeff k :=
  coeff_mul_nonneg _ _ (coeff_pow_nonneg _ Z_nonneg _) (pairSum_nonneg s) k

lemma oneMarked_nonneg (a s k : ℕ) : 0 ≤ (oneMarked a s).coeff k :=
  coeff_mul_nonneg _ _ (coeff_pow_nonneg _ Z_nonneg _) (coeff_pow_nonneg _ Y_nonneg _) k

/-- Exact positive multiplicity bound: the coefficient counts with just one
marked split pair are contained in those with at least one marked split pair. -/
lemma pairSum_minus_nonneg (s : ℕ) :
    ∀ k, 0 ≤ (pairSum s - C ((s : ℤ)+1)*Y^s).coeff k := by
  induction s with
  | zero =>
      intro k
      simp [pairSum]
  | succ s ih =>
      intro k
      have he :
          pairSum (s+1) - C (((s+1 : ℕ) : ℤ)+1)*Y^(s+1) =
            Z*(pairSum s-C ((s : ℤ)+1)*Y^s) +
              C ((s : ℤ)+1)*(C (2 : ℤ)*X)*Y^s := by
        rw [pairSum, ← Z_sub_Y, pow_succ]
        push_cast
        simp only [C_add, C_1]
        ring
      rw [he, coeff_add]
      apply add_nonneg
      · exact coeff_mul_nonneg _ _ Z_nonneg ih k
      · rw [mul_assoc, coeff_C_mul]
        apply mul_nonneg (by positivity)
        apply coeff_mul_nonneg
        · intro i
          rw [coeff_C_mul, coeff_X]
          split_ifs <;> norm_num
        · exact coeff_pow_nonneg _ Y_nonneg _

lemma kernel_dominates (a s k : ℕ) :
    ((s : ℤ)+1)*(oneMarked a s).coeff k ≤ (kernel a s).coeff k := by
  have h := coeff_mul_nonneg (Z^a) (pairSum s-C ((s : ℤ)+1)*Y^s)
    (coeff_pow_nonneg _ Z_nonneg _) (pairSum_minus_nonneg s) k
  have he : Z^a*(pairSum s-C ((s : ℤ)+1)*Y^s) =
      kernel a s-C ((s : ℤ)+1)*oneMarked a s := by
    unfold kernel oneMarked
    ring
  rw [he, coeff_sub, coeff_C_mul] at h
  omega

/-- Telescoping identity for the positive kernel; no division of polynomials. -/
lemma pairSum_telescope (s : ℕ) :
    C (2 : ℤ)*X*pairSum s = Z^(s+1)-Y^(s+1) := by
  induction s with
  | zero =>
      rw [pairSum]
      simpa using Z_sub_Y.symm
  | succ s ih =>
      calc
        _ = Z*(C (2 : ℤ)*X*pairSum s)+C (2 : ℤ)*X*Y^(s+1) := by
          rw [pairSum]
          ring
        _ = _ := by
          rw [ih, ← Z_sub_Y]
          rw [pow_succ Z (s+1), pow_succ Y (s+1)]
          ring

theorem good_identity (a s : ℕ) :
    good a s = C (2 : ℤ)*X*kernel a s := by
  unfold good kernel
  calc
    _ = Z^a*(Z^(s+1)-Y^(s+1)) := by
      rw [mul_sub, ← pow_add] <;> congr 2 <;> omega
    _ = _ := by rw [← pairSum_telescope]; ring

lemma good_coeff (a s k : ℕ) : (good a s).coeff (k+1) = 2*(kernel a s).coeff k := by
  rw [good_identity, mul_assoc, coeff_C_mul, coeff_X_mul]

lemma derivative_Z_euler : (1+X)*derivative Z = C (2 : ℤ)*Z := by
  unfold Z
  rw [derivative_pow_succ (1+X) 1]
  norm_num [derivative_add, derivative_X] <;> ring

lemma derivative_Z_pow_euler (a : ℕ) :
    (1+X)*derivative (Z^a) = C (2*(a : ℤ))*Z^a := by
  induction a with
  | zero => simp
  | succ a ih =>
      calc
        _ = ((1+X)*derivative (Z^a))*Z+Z^a*((1+X)*derivative Z) := by
          rw [pow_succ, derivative_mul]
          ring
        _ = _ := by
          rw [ih, derivative_Z_euler, pow_succ]
          push_cast
          rw [show (2 : ℤ)*((a : ℤ)+1)=2*(a : ℤ)+2 by ring, C_add]
          ring

lemma derivative_Y : derivative Y = C (2 : ℤ)*X := by
  simp [Y, derivative_add, derivative_X_sq]

/-- The exact Euler equation for good subsets. The inhomogeneous term
counts the sets with just one marked singly occupied pair. -/
theorem good_euler (a s : ℕ) :
    (1+X)*derivative (good a s) =
      C (2*((a : ℤ)+(s : ℤ)+1))*good a s +
        C (2*((s : ℤ)+1))*(1-X)*oneMarked a s := by
  have hprod :
      (1+X)*derivative (Z^a*Y^(s+1)) =
        ((1+X)*derivative (Z^a))*Y^(s+1) +
        Z^a*((1+X)*derivative (Y^(s+1))) := by
    rw [derivative_mul]
    ring
  unfold good oneMarked
  rw [derivative_sub, mul_sub, derivative_Z_pow_euler, hprod, derivative_Z_pow_euler,
    derivative_pow_succ, derivative_Y]
  push_cast
  rw [show (2 : ℤ)*((a : ℤ)+(s : ℤ)+1)=2*(a : ℤ)+2*((s : ℤ)+1) by ring]
  simp only [C_add, C_mul, C_1, pow_succ Y s]
  unfold Y
  ring

/-- Exact adjacent coefficient recurrence for the whole two-parameter family. -/
theorem kernel_euler_coeff (a s k : ℕ) :
    ((k : ℤ)+2)*(kernel a s).coeff (k+1) -
      (2*((a : ℤ)+(s : ℤ))+1-(k : ℤ))*(kernel a s).coeff k =
      ((s : ℤ)+1)*((oneMarked a s).coeff (k+1)-(oneMarked a s).coeff k) := by
  -- Expose the coefficient of the signed linear factor before the cast arithmetic.
  have he : (C (2*((s : ℤ)+1))*(1-X)*oneMarked a s).coeff (k+1) =
      2*((s : ℤ)+1)*((oneMarked a s).coeff (k+1)-(oneMarked a s).coeff k) := by
    rw [mul_assoc, coeff_C_mul, sub_mul, one_mul, coeff_sub, coeff_X_mul]
  -- Re-extract using explicit rewrites, independent of simplifier orientation.
  have h' := congrArg (fun P : ℤ[X] => P.coeff (k+1)) (good_euler a s)
  rw [add_mul, one_mul, coeff_add, coeff_X_mul, coeff_derivative, coeff_derivative,
    coeff_add, coeff_C_mul, he] at h'
  simp only [good_coeff, Nat.cast_add, Nat.cast_one] at h'
  nlinarith only [h']

/-- The lower and upper ratio envelopes meet at adjacent indices. This
is stronger than individual log-concavity and holds through zero tails. -/
theorem kernel_ratio_sandwich (a s k : ℕ) :
    (2*((a : ℤ)+(s : ℤ))-(k : ℤ))*(kernel a s).coeff k ≤
      ((k : ℤ)+2)*(kernel a s).coeff (k+1) ∧
    ((k : ℤ)+1)*(kernel a s).coeff (k+1) ≤
      (2*((a : ℤ)+(s : ℤ))+1-(k : ℤ))*(kernel a s).coeff k := by
  have he := kernel_euler_coeff a s k
  have h₀ := kernel_dominates a s k
  have h₁ := kernel_dominates a s (k+1)
  have h₂ := mul_nonneg (show 0 ≤ (s : ℤ)+1 by positivity) (oneMarked_nonneg a s k)
  have h₃ := mul_nonneg (show 0 ≤ (s : ℤ)+1 by positivity) (oneMarked_nonneg a s (k+1))
  constructor <;> nlinarith only [he,h₀,h₁,h₂,h₃]

/-- Full ordered-pair cross inequality, for ANY two kernels of the same
degree and ANY two ordered internal indices. In particular the entire
family is pairwise strongly synchronized (including each member's LC). -/
theorem kernel_cross (a s b t i j : ℕ) (hdeg : a+s=b+t)
    (hi : 1 ≤ i) (hij : i ≤ j) :
    (kernel a s).coeff (i-1)*(kernel b t).coeff (j+1) ≤
      (kernel a s).coeff i*(kernel b t).coeff j := by
  let A := (kernel a s).coeff (i-1)
  let B := (kernel a s).coeff i
  let Cc := (kernel b t).coeff j
  let D := (kernel b t).coeff (j+1)
  have ha : 0 ≤ A := kernel_nonneg _ _ _
  have hb : 0 ≤ B := kernel_nonneg _ _ _
  have hc : 0 ≤ Cc := kernel_nonneg _ _ _
  have hL := (kernel_ratio_sandwich a s (i-1)).1
  rw [Nat.sub_add_cancel hi, Nat.cast_sub hi, Nat.cast_one] at hL
  have hL' : (2*((a : ℤ)+(s : ℤ))+1-(i : ℤ))*A ≤ ((i : ℤ)+1)*B := by
    dsimp [A,B]
    convert hL using 1 <;> ring
  have hR : ((j : ℤ)+1)*D ≤
      (2*((a : ℤ)+(s : ℤ))+1-(j : ℤ))*Cc := by
    have he := (kernel_ratio_sandwich b t j).2
    have h : (a : ℤ)+(s : ℤ)=(b : ℤ)+(t : ℤ) := by exact_mod_cast hdeg
    rw [h]
    exact he
  have hji : (i : ℤ) ≤ j := by exact_mod_cast hij
  have hsum : ((j : ℤ)+1)*(A*D) ≤ ((j : ℤ)+1)*(B*Cc) := by
    have h₁ := mul_le_mul_of_nonneg_left hR ha
    have h₂ := mul_le_mul_of_nonneg_right hL' hc
    have h₃ := mul_nonneg (sub_nonneg.mpr hji) (mul_nonneg ha hc)
    have h₄ := mul_nonneg (sub_nonneg.mpr hji) (mul_nonneg hb hc)
    nlinarith only [h₁,h₂,h₃,h₄]
  exact (mul_le_mul_iff_right₀ (show 0 < (j : ℤ)+1 by positivity)).mp hsum

theorem kernel_logconcave (a s : ℕ) : CoeffLogConcave (kernel a s) := by
  intro k hk
  simpa only [pow_two] using kernel_cross a s a s k k rfl hk le_rfl

end
end Swarm.BBFM7.MarkedPairs

#print axioms Swarm.BBFM7.MarkedPairs.kernel_ratio_sandwich
#print axioms Swarm.BBFM7.MarkedPairs.kernel_cross
