import BBFM.Binary.RefinementSmoothing
import BBFM.Binary.SourceCentralLCFinite

/-!
# Double Power-Concavity Route for `BBFM.RevisedConjecture7`

Weakening the conjectured inductive invariant from `PowerConcave (n - 1) (numB n)`
to `PowerConcave (2 * n - 1) (numB n)` (parameter `4 * m - 1` at `n = 2 * m`)
preserves exact compatibility with `BinaryResearch.minimal_refinement_powerConcave`
for the smoothing summand `(1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)`, yielding
`PowerConcave (2 * m - 1)` — twice the required curvature strength.

This module provides:
1. Kernel-checked finite certificates for both `PowerConcave (2 * n - 1) (numB n)`
   and full log-concavity of `numB n` for every `6 ≤ n ≤ 99`.
2. Reduction of `BinaryResearch.CorrectedBinaryLogConcavity` to `DoublePowerConcavity`
   and to even parameters.
3. Unconditional double-PC smoothing closure `smoothing_doublePC` for every `m ≥ 8`.
4. Exact integer mixture theorems (`powerConcaveAt_add_of_double_slack`,
   `powerConcaveAt_add_of_concave`, `powerConcave_add_of_double_slack`) and the
   strong-induction assembly theorem reducing full `CorrectedBinaryLogConcavity`
   to geometric-summand PC and the slope-proximity inequality for `m ≥ 50`.
-/

open Polynomial BinaryShape BinaryResearch BinaryCertificate

namespace Swarm.BBFM7DoublePC

set_option maxRecDepth 1000000

/-- Weakened power-concavity invariant with parameter `2 * n - 1`. -/
def DoublePowerConcavity : Prop :=
  ∀ n : ℕ, 6 ≤ n → PowerConcave (2 * (n : ℤ) - 1) (numB n)

lemma intCoeff_eq_zero_of_neg (P : ℤ[X]) {z : ℤ} (hz : z < 0) :
    intCoeff P z = 0 := by
  simp [intCoeff, show ¬ 0 ≤ z by omega]

lemma intCoeff_eq_coeff_of_nonneg (P : ℤ[X]) {z : ℤ} (hz : 0 ≤ z) :
    intCoeff P z = P.coeff z.toNat := by
  simp [intCoeff, hz]

/-- Monotonicity of `PowerConcave` in the parameter for any `HasShape` polynomial
with positive constant term. -/
lemma powerConcave_mono_of_shape (P : ℤ[X]) (d : ℕ) (p q : ℤ)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hsh : HasShape P d) (h0 : 0 < P.coeff 0)
    (hpc : PowerConcave p P) : PowerConcave q P := by
  intro z
  have hz := hpc z
  by_cases hneg : z < 0
  · have hz0 : intCoeff P z = 0 := intCoeff_eq_zero_of_neg P hneg
    have hzm : intCoeff P (z - 1) = 0 := intCoeff_eq_zero_of_neg P (by omega)
    rw [hz0, hzm]
    simp [PowerConcaveAt]
  · by_cases hbig : (d : ℤ) < z
    · have hz0 : intCoeff P z = 0 := by
        rw [intCoeff_eq_coeff_of_nonneg P (by omega), hsh.support z.toNat (by omega)]
      have hzp : intCoeff P (z + 1) = 0 := by
        rw [intCoeff_eq_coeff_of_nonneg P (by omega), hsh.support (z + 1).toNat (by omega)]
      rw [hz0, hzp]
      simp [PowerConcaveAt]
    · have hpos : 0 < intCoeff P z := by
        rw [intCoeff_eq_coeff_of_nonneg P (by omega)]
        exact shape_coeff_pos P d hsh h0 z.toNat (by omega)
      have hlc := powerConcaveAt_logconcave p _ _ _ hp
        (intCoeff_nonneg P hsh.nonneg _) hpos (intCoeff_nonneg P hsh.nonneg _) hz
      exact powerConcaveAt_mono p q _ _ _ hpq hlc hz

/-- Local power-concavity implies log-concavity for positive middle coefficient. -/
theorem doublePC_implies_correctedBinaryLogConcavity (h : DoublePowerConcavity) :
    CorrectedBinaryLogConcavity := by
  intro n hn k hk
  have hsh := numB_shape n (by omega)
  by_cases hsup : 2 * center n < k
  · rw [hsh.support (k + 1) (by omega), mul_zero]
    positivity
  · have hpc := h n hn (k : ℤ)
    have he1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    have he2 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat] at hpc
    exact powerConcaveAt_logconcave (2 * (n : ℤ) - 1) _ _ _ (by omega)
      (hsh.nonneg (k - 1)) (numB_coeff_pos n (by omega) k (by omega))
      (hsh.nonneg (k + 1)) hpc

/-- Even parameters suffice for `DoublePowerConcavity`. -/
theorem evenDoublePC_suffices
    (h : ∀ m : ℕ, 3 ≤ m → PowerConcave (4 * (m : ℤ) - 1) (numB (2 * m))) :
    DoublePowerConcavity := by
  intro n hn
  rw [numB_even_part n]
  exact powerConcave_mono_of_shape (numB (2 * (n / 2))) (2 * center (2 * (n / 2)))
    (4 * ((n / 2 : ℕ) : ℤ) - 1) (2 * (n : ℤ) - 1) (by omega) (by omega)
    (numB_shape (2 * (n / 2)) (by omega)) (numB_coeff_pos (2 * (n / 2)) (by omega) 0 (by omega))
    (h (n / 2) (by omega))

/-- For `m ≥ 8`, the degree `2 * center m` is at least `2 * m - 1`, allowing
`minimal_refinement_powerConcave` to be applied directly at parameter `2 * m - 1`. -/
lemma two_mul_sub_one_le_two_center (m : ℕ) (hm : 8 ≤ m) :
    2 * m - 1 ≤ 2 * center m := by
  have h1 : (∑ j ∈ Finset.range 3, 2 ^ j * (m / 2 ^ (j + 1))) ≤ center m := by
    unfold center
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hsum : (∑ j ∈ Finset.range 3, 2 ^ j * (m / 2 ^ (j + 1))) =
      m / 2 + 2 * (m / 4) + 4 * (m / 8) := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h1
  omega

/-- Double-PC smoothing closure: `PowerConcave (2 * m - 1) (numB m)` transfers
directly to `PowerConcave (2 * m - 1)` on the smoothing summand, giving twice the
curvature strength needed for `PowerConcave (4 * m - 1)`. -/
theorem smoothing_doublePC (m : ℕ) (hm : 8 ≤ m)
    (hpc : PowerConcave (2 * (m : ℤ) - 1) (numB m)) :
    PowerConcave (2 * (m : ℤ) - 1) (((1 + X) ^ (2 * m)) * (numB m).comp (X ^ 2)) := by
  have hpcast : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
  have hmin := minimal_refinement_powerConcave (numB m) (2 * center m) (2 * m - 1)
    (by omega) (two_mul_sub_one_le_two_center m hm) (numB_shape m (by omega))
    (numB_coeff_pos m (by omega) 0 (by omega)) (by rw [hpcast]; exact hpc)
  rw [show (2 * m - 1) + 1 = 2 * m by omega, hpcast] at hmin
  exact hmin

/-- Extract `PowerConcave (2 * m - 1) (numB m)` for any `m ≥ 6` from the even
induction hypothesis at `m / 2`. -/
theorem half_doublePC_of_even (m : ℕ) (hm : 6 ≤ m)
    (heven : PowerConcave (4 * ((m / 2 : ℕ) : ℤ) - 1) (numB (2 * (m / 2)))) :
    PowerConcave (2 * (m : ℤ) - 1) (numB m) := by
  rw [numB_even_part m]
  exact powerConcave_mono_of_shape (numB (2 * (m / 2))) (2 * center (2 * (m / 2)))
    (4 * ((m / 2 : ℕ) : ℤ) - 1) (2 * (m : ℤ) - 1) (by omega) (by omega)
    (numB_shape (2 * (m / 2)) (by omega)) (numB_coeff_pos (2 * (m / 2)) (by omega) 0 (by omega))
    heven

/-- On the increasing half, ordinary concavity of both summands implies
`PowerConcaveAt p` of their sum for every `p ≥ 1`, with no cross-term condition. -/
theorem powerConcaveAt_add_of_concave (p a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) (hp : 1 ≤ p)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hm₁ : a₁ ≤ b₁ ∧ b₁ ≤ c₁) (hm₂ : a₂ ≤ b₂ ∧ b₂ ≤ c₂)
    (hc₁ : a₁ + c₁ ≤ 2 * b₁) (hc₂ : a₂ + c₂ ≤ 2 * b₂) :
    PowerConcaveAt p (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  unfold PowerConcaveAt
  have hid :
      p * ((b₁ + b₂) ^ 2 - (a₁ + a₂) * (c₁ + c₂)) -
        ((b₁ + b₂) - (a₁ + a₂)) * ((c₁ + c₂) - (b₁ + b₂)) =
      p * (b₁ + b₂) * (2 * (b₁ + b₂) - (a₁ + a₂) - (c₁ + c₂)) +
        (p - 1) * ((b₁ + b₂) - (a₁ + a₂)) * ((c₁ + c₂) - (b₁ + b₂)) := by ring
  have h1 : 0 ≤ p * (b₁ + b₂) * (2 * (b₁ + b₂) - (a₁ + a₂) - (c₁ + c₂)) := by
    have ha : 0 ≤ p * (b₁ + b₂) := by nlinarith
    have hb : 0 ≤ 2 * (b₁ + b₂) - (a₁ + a₂) - (c₁ + c₂) := by omega
    exact mul_nonneg ha hb
  have h2 : 0 ≤ (p - 1) * ((b₁ + b₂) - (a₁ + a₂)) * ((c₁ + c₂) - (b₁ + b₂)) := by
    have ha : 0 ≤ (p - 1) * ((b₁ + b₂) - (a₁ + a₂)) := by
      exact mul_nonneg (by omega) (by omega)
    exact mul_nonneg ha (by omega)
  linarith

/-- Boundary `k = 0` (`a₁ = a₂ = 0`) closure for `PowerConcaveAt p`. -/
theorem powerConcaveAt_add_zero (p b₁ c₁ b₂ c₂ : ℤ)
    (h1 : PowerConcaveAt p 0 b₁ c₁) (h2 : PowerConcaveAt p 0 b₂ c₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    PowerConcaveAt p 0 (b₁ + b₂) (c₁ + c₂) := by
  unfold PowerConcaveAt at *
  have hc1 : c₁ ≤ (p + 1) * b₁ := by nlinarith
  have hc2 : c₂ ≤ (p + 1) * b₂ := by nlinarith
  nlinarith

/-- Exact integer mixture theorem exploiting the 2x headroom of `DoublePowerConcavity`:
if the geometric summand is `PowerConcaveAt (4*m - 1)` and the smoothing summand is
`PowerConcaveAt (2*m - 1)`, then the single integer slope-proximity inequality
`2 * (a₁ * b₂ - a₂ * b₁) * (c₂ * b₁ - c₁ * b₂) ≤ b₁ ^ 2 * (b₂ ^ 2 - a₂ * c₂)`
implies `PowerConcaveAt (4*m - 1)` for their sum `a₁ + a₂, b₁ + b₂, c₁ + c₂`. -/
theorem powerConcaveAt_add_of_double_slack (m a₁ b₁ c₁ a₂ b₂ c₂ : ℤ)
    (hm : 1 ≤ m) (hb₁ : 0 < b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 < b₂) (hc₂ : 0 ≤ c₂)
    (h1 : PowerConcaveAt (4 * m - 1) a₁ b₁ c₁)
    (h2 : PowerConcaveAt (2 * m - 1) a₂ b₂ c₂)
    (hslope : 2 * (a₁ * b₂ - a₂ * b₁) * (c₂ * b₁ - c₁ * b₂) ≤
      b₁ ^ 2 * (b₂ ^ 2 - a₂ * c₂)) :
    PowerConcaveAt (4 * m - 1) (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  have hlc₂ : a₂ * c₂ ≤ b₂ ^ 2 :=
    powerConcaveAt_logconcave (2 * m - 1) a₂ b₂ c₂ (by omega) ha₂ hb₂ hc₂ h2
  have hpc₁_def : 0 ≤ (4 * m) * b₁ ^ 2 - b₁ * (a₁ + c₁) - (4 * m - 2) * a₁ * c₁ := by
    unfold PowerConcaveAt at h1; linarith
  have hpc₂_def : 0 ≤ (2 * m) * b₂ ^ 2 - b₂ * (a₂ + c₂) - (2 * m - 2) * a₂ * c₂ := by
    unfold PowerConcaveAt at h2; linarith
  have hcross_id :
      b₁ * b₂ * (2 * (4 * m) * b₁ * b₂ - b₁ * (a₂ + c₂) - b₂ * (a₁ + c₁) -
          (4 * m - 2) * (a₁ * c₂ + a₂ * c₁)) =
      b₂ ^ 2 * ((4 * m) * b₁ ^ 2 - b₁ * (a₁ + c₁) - (4 * m - 2) * a₁ * c₁) +
      b₁ ^ 2 * ((2 * m) * b₂ ^ 2 - b₂ * (a₂ + c₂) - (2 * m - 2) * a₂ * c₂) +
      (2 * m - 1) * (b₁ ^ 2 * (b₂ ^ 2 - a₂ * c₂) -
          2 * (a₁ * b₂ - a₂ * b₁) * (c₂ * b₁ - c₁ * b₂)) +
      b₁ ^ 2 * (b₂ ^ 2 - a₂ * c₂) := by ring
  have ht1 : 0 ≤ b₂ ^ 2 * ((4 * m) * b₁ ^ 2 - b₁ * (a₁ + c₁) - (4 * m - 2) * a₁ * c₁) :=
    mul_nonneg (sq_nonneg b₂) hpc₁_def
  have ht2 : 0 ≤ b₁ ^ 2 * ((2 * m) * b₂ ^ 2 - b₂ * (a₂ + c₂) - (2 * m - 2) * a₂ * c₂) :=
    mul_nonneg (sq_nonneg b₁) hpc₂_def
  have ht3 : 0 ≤ (2 * m - 1) * (b₁ ^ 2 * (b₂ ^ 2 - a₂ * c₂) -
      2 * (a₁ * b₂ - a₂ * b₁) * (c₂ * b₁ - c₁ * b₂)) :=
    mul_nonneg (by omega) (by linarith)
  have ht4 : 0 ≤ b₁ ^ 2 * (b₂ ^ 2 - a₂ * c₂) :=
    mul_nonneg (sq_nonneg b₁) (by linarith)
  have hcross_nonneg :
      0 ≤ 2 * (4 * m) * b₁ * b₂ - b₁ * (a₂ + c₂) - b₂ * (a₁ + c₁) -
        (4 * m - 2) * (a₁ * c₂ + a₂ * c₁) := by
    have hmul : 0 ≤ b₁ * b₂ * (2 * (4 * m) * b₁ * b₂ - b₁ * (a₂ + c₂) - b₂ * (a₁ + c₁) -
        (4 * m - 2) * (a₁ * c₂ + a₂ * c₁)) := by linarith [hcross_id]
    exact nonneg_of_mul_nonneg_right hmul (mul_pos hb₁ hb₂)
  have hpc₂_upgrade : 0 ≤ (4 * m) * b₂ ^ 2 - b₂ * (a₂ + c₂) - (4 * m - 2) * a₂ * c₂ := by
    nlinarith [hpc₂_def, hlc₂]
  have hsum_id :
      (4 * m) * (b₁ + b₂) ^ 2 - (b₁ + b₂) * ((a₁ + a₂) + (c₁ + c₂)) -
        (4 * m - 2) * (a₁ + a₂) * (c₁ + c₂) =
      ((4 * m) * b₁ ^ 2 - b₁ * (a₁ + c₁) - (4 * m - 2) * a₁ * c₁) +
      ((4 * m) * b₂ ^ 2 - b₂ * (a₂ + c₂) - (4 * m - 2) * a₂ * c₂) +
      (2 * (4 * m) * b₁ * b₂ - b₁ * (a₂ + c₂) - b₂ * (a₁ + c₁) -
        (4 * m - 2) * (a₁ * c₂ + a₂ * c₁)) := by ring
  unfold PowerConcaveAt
  linarith [hsum_id]

/-- Polynomial-level mixture theorem for any two same-degree `HasShape` polynomials
`A` and `B` with `PowerConcave (4 * m - 1) A` and `PowerConcave (2 * m - 1) B`. -/
theorem powerConcave_add_of_double_slack (m c : ℕ) (hm : 1 ≤ m) (A B : ℤ[X])
    (hAsh : HasShape A (2 * c)) (hBsh : HasShape B (2 * c))
    (hA0 : 0 < A.coeff 0) (hB0 : 0 < B.coeff 0)
    (hApc : PowerConcave (4 * (m : ℤ) - 1) A)
    (hBpc : PowerConcave (2 * (m : ℤ) - 1) B)
    (hslope : ∀ k : ℕ, 1 ≤ k → k ≤ c →
      2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
          (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
        (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1))) :
    PowerConcave (4 * (m : ℤ) - 1) (A + B) := by
  have hABsh : HasShape (A + B) (2 * c) :=
    ⟨fun k hk => by rw [coeff_add, hAsh.support k hk, hBsh.support k hk, add_zero],
     fun k hk => by rw [coeff_add, coeff_add, hAsh.symm k hk, hBsh.symm k hk],
     fun k => by rw [coeff_add]; exact add_nonneg (hAsh.nonneg k) (hBsh.nonneg k),
     fun k hk => by rw [coeff_add, coeff_add]; exact add_le_add (hAsh.mono k hk) (hBsh.mono k hk)⟩
  apply powerConcave_of_lower_half (4 * (m : ℤ) - 1) (A + B) (2 * c) hABsh
  intro k hk
  rw [intCoeff_add, intCoeff_add, intCoeff_add]
  by_cases hk0 : k = 0
  · subst hk0
    have hlA : intCoeff A ((0 : ℕ) - 1 : ℤ) = 0 := intCoeff_eq_zero_of_neg A (by omega)
    have hlB : intCoeff B ((0 : ℕ) - 1 : ℤ) = 0 := intCoeff_eq_zero_of_neg B (by omega)
    have hmA : intCoeff A ((0 : ℕ) : ℤ) = A.coeff 0 := intCoeff_nat A 0
    have hmB : intCoeff B ((0 : ℕ) : ℤ) = B.coeff 0 := intCoeff_nat B 0
    have hrA : intCoeff A (((0 : ℕ) : ℤ) + 1) = A.coeff 1 := by
      rw [show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num, intCoeff_nat]
    have hrB : intCoeff B (((0 : ℕ) : ℤ) + 1) = B.coeff 1 := by
      rw [show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num, intCoeff_nat]
    have h1 : PowerConcaveAt (4 * (m : ℤ) - 1) 0 (A.coeff 0) (A.coeff 1) := by
      have hz := hApc 0
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hlA, hmA, hrA] at hz
      exact hz
    have h2 : PowerConcaveAt (4 * (m : ℤ) - 1) 0 (B.coeff 0) (B.coeff 1) := by
      have hz := hBpc 0
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hlB, hmB, hrB] at hz
      exact powerConcaveAt_mono _ _ _ _ _ (by omega) (by rw [zero_mul]; positivity) hz
    rw [hlA, hlB, add_zero, hmA, hmB, hrA, hrB]
    exact powerConcaveAt_add_zero (4 * (m : ℤ) - 1) _ _ _ _ h1 h2 hA0 hB0
  · have he1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    have he2 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat,
      intCoeff_nat, intCoeff_nat, intCoeff_nat]
    have h1 : PowerConcaveAt (4 * (m : ℤ) - 1) (A.coeff (k - 1)) (A.coeff k) (A.coeff (k + 1)) := by
      have hz := hApc (k : ℤ)
      rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat] at hz
      exact hz
    have h2 : PowerConcaveAt (2 * (m : ℤ) - 1) (B.coeff (k - 1)) (B.coeff k) (B.coeff (k + 1)) := by
      have hz := hBpc (k : ℤ)
      rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat] at hz
      exact hz
    have hAk : 0 < A.coeff k := shape_coeff_pos A (2 * c) hAsh hA0 k (by omega)
    have hBk : 0 < B.coeff k := shape_coeff_pos B (2 * c) hBsh hB0 k (by omega)
    exact powerConcaveAt_add_of_double_slack (m : ℤ) _ _ _ _ _ _ (by omega)
      hAk (hBsh.nonneg _) hBk (hBsh.nonneg _) h1 h2 (hslope k (by omega) (by omega))

/-! ### Finite Kernel Certificates for `6 ≤ n ≤ 99` -/

/-- Decidable lower-half power-concavity check on a coefficient list `L : List ℕ`.
Checks `k = 0` (`c₁ ≤ (p + 1) * c₀`) and every `1 ≤ k ≤ c` via the equivalent
non-negative integer inequality `(p - 1) * a * c + b * (a + c) ≤ (p + 1) * b ^ 2`. -/
def listPowerConcaveLowerCheck (p c : ℕ) (L : List ℕ) : Bool :=
  let rec go (k : ℕ) : Bool :=
    match k with
    | 0 =>
      let b := L[0]?.getD 0
      let r := L[1]?.getD 0
      decide (r ≤ (p + 1) * b)
    | k' + 1 =>
      let a := L[k']?.getD 0
      let b := L[k' + 1]?.getD 0
      let r := L[k' + 2]?.getD 0
      decide ((p - 1) * a * r + b * (a + r) ≤ (p + 1) * b * b) && go k'
  go c

lemma listPowerConcaveLowerCheck_sound (p c : ℕ) (hp : 1 ≤ p) (L : List ℕ)
    (h : listPowerConcaveLowerCheck p c L = true) :
    ∀ k : ℕ, k ≤ c →
      PowerConcaveAt (p : ℤ)
        (intCoeff (listPoly L) ((k : ℤ) - 1))
        (intCoeff (listPoly L) (k : ℤ))
        (intCoeff (listPoly L) ((k : ℤ) + 1)) := by
  unfold listPowerConcaveLowerCheck at h
  suffices ∀ n : ℕ, listPowerConcaveLowerCheck.go p L n = true →
      ∀ k : ℕ, k ≤ n →
        PowerConcaveAt (p : ℤ)
          (intCoeff (listPoly L) ((k : ℤ) - 1))
          (intCoeff (listPoly L) (k : ℤ))
          (intCoeff (listPoly L) ((k : ℤ) + 1)) from this c h
  intro n
  induction n with
  | zero =>
    intro h0 k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [listPowerConcaveLowerCheck.go, decide_eq_true_eq] at h0
    have hl : intCoeff (listPoly L) (((0 : ℕ) : ℤ) - 1) = 0 :=
      intCoeff_eq_zero_of_neg (listPoly L) (by omega)
    have hm : intCoeff (listPoly L) ((0 : ℕ) : ℤ) = ((L[0]?.getD 0 : ℕ) : ℤ) := by
      rw [intCoeff_nat, listPoly_coeff]
    have hr : intCoeff (listPoly L) (((0 : ℕ) : ℤ) + 1) = ((L[1]?.getD 0 : ℕ) : ℤ) := by
      rw [show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num, intCoeff_nat, listPoly_coeff]
    rw [hl, hm, hr]
    unfold PowerConcaveAt
    have h0z : ((L[1]?.getD 0 : ℕ) : ℤ) ≤ ((p : ℤ) + 1) * ((L[0]?.getD 0 : ℕ) : ℤ) := by
      exact_mod_cast h0
    nlinarith [Int.natCast_nonneg (L[0]?.getD 0)]
  | succ n ih =>
    intro hs k hk
    simp only [listPowerConcaveLowerCheck.go, Bool.and_eq_true, decide_eq_true_eq] at hs
    by_cases hkn : k ≤ n
    · exact ih hs.2 k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      have hl : intCoeff (listPoly L) (((n + 1 : ℕ) : ℤ) - 1) = ((L[n]?.getD 0 : ℕ) : ℤ) := by
        rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, intCoeff_nat, listPoly_coeff]
      have hm : intCoeff (listPoly L) ((n + 1 : ℕ) : ℤ) = ((L[n + 1]?.getD 0 : ℕ) : ℤ) := by
        rw [intCoeff_nat, listPoly_coeff]
      have hr : intCoeff (listPoly L) (((n + 1 : ℕ) : ℤ) + 1) = ((L[n + 2]?.getD 0 : ℕ) : ℤ) := by
        rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega, intCoeff_nat, listPoly_coeff]
      rw [hl, hm, hr]
      unfold PowerConcaveAt
      have hsz : ((p : ℤ) - 1) * ((L[n]?.getD 0 : ℕ) : ℤ) * ((L[n + 2]?.getD 0 : ℕ) : ℤ) +
          ((L[n + 1]?.getD 0 : ℕ) : ℤ) * (((L[n]?.getD 0 : ℕ) : ℤ) + ((L[n + 2]?.getD 0 : ℕ) : ℤ)) ≤
          ((p : ℤ) + 1) * ((L[n + 1]?.getD 0 : ℕ) : ℤ) * ((L[n + 1]?.getD 0 : ℕ) : ℤ) := by
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        have := hs.1
        have hcast : (((p - 1) * L[n]?.getD 0 * L[n + 2]?.getD 0 +
            L[n + 1]?.getD 0 * (L[n]?.getD 0 + L[n + 2]?.getD 0) : ℕ) : ℤ) ≤
            (((p + 1) * L[n + 1]?.getD 0 * L[n + 1]?.getD 0 : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at hcast
        rw [hp1] at hcast
        exact hcast
      nlinarith

lemma doublePC_even_of_list (m : ℕ) (hm : 3 ≤ m) (L : List ℕ)
    (he : listPoly L = numB (2 * m))
    (hcheck : listPowerConcaveLowerCheck (4 * m - 1) (center (2 * m)) L = true) :
    PowerConcave (4 * (m : ℤ) - 1) (numB (2 * m)) := by
  have hpcast : ((4 * m - 1 : ℕ) : ℤ) = 4 * (m : ℤ) - 1 := by omega
  rw [← hpcast]
  apply powerConcave_of_lower_half _ _ (2 * center (2 * m)) (numB_shape (2 * m) (by omega))
  intro k hk
  rw [← he]
  exact listPowerConcaveLowerCheck_sound (4 * m - 1) (center (2 * m)) (by omega) L hcheck k (by omega)

set_option maxHeartbeats 0 in
/-- Kernel-verified `PowerConcave (4 * m - 1) (numB (2 * m))` for all `3 ≤ m ≤ 49`. -/
theorem numB_doublePC_even_le98 (m : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 49) :
    PowerConcave (4 * (m : ℤ) - 1) (numB (2 * m)) := by
  interval_cases m
  · exact doublePC_even_of_list 3 (by omega) Bases.p006 Bases.numerator006 (by decide +kernel)
  · exact doublePC_even_of_list 4 (by omega) Bases.p008 Bases.numerator008 (by decide +kernel)
  · exact doublePC_even_of_list 5 (by omega) Bases.p010 Bases.numerator010 (by decide +kernel)
  · exact doublePC_even_of_list 6 (by omega) Bases.p012 Bases.numerator012 (by decide +kernel)
  · exact doublePC_even_of_list 7 (by omega) Bases.p014 Bases.numerator014 (by decide +kernel)
  · exact doublePC_even_of_list 8 (by omega) Bases.p016 Bases.numerator016 (by decide +kernel)
  · exact doublePC_even_of_list 9 (by omega) Bases.p018 Bases.numerator018 (by decide +kernel)
  · exact doublePC_even_of_list 10 (by omega) Bases.p020 Bases.numerator020 (by decide +kernel)
  · exact doublePC_even_of_list 11 (by omega) Bases.p022 Bases.numerator022 (by decide +kernel)
  · exact doublePC_even_of_list 12 (by omega) Bases.p024 Bases.numerator024 (by decide +kernel)
  · exact doublePC_even_of_list 13 (by omega) Bases.p026 Bases.numerator026 (by decide +kernel)
  · exact doublePC_even_of_list 14 (by omega) Bases.p028 Bases.numerator028 (by decide +kernel)
  · exact doublePC_even_of_list 15 (by omega) Bases.p030 Bases.numerator030 (by decide +kernel)
  · exact doublePC_even_of_list 16 (by omega) Bases.p032 Bases.numerator032 (by decide +kernel)
  · exact doublePC_even_of_list 17 (by omega) Bases.p034 Bases.numerator034 (by decide +kernel)
  · exact doublePC_even_of_list 18 (by omega) Bases.p036 Bases.numerator036 (by decide +kernel)
  · exact doublePC_even_of_list 19 (by omega) Bases.p038 Bases.numerator038 (by decide +kernel)
  · exact doublePC_even_of_list 20 (by omega) Bases.p040 Bases.numerator040 (by decide +kernel)
  · exact doublePC_even_of_list 21 (by omega) Bases.p042 Bases.numerator042 (by decide +kernel)
  · exact doublePC_even_of_list 22 (by omega) Bases.p044 Bases.numerator044 (by decide +kernel)
  · exact doublePC_even_of_list 23 (by omega) Bases.p046 Bases.numerator046 (by decide +kernel)
  · exact doublePC_even_of_list 24 (by omega) Bases.p048 Bases.numerator048 (by decide +kernel)
  · exact doublePC_even_of_list 25 (by omega) Bases.p050 Bases.numerator050 (by decide +kernel)
  · exact doublePC_even_of_list 26 (by omega) Bases.p052 Bases.numerator052 (by decide +kernel)
  · exact doublePC_even_of_list 27 (by omega) Bases.p054 Bases.numerator054 (by decide +kernel)
  · exact doublePC_even_of_list 28 (by omega) Bases.p056 Bases.numerator056 (by decide +kernel)
  · exact doublePC_even_of_list 29 (by omega) Bases.p058 Bases.numerator058 (by decide +kernel)
  · exact doublePC_even_of_list 30 (by omega) Bases.p060 Bases.numerator060 (by decide +kernel)
  · exact doublePC_even_of_list 31 (by omega) Bases.p062 Bases.numerator062 (by decide +kernel)
  · exact doublePC_even_of_list 32 (by omega) Bases.p064 Bases.numerator064 (by decide +kernel)
  · exact doublePC_even_of_list 33 (by omega) Bases.p066 Bases.numerator066 (by decide +kernel)
  · exact doublePC_even_of_list 34 (by omega) Bases.p068 Bases.numerator068 (by decide +kernel)
  · exact doublePC_even_of_list 35 (by omega) Bases.p070 Bases.numerator070 (by decide +kernel)
  · exact doublePC_even_of_list 36 (by omega) Bases.p072 Bases.numerator072 (by decide +kernel)
  · exact doublePC_even_of_list 37 (by omega) Bases.p074 Bases.numerator074 (by decide +kernel)
  · exact doublePC_even_of_list 38 (by omega) Bases.p076 Bases.numerator076 (by decide +kernel)
  · exact doublePC_even_of_list 39 (by omega) Bases.p078 Bases.numerator078 (by decide +kernel)
  · exact doublePC_even_of_list 40 (by omega) Bases.p080 Bases.numerator080 (by decide +kernel)
  · exact doublePC_even_of_list 41 (by omega) Bases.p082 Bases.numerator082 (by decide +kernel)
  · exact doublePC_even_of_list 42 (by omega) Bases.p084 Bases.numerator084 (by decide +kernel)
  · exact doublePC_even_of_list 43 (by omega) Bases.p086 Bases.numerator086 (by decide +kernel)
  · exact doublePC_even_of_list 44 (by omega) Bases.p088 Bases.numerator088 (by decide +kernel)
  · exact doublePC_even_of_list 45 (by omega) Bases.p090 Bases.numerator090 (by decide +kernel)
  · exact doublePC_even_of_list 46 (by omega) Bases.p092 Bases.numerator092 (by decide +kernel)
  · exact doublePC_even_of_list 47 (by omega) Bases.p094 Bases.numerator094 (by decide +kernel)
  · exact doublePC_even_of_list 48 (by omega) Bases.p096 Bases.numerator096 (by decide +kernel)
  · exact doublePC_even_of_list 49 (by omega) centralBase098 centralBase098_source (by decide +kernel)

/-- Kernel-verified full `DoublePowerConcavity` for every `6 ≤ n ≤ 99`. -/
theorem numB_doublePC_le99 (n : ℕ) (hn : 6 ≤ n) (hhi : n ≤ 99) :
    PowerConcave (2 * (n : ℤ) - 1) (numB n) := by
  rw [numB_even_part n]
  exact powerConcave_mono_of_shape (numB (2 * (n / 2))) (2 * center (2 * (n / 2)))
    (4 * ((n / 2 : ℕ) : ℤ) - 1) (2 * (n : ℤ) - 1) (by omega) (by omega)
    (numB_shape (2 * (n / 2)) (by omega)) (numB_coeff_pos (2 * (n / 2)) (by omega) 0 (by omega))
    (numB_doublePC_even_le98 (n / 2) (by omega) (by omega))

/-- Kernel-verified full log-concavity of `numB n` for every `6 ≤ n ≤ 99`
and every coefficient index `k ≥ 1`. -/
theorem numB_logConcave_le99 (n : ℕ) (hn : 6 ≤ n) (hhi : n ≤ 99) (k : ℕ) (hk : 1 ≤ k) :
    (numB n).coeff (k - 1) * (numB n).coeff (k + 1) ≤ ((numB n).coeff k) ^ 2 := by
  have hsh := numB_shape n (by omega)
  by_cases hsup : 2 * center n < k
  · rw [hsh.support (k + 1) (by omega), mul_zero]
    positivity
  · have hpc := numB_doublePC_le99 n hn hhi (k : ℤ)
    have he1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    have he2 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat] at hpc
    exact powerConcaveAt_logconcave (2 * (n : ℤ) - 1) _ _ _ (by omega)
      (hsh.nonneg (k - 1)) (numB_coeff_pos n (by omega) k (by omega))
      (hsh.nonneg (k + 1)) hpc

/-! ### Strong-Induction Assembly for `BBFM.RevisedConjecture7` -/

/-- Master reduction of `CorrectedBinaryLogConcavity` (`BBFM.RevisedConjecture7`)
to `m ≥ 50` geometric-summand `PowerConcave (4 * m - 1)` and the integer
slope-proximity inequality between the geometric and smoothing summands. -/
theorem correctedBinaryLogConcavity_of_geometric_and_slope
    (hgeom : ∀ m : ℕ, 50 ≤ m →
      PowerConcave (4 * (m : ℤ) - 1) (jump (m - 1) * numB (2 * (m - 1))))
    (hslope : ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ center (2 * m) →
      let A := jump (m - 1) * numB (2 * (m - 1))
      let B := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
      2 * (A.coeff (k - 1) * B.coeff k - B.coeff (k - 1) * A.coeff k) *
          (B.coeff (k + 1) * A.coeff k - A.coeff (k + 1) * B.coeff k) ≤
        (A.coeff k) ^ 2 * ((B.coeff k) ^ 2 - B.coeff (k - 1) * B.coeff (k + 1))) :
    CorrectedBinaryLogConcavity := by
  apply doublePC_implies_correctedBinaryLogConcavity
  apply evenDoublePC_suffices
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hsmall : m ≤ 49
    · exact numB_doublePC_even_le98 m hm hsmall
    · have hm50 : 50 ≤ m := by omega
      have hrec : numB (2 * m) =
          jump (m - 1) * numB (2 * (m - 1)) +
          (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2) := by
        have hr := numB_even_recurrence (m - 1)
        simpa only [show 2 * (m - 1) + 2 = 2 * m by omega,
          show m - 1 + 1 = m by omega] using hr
      rw [hrec]
      have hshape_summands := source_recurrence_summands_shape (m - 1) (by omega)
      have hAsh : HasShape (jump (m - 1) * numB (2 * (m - 1))) (2 * center (2 * m)) := by
        simpa only [show 2 * (m - 1) + 2 = 2 * m by omega] using hshape_summands.1
      have hBsh : HasShape ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) (2 * center (2 * m)) := by
        simpa only [show 2 * (m - 1) + 2 = 2 * m by omega,
          show m - 1 + 1 = m by omega] using hshape_summands.2
      have hA0 : 0 < (jump (m - 1) * numB (2 * (m - 1))).coeff 0 := by
        rw [Polynomial.mul_coeff_zero, jump_coeff_zero, one_mul]
        exact numB_coeff_pos (2 * (m - 1)) (by omega) 0 (by omega)
      have hB0 : 0 < ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff 0 := by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_X, add_zero, one_pow, one_mul,
          Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
          Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega),
          ← Polynomial.coeff_zero_eq_eval_zero]
        exact numB_coeff_pos m (by omega) 0 (by omega)
      have hhalf : PowerConcave (2 * (m : ℤ) - 1) (numB m) :=
        half_doublePC_of_even m (by omega) (ih (m / 2) (by omega) (by omega))
      exact powerConcave_add_of_double_slack m (center (2 * m)) (by omega) _ _
        hAsh hBsh hA0 hB0 (hgeom m hm50) (smoothing_doublePC m (by omega) hhalf)
        (hslope m hm50)

end Swarm.BBFM7DoublePC
