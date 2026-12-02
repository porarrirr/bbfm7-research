import Swarm.Contributions.BBFM7PositiveCoreSymmetry
import BBFM.Binary.UnimodalStep
import BBFM.Binary.LowCoefficients

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore Swarm.BBFM7.PositiveCoreUniform Swarm.BBFM7.PositiveCoreSymmetry

namespace Swarm.BBFM7.PositiveCoreShape

noncomputable section

/-- The singly smoothed positive core satisfies exactly the unsigned part of
the residual recurrence.  Unlike the signed residual, both summands are
nonnegative, so its shape follows by a direct induction. -/
theorem halfCore_recurrence (m : ℕ) :
    halfCore (m + 1) =
      jump m * halfCore m + smoothing (m + 1) := by
  dsimp only [halfCore, smoothing]
  rw [core]
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  rw [show (1 + X : ℤ[X]) ^ (2 * m + 1) =
      (1 + X) ^ (2 * m) * (1 + X) by rw [pow_add, pow_one]]
  ring

theorem numB_one : numB 1 = 1 := by
  calc
    numB 1 = numB (2 * 0 + 1) := by norm_num
    _ = numB (2 * 0) := numB_odd 0
    _ = 1 := numB_zero

theorem core_zero : core 0 = 0 := rfl

theorem core_one : core 1 = 1 := by
  rw [core, core_zero, numB_one, one_comp]
  ring

theorem halfCore_one : halfCore 1 = 1 + X := by
  dsimp [halfCore]
  rw [core_one]
  ring

theorem halfCore_one_shape : HasShape (halfCore 1) 1 := by
  rw [halfCore_one]
  constructor
  · intro k hk
    rw [coeff_add, coeff_one, coeff_X]
    split_ifs with h0 h1 <;> omega
  · intro k hk
    interval_cases k <;> norm_num [coeff_add, coeff_one, coeff_X]
  · intro k
    rw [coeff_add, coeff_one, coeff_X]
    by_cases h0 : k = 0 <;> by_cases h1 : 1 = k <;> simp [h0, h1]
  · intro k hk
    have hk0 : k = 0 := by omega
    rw [hk0]
    norm_num [coeff_add, coeff_one, coeff_X]


theorem halfCore_nn (m k : ℕ) : 0 ≤ (halfCore m).coeff k := by
  have hcoeff : ((1 + X) * core m).coeff k =
      intCoeff (core m) (k : ℤ) + intCoeff (core m) ((k : ℤ) - 1) := by
    rw [← intCoeff_nat, intCoeff_one_add_X_mul]
  dsimp [halfCore]
  rw [hcoeff]
  exact add_nonneg
    (intCoeff_nonneg (core m) (core_nn m) _)
    (intCoeff_nonneg (core m) (core_nn m) _)

/-- Sparse geometric transport of lower-half monotonicity for the odd-degree
singled-smoothed positive core.  This is the positive analogue of the residual
geometric step, with no signed correction term. -/
lemma geometric_halfCore_mono (t : ℕ) (ht : 2 ≤ t)
    (hr : HasShape (halfCore (t - 1)) (2 * center (2 * (t - 1)) - 1))
    (k : ℕ) (hk : k < center (2 * t)) :
    (jump (t - 1) * halfCore (t - 1)).coeff k ≤
      (jump (t - 1) * halfCore (t - 1)).coeff (k + 1) := by
  have hc := center_step (t - 1)
  rw [show 2 * (t - 1) + 2 = 2 * t by omega] at hc
  have hcp : 0 < center (2 * (t - 1)) := by
    rw [center_double]
    omega
  have hd : 2 * (center (2 * (t - 1)) - 1) + 1 =
      2 * center (2 * (t - 1)) - 1 := by omega
  have hh := polynomial_odd_geometric_lower_mono (halfCore (t - 1))
    (center (2 * (t - 1)) - 1) (jumpLength (t - 1))
    (by simpa only [hd] using hr.support)
    (by simpa only [hd] using hr.symm)
    hr.nonneg
    (by simpa only [hd] using hr.mono)
    k (by omega)
  simpa only [jump_geometric, evenGeometric, mul_comm] using hh

/-- The singly smoothed positive core is symmetric nonnegative unimodal at
every positive index.  No log-concavity input is used: both recurrence
summands are coefficientwise increasing through the common center. -/
theorem halfCore_shape (m : ℕ) (hm : 1 ≤ m) :
    HasShape (halfCore m) (2 * center (2 * m) - 1) := by
  have key : ∀ r : ℕ,
      HasShape (halfCore (r + 1)) (2 * center (2 * (r + 1)) - 1) := by
    intro r
    induction r with
    | zero =>
        have hcenter1 : center 1 = 0 := by
          rw [show (1 : ℕ) = 2 * 0 + 1 by omega, center_odd]
          rfl
        have hcenter2 : center 2 = 1 := by
          rw [show (2 : ℕ) = 2 * 1 by omega, center_double, hcenter1]
        have hdeg : 2 * center (2 * (0 + 1)) - 1 = 1 := by
          norm_num [hcenter2]
        rw [hdeg]
        exact halfCore_one_shape
    | succ r ih =>
        let t := r + 2
        have ht : t = r + 2 := rfl
        have htarget : HasShape (halfCore (t - 1)) (2 * center (2 * (t - 1)) - 1) := by
          dsimp [t]
          exact ih
        have hdiv : 0 < t / 2 := Nat.div_pos (by omega) (by decide)
        have hhalfshape : HasShape (numB (2 * (t / 2)))
            (2 * center (2 * (t / 2))) :=
          numB_shape (2 * (t / 2)) (by omega)
        have hsmshape := smoothing_shape t (by omega) hhalfshape
        change HasShape (halfCore t) (2 * center (2 * t) - 1)
        constructor
        · intro k hk
          exact halfCore_support t k (by omega) hk
        · intro k hk
          exact halfCore_symmetry t k (by omega) hk
        · intro k
          exact halfCore_nn t k
        · intro k hk
          have hkc : k < center (2 * t) := by omega
          have hg := geometric_halfCore_mono t (by omega) htarget k hkc
          have hs := hsmshape.mono k hk
          have hrec := halfCore_recurrence (t - 1)
          rw [show t - 1 + 1 = t by omega] at hrec
          rw [hrec, coeff_add, coeff_add]
          exact add_le_add hg hs
  cases m with
  | zero => omega
  | succ r => exact key r


/-- Multiplying the odd-degree singly smoothed core by the final Bernoulli
factor immediately gives the full raw positive core shape. -/
theorem rawCore_shape (m : ℕ) (hm : 1 ≤ m) :
    HasShape (rawCore m) (2 * center (2 * m)) := by
  have hcpos : 0 < center (2 * m) := by
    rw [center_double]
    omega
  have hh := one_add_X_mul_shape (halfCore m) (2 * center (2 * m) - 1)
    (halfCore_shape m hm)
  have hd : 2 * center (2 * m) - 1 + 1 = 2 * center (2 * m) := by omega
  rw [hd, halfCore_mul] at hh
  exact hh

#print axioms rawCore_shape

#print axioms halfCore_shape

#print axioms halfCore_recurrence
#print axioms halfCore_one_shape

end
end Swarm.BBFM7.PositiveCoreShape
