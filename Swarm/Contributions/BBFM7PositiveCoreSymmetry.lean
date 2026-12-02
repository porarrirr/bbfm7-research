import Swarm.Contributions.BBFM7PositiveCoreUniform

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore Swarm.BBFM7.PositiveCoreUniform

namespace Swarm.BBFM7.PositiveCoreSymmetry

noncomputable section

theorem rawCore_eq_sub (m : ℕ) :
    rawCore m = numB (2 * m) - zeroBlock (2 * m) := by
  dsimp [rawCore]
  rw [core_identity m]
  ring

theorem zeroBlock_support (n k : ℕ) (hk : 2 * center n < k) :
    (zeroBlock n).coeff k = 0 := by
  rw [zeroBlock_allOnes]
  exact coeff_eq_zero_of_natDegree_lt (by rw [hBPartition_natDegree n (allOnes n)]; exact hk)

theorem zeroBlock_symmetry (n k : ℕ) (hk : k ≤ 2 * center n) :
    (zeroBlock n).coeff k = (zeroBlock n).coeff (2 * center n - k) := by
  rw [zeroBlock_allOnes]
  have h := congrArg (fun P : ℤ[X] => P.coeff k)
    (hBPartition_reverse n (allOnes n).val)
  rw [coeff_reverse, hBPartition_natDegree n (allOnes n), revAt_le hk] at h
  exact h.symm

theorem rawCore_support (m k : ℕ) (hk : 2 * center (2 * m) < k) :
    (rawCore m).coeff k = 0 := by
  rw [rawCore_eq_sub, coeff_sub, numB_support _ _ hk, zeroBlock_support _ _ hk, sub_zero]

theorem rawCore_symmetry (m k : ℕ) (hk : k ≤ 2 * center (2 * m)) :
    (rawCore m).coeff k = (rawCore m).coeff (2 * center (2 * m) - k) := by
  rw [rawCore_eq_sub, coeff_sub, coeff_sub, numB_symmetry _ _ hk,
    zeroBlock_symmetry _ _ hk]

theorem reflect_of_symmetric (P : ℤ[X]) (D : ℕ)
    (hsupport : ∀ k, D < k → P.coeff k = 0)
    (hsym : ∀ k, k ≤ D → P.coeff k = P.coeff (D - k)) :
    P.reflect D = P := by
  ext k
  rw [coeff_reflect]
  by_cases hk : k ≤ D
  · rw [revAt_le hk]
    exact (hsym k hk).symm
  · rw [revAt_eq_self_of_lt (by omega), hsupport k (by omega : D < k)]

theorem rawCore_reflect (m : ℕ) :
    (rawCore m).reflect (2 * center (2 * m)) = rawCore m :=
  reflect_of_symmetric _ _ (rawCore_support m) (rawCore_symmetry m)

theorem halfCore_mul (m : ℕ) :
    (1 + X) * halfCore m = rawCore m := by
  dsimp [halfCore, rawCore]
  ring

theorem halfCore_support (m k : ℕ) (hm : 2 ≤ m)
    (hk : 2 * center (2 * m) - 1 < k) :
    (halfCore m).coeff k = 0 := by
  have hcoeff : ((1 + X) * core m).coeff k =
      intCoeff (core m) (k : ℤ) + intCoeff (core m) ((k : ℤ) - 1) := by
    rw [← intCoeff_nat, intCoeff_one_add_X_mul]
  dsimp [halfCore]
  rw [hcoeff]
  have hc := core_interval m hm
  have hz (z : ℤ) (hzhi : 2 * (center (2 * m) : ℤ) - 2 < z) :
      intCoeff (core m) z = 0 := by
    by_cases hz0 : 0 ≤ z
    · have hnn := hc.2.1 z
      by_contra hne
      have hp : 0 < intCoeff (core m) z := lt_of_le_of_ne hnn (Ne.symm hne)
      have hr := (hc.2.2 z).mp hp
      omega
    · simp [intCoeff, hz0]
  rw [hz (k : ℤ) (by omega), hz ((k : ℤ) - 1) (by omega), add_zero]

theorem halfCore_natDegree_le (m : ℕ) (hm : 2 ≤ m) :
    (halfCore m).natDegree ≤ 2 * center (2 * m) - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => halfCore_support m k hm hk)

theorem halfCore_reflect (m : ℕ) (hm : 2 ≤ m) :
    (halfCore m).reflect (2 * center (2 * m) - 1) = halfCore m := by
  let D := 2 * center (2 * m)
  have hcpos : 0 < center (2 * m) := by rw [center_double]; omega
  have hD : 1 + (D - 1) = D := by dsimp [D]; omega
  have hd1 : (1 + (X : ℤ[X])).natDegree ≤ 1 := by
    rw [add_comm, ← C_1, natDegree_X_add_C]
  have hmdeg : (halfCore m).natDegree ≤ D - 1 := halfCore_natDegree_le m hm
  have hr := reflect_mul (1 + (X : ℤ[X])) (halfCore m) hd1 hmdeg
  rw [hD] at hr
  have hf : (1 + (X : ℤ[X])).reflect 1 = 1 + X := by
    rw [reflect_add, reflect_one, reflect_one_X]
    simp [add_comm]
  rw [hf] at hr
  apply mul_left_cancel₀ one_add_X_ne_zero
  calc
    (1 + X) * (halfCore m).reflect (D - 1) =
        ((1 + X) * halfCore m).reflect D := hr.symm
    _ = (rawCore m).reflect D := by rw [halfCore_mul]
    _ = rawCore m := rawCore_reflect m
    _ = (1 + X) * halfCore m := (halfCore_mul m).symm

theorem halfCore_symmetry (m k : ℕ) (hm : 2 ≤ m)
    (hk : k ≤ 2 * center (2 * m) - 1) :
    (halfCore m).coeff k =
      (halfCore m).coeff (2 * center (2 * m) - 1 - k) := by
  have h := congrArg (fun P : ℤ[X] => P.coeff k) (halfCore_reflect m hm)
  rw [coeff_reflect, revAt_le hk] at h
  exact h.symm

#print axioms halfCore_symmetry
#print axioms rawCore_symmetry

end
end Swarm.BBFM7.PositiveCoreSymmetry
