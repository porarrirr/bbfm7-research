import Swarm.Contributions.BBFM7ComplementRows

open Polynomial Finset BinaryResearch BinaryShape

namespace Swarm.BBFM7ComplementRows

def Fits (n : ℕ) {a : ℕ} (p : BinaryResearch.Part a) : Prop :=
  ∀ j : ℕ, p.val.parts.count (2 ^ j) ≤ n / 2 ^ j

lemma fits_mono {n m a : ℕ} (p : BinaryResearch.Part a)
    (hnm : n ≤ m) (hp : Fits n p) : Fits m p :=
  fun j => (hp j).trans (Nat.div_le_div_right hnm)

lemma capacitySummand_step_of_fits (n a : ℕ) (p : BinaryResearch.Part a)
    (hp : Fits n p) :
    capacitySummand (n + 1) p = capacitySummand n p * capacityFactor (n + 1) n := by
  classical
  have hp' := fits_mono p (Nat.le_succ n) hp
  unfold Fits at hp' hp
  unfold capacitySummand capacityFactor
  rw [ite_eq_left hp', ite_eq_left hp]
  have he :
      (∏ j ∈ range (n + 1), (1 + X ^ (2 ^ j) : ℤ[X]) ^
        (n / 2 ^ j - p.val.parts.count (2 ^ j))) =
      ∏ j ∈ range (n + 2), (1 + X ^ (2 ^ j) : ℤ[X]) ^
        (n / 2 ^ j - p.val.parts.count (2 ^ j)) := by
    conv_rhs => rw [prod_range_succ]
    have hz : n / 2 ^ (n + 1) = 0 :=
      Nat.div_eq_of_lt (lt_trans (Nat.lt_succ_self n) (n + 1).lt_two_pow_self)
    have hc0 : p.val.parts.count (2 ^ (n + 1)) = 0 := by
      have hzero := hp (n + 1)
      rw [hz] at hzero
      exact Nat.eq_zero_of_le_zero hzero
    simp [hz,hc0]
  rw [he, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [← pow_add]
  congr 1
  have h₁ := hp j
  have h₂ : n / 2 ^ j ≤ (n + 1) / 2 ^ j := Nat.div_le_div_right (Nat.le_succ n)
  omega

noncomputable def newCapacitySummand (n : ℕ) {a : ℕ} (p : BinaryResearch.Part a) : ℤ[X] := by
  classical
  exact if Fits n p then 0 else capacitySummand (n + 1) p

noncomputable def newCapacityRow (n a : ℕ) : ℤ[X] :=
  ∑ p : BinaryResearch.Part a, newCapacitySummand n p

/-- At arbitrary occupied weight, the row from the preceding capacity is
smoothed by a full ordinary uniform factor. The only correction is the
positive sum of genuinely new admissible partitions. -/
theorem capacityRow_step (n a : ℕ) :
    capacityRow (n + 1) a =
      capacityRow n a * uniform (jumpLength n) + newCapacityRow n a := by
  classical
  unfold capacityRow newCapacityRow
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hf : Fits n p
  · unfold newCapacitySummand
    rw [ite_eq_left hf, add_zero, ← capacityFactor_step_uniform]
    exact capacitySummand_step_of_fits n a p hf
  · unfold newCapacitySummand
    rw [ite_eq_right hf]
    have hzero : capacitySummand n p = 0 := by
      unfold capacitySummand
      exact ite_eq_right hf
    rw [hzero, zero_mul, zero_add]

lemma count_pair_weight_le (s : Multiset ℕ) (u v : ℕ) (hne : u ≠ v) :
    s.count u * u + s.count v * v ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    by_cases hu : i = u
    · subst i
      rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (Ne.symm hne),
        Multiset.sum_cons, Nat.add_mul, one_mul]
      omega
    · by_cases hv : i = v
      · subst i
        rw [Multiset.count_cons_of_ne hne, Multiset.count_cons_self,
          Multiset.sum_cons, Nat.add_mul, one_mul]
        omega
      · rw [Multiset.count_cons_of_ne (Ne.symm hu),
          Multiset.count_cons_of_ne (Ne.symm hv), Multiset.sum_cons]
        omega

/-- A partition becoming admissible at the next capacity must saturate a
carry level; the total occupied weight at that single level is n+1. -/
theorem new_capacity_saturates (n a : ℕ) (p : BinaryResearch.Part a)
    (hnew : Fits (n + 1) p) (hold : ¬ Fits n p) :
    ∃ d : ℕ, (∃ j : ℕ, d = 2 ^ j ∧ d ∣ n + 1) ∧
      p.val.parts.count d * d = n + 1 := by
  classical
  unfold Fits at hold
  push Not at hold
  obtain ⟨j, hj⟩ := hold
  have hbound := hnew j
  have hs := capacity_floor_step n j
  have hd : 2 ^ j ∣ n + 1 := by
    by_contra h
    rw [ite_eq_right h] at hs
    omega
  rw [ite_eq_left hd] at hs
  have he : p.val.parts.count (2 ^ j) = (n + 1) / 2 ^ j := by omega
  refine ⟨2 ^ j, ⟨j, rfl, hd⟩, ?_⟩
  rw [he, Nat.div_mul_cancel hd]

/-- Below twice the next capacity there cannot be two distinct saturated
levels, even without assuming unimodality or any curvature property. -/
theorem new_capacity_unique_saturation (n a : ℕ) (p : BinaryResearch.Part a)
    (ha : a < 2 * (n + 1)) (hnew : Fits (n + 1) p) (hold : ¬ Fits n p) :
    ∃ d : ℕ, (∃ j : ℕ, d = 2 ^ j ∧ d ∣ n + 1) ∧
      p.val.parts.count d * d = n + 1 ∧
      ∀ e : ℕ, p.val.parts.count e * e = n + 1 → e = d := by
  obtain ⟨d, hd, hw⟩ := new_capacity_saturates n a p hnew hold
  refine ⟨d, hd, hw, ?_⟩
  intro e he
  by_contra hne
  have h := count_pair_weight_le p.val.parts d e (Ne.symm hne)
  rw [p.val.parts_sum, hw, he] at h
  omega

/-- At the exact conjecture diagonal, every newly admissible partition
consists entirely of copies of a single power of two. -/
theorem new_capacity_diagonal_pure (n : ℕ) (p : BinaryResearch.Part (n + 1))
    (hnew : Fits (n + 1) p) (hold : ¬ Fits n p) :
    ∃ d : ℕ, (∃ j : ℕ, d = 2 ^ j ∧ d ∣ n + 1) ∧
      ∀ e ∈ p.val.parts, e = d := by
  obtain ⟨d, hd, hw⟩ := new_capacity_saturates n (n + 1) p hnew hold
  refine ⟨d, hd, ?_⟩
  intro e he
  by_contra hne
  have h := count_pair_weight_le p.val.parts d e (Ne.symm hne)
  rw [p.val.parts_sum, hw] at h
  have hpos : 0 < p.val.parts.count e * e :=
    Nat.mul_pos (Multiset.count_pos.mpr he) (p.val.parts_pos he)
  omega

end Swarm.BBFM7ComplementRows
