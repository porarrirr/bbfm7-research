import BBFM.Binary.Results
import BBFM.Binary.UniformProducts
import BBFM.Binary.GeometricLC

open Polynomial Finset BinaryShape BinaryResearch

namespace Swarm.BBFM7ComplementRows

/-- Capacity n, occupied binary-partition weight a. Unlike the diagonal,
a can exceed n. Multiplicities exceeding capacity contribute zero. -/
noncomputable def capacitySummand (n : ℕ) {a : ℕ} (p : BinaryResearch.Part a) : ℤ[X] := by
  classical
  exact if ∀ j : ℕ, p.val.parts.count (2 ^ j) ≤ n / 2 ^ j then
    ∏ j ∈ range (n + 1), (1 + X ^ (2 ^ j)) ^ (n / 2 ^ j - p.val.parts.count (2 ^ j))
  else 0

noncomputable def capacityRow (n a : ℕ) : ℤ[X] :=
  ∑ p : BinaryResearch.Part a, capacitySummand n p

noncomputable def capacityFactor (n a : ℕ) : ℤ[X] :=
  ∏ j ∈ range (n + 1), (1 + X ^ (2 ^ j)) ^ (n / 2 ^ j - a / 2 ^ j)

/-- Above the occupied-weight diagonal, every partition is admissible;
the extra capacity factors are independent of the partition. -/
theorem capacityRow_factor (n a : ℕ) (ha : a ≤ n) :
    capacityRow n a = numB a * capacityFactor n a := by
  classical
  unfold capacityRow
  rw [numerator_eq_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  unfold capacitySummand capacityFactor
  have hbound (j : ℕ) := multiplicity_bound a p.val j
  have hmono (j : ℕ) : a / 2 ^ j ≤ n / 2 ^ j := Nat.div_le_div_right ha
  rw [ite_eq_left (fun j => (hbound j).trans (hmono j)), hBPartition_extend a n p.val ha,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← pow_add]
  congr 1
  have := hbound j
  have := hmono j
  omega

@[simp] theorem capacityFactor_self (n : ℕ) : capacityFactor n n = 1 := by
  simp [capacityFactor]

@[simp] theorem capacityRow_diagonal (n : ℕ) : capacityRow n n = numB n := by
  rw [capacityRow_factor n n le_rfl, capacityFactor_self, mul_one]

lemma capacityFactor_succ (n a : ℕ) (ha : a ≤ n) :
    capacityFactor (n + 1) a = capacityFactor n a * capacityFactor (n + 1) n := by
  unfold capacityFactor
  have he :
      (∏ j ∈ range (n + 1), (1 + X ^ (2 ^ j) : ℤ[X]) ^ (n / 2 ^ j - a / 2 ^ j)) =
      ∏ j ∈ range (n + 2), (1 + X ^ (2 ^ j) : ℤ[X]) ^ (n / 2 ^ j - a / 2 ^ j) := by
    conv_rhs => rw [prod_range_succ]
    have hz : n / 2 ^ (n + 1) = 0 :=
      Nat.div_eq_of_lt (lt_trans (Nat.lt_succ_self n) (n + 1).lt_two_pow_self)
    have haz : a / 2 ^ (n + 1) = 0 :=
      Nat.div_eq_of_lt (lt_of_le_of_lt ha
        (lt_trans (Nat.lt_succ_self n) (n + 1).lt_two_pow_self))
    simp [hz,haz]
  rw [he, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← pow_add]
  congr 1
  have h₁ : a / 2 ^ j ≤ n / 2 ^ j := Nat.div_le_div_right ha
  have h₂ : n / 2 ^ j ≤ (n + 1) / 2 ^ j := Nat.div_le_div_right (Nat.le_succ n)
  omega

lemma capacity_floor_step (n j : ℕ) :
    (n + 1) / 2 ^ j - n / 2 ^ j = if 2 ^ j ∣ n + 1 then 1 else 0 := by
  rw [Nat.succ_div]
  omega

lemma capacityFactor_carry (n : ℕ) :
    capacityFactor (n + 1) n =
      ∏ j ∈ range (padicValNat 2 (n + 1) + 1), (1 + X ^ (2 ^ j)) := by
  unfold capacityFactor
  have hval : padicValNat 2 (n + 1) ≤ n := by
    have hd : 2 ^ padicValNat 2 (n + 1) ∣ n + 1 := pow_padicValNat_dvd
    have hp := Nat.le_of_dvd (by omega : 0 < n + 1) hd
    have hl := (padicValNat 2 (n + 1)).lt_two_pow_self
    omega
  have he (j : ℕ) :
      (1 + X ^ (2 ^ j) : ℤ[X]) ^ ((n + 1) / 2 ^ j - n / 2 ^ j) =
        if j ≤ padicValNat 2 (n + 1) then 1 + X ^ (2 ^ j) else 1 := by
    rw [capacity_floor_step]
    have hd := padicValNat_dvd_iff_le_of_ne_one (n := j)
      (by norm_num : 2 ≠ 1) (by omega : n + 1 ≠ 0)
    by_cases hj : j ≤ padicValNat 2 (n + 1)
    · simp [hj, hd.mpr hj]
    · have hn : ¬ 2 ^ j ∣ n + 1 := fun h => hj (hd.mp h)
      simp [hj, hn]
  simp_rw [he]
  symm
  calc
    ∏ j ∈ range (padicValNat 2 (n + 1) + 1), (1 + X ^ (2 ^ j) : ℤ[X]) =
        ∏ j ∈ range (padicValNat 2 (n + 1) + 1),
          (if j ≤ padicValNat 2 (n + 1) then 1 + X ^ (2 ^ j) else 1) := by
      apply prod_congr rfl
      intro j hj
      rw [ite_eq_left (by simpa using mem_range.mp hj)]
    _ = _ := by
      apply prod_subset (range_mono (by omega))
      intro j hj hsmall
      simp only [mem_range] at hsmall
      rw [ite_eq_right (by omega)]

/-- Each single capacity increment (including carries) is an ordinary,
not even-spaced, uniform polynomial. -/
theorem capacityFactor_step_uniform (n : ℕ) :
    capacityFactor (n + 1) n = uniform (jumpLength n) := by
  rw [capacityFactor_carry]
  unfold jumpLength uniform
  apply mul_right_cancel₀ (b := ((X : ℤ[X]) - 1))
  · intro h
    have h0 := congrArg (fun P : ℤ[X] => P.coeff 0) h
    norm_num [coeff_sub] at h0
  · rw [binary_product_telescopes]
    exact (geom_sum_mul (X : ℤ[X]) _).symm

theorem capacityFactor_uniform (n a : ℕ) (ha : a ≤ n) :
    capacityFactor n a = ∏ i ∈ Ico a n, uniform (jumpLength i) := by
  induction n with
  | zero =>
    have h : a = 0 := by omega
    subst a
    simp
  | succ n ih =>
    by_cases h : a ≤ n
    · have he : Ico a (n + 1) = insert n (Ico a n) := by
        ext i
        simp only [mem_Ico, mem_insert]
        omega
      rw [capacityFactor_succ n a h, ih h, capacityFactor_step_uniform, he,
        prod_insert (by simp)]
      exact mul_comm _ _
    · have h' : a = n + 1 := by omega
      subst a
      simp

theorem capacityRow_uniform (n a : ℕ) (ha : a ≤ n) :
    capacityRow n a = numB a * ∏ i ∈ Ico a n, uniform (jumpLength i) := by
  rw [capacityRow_factor n a ha, capacityFactor_uniform n a ha]

/-- Power-concavity on the diagonal propagates across infinitely many
capacities, losing precisely one parameter per unit of extra capacity. -/
theorem capacityRow_powerConcave (n a : ℕ) (ha : a ≤ n) (ha2 : 2 ≤ a)
    (p : ℤ) (hp : 1 ≤ p) (hpc : PowerConcave p (numB a)) :
    ∃ D : ℕ, HasShape (capacityRow n a) D ∧
      0 < (capacityRow n a).coeff 0 ∧
      PowerConcave (p + ((n - a : ℕ) : ℤ)) (capacityRow n a) := by
  rw [capacityRow_uniform n a ha]
  have h := uniform_factors_powerConcave (numB a) (2 * center a) p hp
    (numB_shape a (by omega)) (numB_coeff_pos a (by omega) 0 (by omega))
    hpc (Ico a n) jumpLength (fun i _ => jumpLength_pos i)
  simpa only [Nat.card_Ico] using h

/-- Ordinary log-concavity transfers across the same whole infinite region,
without requiring a quantitative bound on the original row. -/
theorem capacityRow_logConcave (n a : ℕ) (ha : a ≤ n) (ha2 : 2 ≤ a)
    (hlc : CoeffLogConcave (numB a)) : CoeffLogConcave (capacityRow n a) := by
  rw [capacityRow_uniform n a ha]
  have hh : ∀ s : Finset ℕ, ∃ d : ℕ,
      HasShape (numB a * ∏ i ∈ s, uniform (jumpLength i)) d ∧
      0 < (numB a * ∏ i ∈ s, uniform (jumpLength i)).coeff 0 ∧
      CoeffLogConcave (numB a * ∏ i ∈ s, uniform (jumpLength i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (show ∃ d : ℕ, HasShape (numB a) d ∧
        0 < (numB a).coeff 0 ∧ CoeffLogConcave (numB a) from
          ⟨2 * center a, numB_shape a (by omega),
            numB_coeff_pos a (by omega) 0 (by omega), hlc⟩)
    | @insert i s hi ih =>
      obtain ⟨d, hs, hz, hc⟩ := ih
      let Q := numB a * ∏ j ∈ s, uniform (jumpLength j)
      have he : numB a * ∏ j ∈ insert i s, uniform (jumpLength j) =
          Q * uniform (jumpLength i) := by
        rw [prod_insert hi]
        dsimp [Q]
        ring
      rw [he]
      refine ⟨d + jumpLength i - 1, uniform_product_shape Q d _ (jumpLength_pos i) hs hz, ?_, ?_⟩
      · rw [mul_coeff_zero, uniform_coeff, ite_eq_left (jumpLength_pos i), mul_one]
        exact hz
      · intro k hk
        exact BinaryLC.logconcave_mul_uniform Q d (jumpLength i) hs.support
          (shape_coeff_pos Q d hs hz) hc k hk
  exact (hh (Ico a n)).choose_spec.2.2

/-- Appending a single one simultaneously to capacity and occupied weight
preserves every complement multiplicity, with no hypothesis a ≤ n. -/
theorem capacitySummand_odd_odd (n a : ℕ) (p : BinaryResearch.Part (2 * a)) :
    capacitySummand (2 * n + 1) (appendOne p) = capacitySummand (2 * n) p := by
  classical
  have hcap : (∀ j : ℕ, (appendOne p).val.parts.count (2 ^ j) ≤ (2 * n + 1) / 2 ^ j) ↔
      (∀ j : ℕ, p.val.parts.count (2 ^ j) ≤ (2 * n) / 2 ^ j) := by
    apply forall_congr'
    intro j
    cases j with
    | zero => simp [appendOne]
    | succ j => rw [div_odd_two_pow]; simp [appendOne]
  unfold capacitySummand
  rw [hcap]
  split_ifs
  · rw [Finset.prod_range_succ]
    have hlast : (2 * n + 1) / 2 ^ (2 * n + 1) = 0 :=
      Nat.div_eq_of_lt (2 * n + 1).lt_two_pow_self
    simp only [hlast, Nat.zero_sub, pow_zero, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    congr 1
    cases j with
    | zero => simp [appendOne]
    | succ j => rw [div_odd_two_pow]; simp [appendOne]
  · rfl

/-- Simultaneous parity reduction on the full two-dimensional row family. -/
theorem capacityRow_odd_odd (n a : ℕ) :
    capacityRow (2 * n + 1) (2 * a + 1) = capacityRow (2 * n) (2 * a) := by
  unfold capacityRow
  symm
  apply Fintype.sum_equiv (oddEquiv a)
  intro p
  exact (capacitySummand_odd_odd n a p).symm

end Swarm.BBFM7ComplementRows
