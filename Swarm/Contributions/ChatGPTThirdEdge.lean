import BBFM.Binary.PowerConcavity
import BBFM.Binary.Unimodality.FiniteBases

open Polynomial Finset BinaryResearch BinaryCertificate
namespace Swarm.ChatGPTThirdEdge
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

abbrev A (m k : ℕ) : ℤ := (numB (2 * m)).coeff k

lemma b_even_part_local (n : ℕ) : b n = b (2 * (n / 2)) := by
  simpa only [numB_coeff_zero] using
    congrArg (fun P : ℤ[X] => P.coeff 0) (numB_even_part n)

lemma prefix_average (p q : ℕ) (hpq : p ≤ q) :
    ((q : ℤ) + 1) * b (2 * p) ≤ ((p : ℤ) + 1) * b (2 * q) := by
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    have hbound : b (2 * p) ≤ ((p : ℤ) + 1) * b (q + 1) := by
      rw [b_even_sum]
      calc
        _ ≤ ∑ j ∈ range (p + 1), b (q + 1) := by
          apply sum_le_sum
          intro j hj
          exact b_mono (by have := mem_range.mp hj; omega)
        _ = _ := by simp
    rw [show 2 * (q + 1) = 2 * q + 2 by omega, b_even]
    push_cast
    nlinarith only [ih, hbound]

lemma scaled_count (i m : ℕ) (him : i ≤ m) :
    ((m : ℤ) + 1) * b i ≤ ((i : ℤ) + 2) * b m := by
  have h := prefix_average (i / 2) (m / 2) (by omega)
  rw [← b_even_part_local i, ← b_even_part_local m] at h
  have hleft : (m : ℤ) + 1 ≤ 2 * ((m / 2 : ℕ) : ℤ) + 2 := by omega
  have hright : 2 * ((i / 2 : ℕ) : ℤ) + 2 ≤ (i : ℤ) + 2 := by omega
  nlinarith only [h, mul_le_mul_of_nonneg_right hleft (b_nonneg i),
    mul_le_mul_of_nonneg_right hright (b_nonneg m)]

lemma weighted_sum (t : ℕ) :
    12 * (∑ j ∈ range (t + 1), (j : ℤ)^2 * ((j : ℤ) + 2)) =
      ((t : ℤ) + 1) * t * (3 * ((t : ℤ) + 1)^2 + 5 * ((t : ℤ) + 1) - 4) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [sum_range_succ]
    push_cast
    nlinarith only [ih]

lemma scaled_previous_second (t : ℕ) :
    ((t : ℤ) + 2) * A t 2 ≤
      2 * (∑ j ∈ range (t + 1), (j : ℤ)^2 * ((j : ℤ) + 2)) * b (t + 1) := by
  rw [A, coeff_two_moment]
  have h : ((t : ℤ) + 2) * (∑ j ∈ range (t + 1), (j : ℤ)^2 * b j) ≤
      (∑ j ∈ range (t + 1), (j : ℤ)^2 * ((j : ℤ) + 2)) * b (t + 1) := by
    rw [mul_sum, sum_mul]
    apply sum_le_sum
    intro j hj
    have hjt : j ≤ t + 1 := by have := mem_range.mp hj; omega
    have hj' := scaled_count j (t + 1) hjt
    push_cast at hj'
    nlinarith only [mul_le_mul_of_nonneg_left hj' (sq_nonneg (j : ℤ))]
  nlinarith only [h]

lemma previous_second_budget (t : ℕ) (ht : 48 ≤ t) :
    3 * A t 2 ≤
      (2 * ((t : ℤ) + 1)^3 - 12 * ((t : ℤ) + 1)^2 + 4 * ((t : ℤ) + 1)) *
        b (t + 1) := by
  let m : ℤ := (t : ℤ) + 1
  let S : ℤ := ∑ j ∈ range (t + 1), (j : ℤ)^2 * ((j : ℤ) + 2)
  have hm : 49 ≤ m := by dsimp [m]; omega
  have hs := weighted_sum t
  change 12 * S = m * (t : ℤ) * (3 * m^2 + 5 * m - 4) at hs
  have ht' : (t : ℤ) = m - 1 := by dsimp [m]; ring
  rw [ht'] at hs
  have hpoly : 0 ≤ m^3 - 22*m^2 - 7*m + 4 := by
    nlinarith only [mul_nonneg (sq_nonneg m) (show 0 ≤ m - 23 by omega),
      mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m - 7 by omega)]
  have he : 6 * S ≤ (m + 1) * (2*m^3 - 12*m^2 + 4*m) := by
    nlinarith only [hs, mul_nonneg (show 0 ≤ m by omega) hpoly]
  have hscaled := scaled_previous_second t
  change ((t : ℤ) + 2) * A t 2 ≤ 2 * S * b (t + 1) at hscaled
  rw [ht'] at hscaled
  have hb := mul_le_mul_of_nonneg_right he (b_nonneg (t + 1))
  have hc : (m + 1) * (3 * A t 2) ≤
      (m + 1) * ((2*m^3 - 12*m^2 + 4*m) * b (t + 1)) := by
    nlinarith only [hscaled, hb]
  exact le_of_mul_le_mul_left hc (by omega)

lemma jump_three (t : ℕ) : (jump t).coeff 3 = 0 := by
  change (BinarySummandCoefficients.product _ (2 * t + 3)).coeff 3 = 0
  rw [BinarySummandCoefficients.truncate _ _ _ (by omega) (by omega),
    BinarySummandCoefficients.product_two_coeff_three]
  simp

lemma A_two_succ (t : ℕ) :
    A (t+1) 2 = A t 2 + 2 * ((t : ℤ)+1)^2 * b (t+1) := by
  simpa only [A, show 2*(t+1)=2*t+2 by omega, Nat.cast_add, Nat.cast_one]
    using coeff_two_even_simplified t

lemma A_three_succ (t : ℕ) :
    A (t+1) 3 = A t 3 + A t 1 + ((2*t+2).choose 3 : ℤ) * b (t+1) +
      (2*(t : ℤ)+2) * (numB (t+1)).coeff 1 := by
  unfold A
  rw [show 2*(t+1)=2*t+2 by omega, numB_even_recurrence]
  norm_num [coeff_mul, Nat.antidiagonal_succ, coeff_one_add_X_pow,
    jump_coeff_zero, jump_coeff_one, jump_coeff_two, jump_three,
    comp_square_coeff, numB_coeff_zero]
  ring

lemma A_four_succ (t : ℕ) :
    A (t+1) 4 = A t 4 + A t 2 + (jump t).coeff 4 * A t 0 +
      ((2*t+2).choose 4 : ℤ) * b (t+1) +
      ((2*t+2).choose 2 : ℤ) * (numB (t+1)).coeff 1 +
      (numB (t+1)).coeff 2 := by
  unfold A
  rw [show 2*(t+1)=2*t+2 by omega, numB_even_recurrence]
  norm_num [coeff_mul, Nat.antidiagonal_succ, coeff_one_add_X_pow,
    jump_coeff_zero, jump_coeff_one, jump_coeff_two, jump_three,
    comp_square_coeff, numB_coeff_zero]
  ring

lemma choose_two_formula (t : ℕ) :
    (2*t+2).choose 2 = (t+1)*(2*t+1) := by
  rw [Nat.choose_two_right, show 2*t+2-1=2*t+1 by omega,
    show (2*t+2)*(2*t+1)=2*((t+1)*(2*t+1)) by ring]
  omega

lemma choose_three_formula (t : ℕ) :
    3 * ((2*t+2).choose 3 : ℤ) =
      4*((t : ℤ)+1)^3 - 6*((t : ℤ)+1)^2 + 2*((t : ℤ)+1) := by
  have h := Nat.choose_succ_right_eq (2*t+2) 2
  rw [show 2*t+2-2=2*t by omega, choose_two_formula] at h
  have h' := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at h'
  nlinarith only [h']

lemma choose_four_budget (t : ℕ) (ht : 1 ≤ t) :
    ((t : ℤ)+1)*((2*t+2).choose 3 : ℤ) - 2*((2*t+2).choose 4 : ℤ) =
      ((t : ℤ)+1)*t*(2*(t : ℤ)+1) := by
  have h := Nat.choose_succ_right_eq (2*t+2) 3
  have h' := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast [Nat.cast_sub (by omega : 3 ≤ 2*t+2)] at h'
  have hsub : ((2*t-1 : ℕ) : ℤ) = 2*(t : ℤ)-1 := by omega
  rw [hsub] at h'
  let C3 : ℤ := ((2*t+2).choose 3 : ℤ)
  let C4 : ℤ := ((2*t+2).choose 4 : ℤ)
  change ((t : ℤ)+1)*C3 - 2*C4 = ((t : ℤ)+1)*t*(2*(t : ℤ)+1)
  have e3 : 3*C3 =
      4*((t : ℤ)+1)^3 - 6*((t : ℤ)+1)^2 + 2*((t : ℤ)+1) := by
    dsimp [C3]
    exact choose_three_formula t
  have e4 : 4*C4 = C3*(2*(t : ℤ)-1) := by
    dsimp [C3,C4]
    linarith only [h']
  have e3scaled := congrArg (fun x : ℤ =>
    (4*((t : ℤ)+1)+2*(2*(t : ℤ)-1))*x) e3
  have e4scaled := congrArg (fun x : ℤ => 6*x) e4
  have h12 : 12*(((t : ℤ)+1)*C3 - 2*C4) =
      12*(((t : ℤ)+1)*t*(2*(t : ℤ)+1)) := by
    nlinarith only [e3scaled,e4scaled]
  linarith only [h12]

lemma half_first_bound (t : ℕ) (ht : 1 ≤ t) :
    (numB (t+1)).coeff 1 ≤ (t : ℤ) * b (t+1) := by
  have h := first_balance (t+1)
  rw [← b_even_sum] at h
  have hmono := b_mono (show t+1 ≤ 2*t by omega)
  push_cast at h
  nlinarith only [h, hmono]

lemma half_second_bound (n : ℕ) :
    2*(numB n).coeff 2 ≤ (n : ℤ)*(numB n).coeff 1 := by
  rw [numB_even_part n, coeff_two_moment, coeff_one_moment]
  have hs : 2*(∑ j ∈ range (n/2+1), (j : ℤ)^2 * b j) ≤
      (n : ℤ)*(∑ j ∈ range (n/2+1), (j : ℤ) * b j) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro j hj
    have hj' : 2*(j : ℤ) ≤ (n : ℤ) := by
      have := mem_range.mp hj
      omega
    nlinarith only [mul_le_mul_of_nonneg_right hj'
      (mul_nonneg (show 0 ≤ (j : ℤ) by positivity) (b_nonneg j))]
  nlinarith only [hs]

lemma lower_step (t : ℕ) (ht : 48 ≤ t)
    (ih : (t : ℤ)*A t 2 ≤ 2*A t 3) :
    ((t : ℤ)+1)*A (t+1) 2 ≤ 2*A (t+1) 3 := by
  rw [A_two_succ, A_three_succ]
  have hc := congrArg (fun x : ℤ => x * b (t+1)) (choose_three_formula t)
  have h1 : 0 ≤ A t 1 := numB_nonneg _ _
  have hh := mul_nonneg (show 0 ≤ 2*(t : ℤ)+2 by positivity)
    (numB_nonneg (t+1) 1)
  nlinarith only [ih, previous_second_budget t ht, hc, h1, hh]

lemma upper_step (t : ℕ) (ht : 48 ≤ t)
    (hlower : (t : ℤ)*A t 2 ≤ 2*A t 3)
    (ih : 2*A t 4 ≤ (t : ℤ)*A t 3) :
    2*A (t+1) 4 ≤ ((t : ℤ)+1)*A (t+1) 3 := by
  rw [A_four_succ, A_three_succ]
  have hc := congrArg (fun x : ℤ => x * b (t+1)) (choose_four_budget t (by omega))
  have hc2 : ((2*t+2).choose 2 : ℤ) = ((t : ℤ)+1)*(2*(t : ℤ)+1) := by
    exact_mod_cast choose_two_formula t
  have hc2' := congrArg (fun x : ℤ => x * (numB (t+1)).coeff 1) hc2
  have hhalf := mul_le_mul_of_nonneg_left (half_first_bound t (by omega))
    (show 0 ≤ ((t : ℤ)+1)*(2*(t : ℤ)+1) by positivity)
  have hh2 := half_second_bound (t+1)
  push_cast at hh2
  have h2 : 0 ≤ A t 2 := numB_nonneg _ _
  have hprev : 2*A t 2 ≤ A t 3 := by
    nlinarith only [hlower, mul_nonneg (show 0 ≤ (t : ℤ)-4 by omega) h2]
  have hcenter : 1 ≤ center (2*t) := by rw [center_double]; omega
  have hmono : A t 0 ≤ A t 1 :=
    (numB_shape (2*t) (by omega)).mono 0 (by omega)
  have h0 : 0 ≤ A t 0 := numB_nonneg _ _
  have h1 : 0 ≤ A t 1 := numB_nonneg _ _
  have hj := mul_le_mul_of_nonneg_right (jump_coeff_bounded t 4).2 h0
  have hgeom : 2*(jump t).coeff 4*A t 0 ≤ ((t : ℤ)+1)*A t 1 := by
    nlinarith only [hj, hmono, mul_nonneg (show 0 ≤ (t : ℤ)-1 by omega) h1]
  nlinarith only [ih, hc, hc2', hhalf, hh2, hprev, hgeom]

lemma list_ratios (m : ℕ) (p : List ℕ) (he : listPoly p = numB (2*m))
    (hlo : m * p[2]?.getD 0 ≤ 2 * p[3]?.getD 0)
    (hhi : 2 * p[4]?.getD 0 ≤ m * p[3]?.getD 0) :
    (m : ℤ)*A m 2 ≤ 2*A m 3 ∧ 2*A m 4 ≤ (m : ℤ)*A m 3 := by
  unfold A
  rw [← he]
  simp only [listPoly_coeff]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

theorem ratios_finite (m : ℕ) (hm : 4 ≤ m) (hm' : m ≤ 48) :
    (m : ℤ)*A m 2 ≤ 2*A m 3 ∧ 2*A m 4 ≤ (m : ℤ)*A m 3 := by
  interval_cases m
  · exact list_ratios 4 Bases.p008 Bases.numerator008 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 5 Bases.p010 Bases.numerator010 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 6 Bases.p012 Bases.numerator012 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 7 Bases.p014 Bases.numerator014 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 8 Bases.p016 Bases.numerator016 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 9 Bases.p018 Bases.numerator018 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 10 Bases.p020 Bases.numerator020 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 11 Bases.p022 Bases.numerator022 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 12 Bases.p024 Bases.numerator024 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 13 Bases.p026 Bases.numerator026 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 14 Bases.p028 Bases.numerator028 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 15 Bases.p030 Bases.numerator030 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 16 Bases.p032 Bases.numerator032 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 17 Bases.p034 Bases.numerator034 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 18 Bases.p036 Bases.numerator036 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 19 Bases.p038 Bases.numerator038 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 20 Bases.p040 Bases.numerator040 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 21 Bases.p042 Bases.numerator042 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 22 Bases.p044 Bases.numerator044 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 23 Bases.p046 Bases.numerator046 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 24 Bases.p048 Bases.numerator048 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 25 Bases.p050 Bases.numerator050 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 26 Bases.p052 Bases.numerator052 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 27 Bases.p054 Bases.numerator054 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 28 Bases.p056 Bases.numerator056 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 29 Bases.p058 Bases.numerator058 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 30 Bases.p060 Bases.numerator060 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 31 Bases.p062 Bases.numerator062 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 32 Bases.p064 Bases.numerator064 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 33 Bases.p066 Bases.numerator066 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 34 Bases.p068 Bases.numerator068 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 35 Bases.p070 Bases.numerator070 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 36 Bases.p072 Bases.numerator072 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 37 Bases.p074 Bases.numerator074 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 38 Bases.p076 Bases.numerator076 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 39 Bases.p078 Bases.numerator078 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 40 Bases.p080 Bases.numerator080 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 41 Bases.p082 Bases.numerator082 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 42 Bases.p084 Bases.numerator084 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 43 Bases.p086 Bases.numerator086 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 44 Bases.p088 Bases.numerator088 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 45 Bases.p090 Bases.numerator090 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 46 Bases.p092 Bases.numerator092 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 47 Bases.p094 Bases.numerator094 (by decide +kernel) (by decide +kernel)
  · exact list_ratios 48 Bases.p096 Bases.numerator096 (by decide +kernel) (by decide +kernel)

theorem ratios_all (m : ℕ) (hm : 4 ≤ m) :
    (m : ℤ)*A m 2 ≤ 2*A m 3 ∧ 2*A m 4 ≤ (m : ℤ)*A m 3 := by
  induction m with
  | zero => omega
  | succ t ih =>
    by_cases ht : t+1 ≤ 48
    · exact ratios_finite (t+1) hm ht
    · have h := ih (by omega)
      push_cast
      exact ⟨lower_step t (by omega) h.1, upper_step t (by omega) h.1 h.2⟩

theorem third_edge_even (m : ℕ) (hm : 3 ≤ m) :
    A m 2 * A m 4 ≤ A m 3 ^ 2 := by
  by_cases hs : m = 3
  · subst m
    change (numB 6).coeff 2 * (numB 6).coeff 4 ≤ (numB 6).coeff 3 ^ 2
    rw [← Bases.numerator006]
    norm_num [listPoly_coeff, Bases.p006]
  · have h := ratios_all m (by omega)
    have h2 : 0 ≤ A m 2 := numB_nonneg _ _
    have h3 : 0 ≤ A m 3 := numB_nonneg _ _
    have hl := mul_le_mul_of_nonneg_right h.1 h3
    have hr := mul_le_mul_of_nonneg_left h.2 h2
    nlinarith only [hl, hr]

/-- The third internal coefficient inequality for all source parameters. -/
theorem third_edge (n : ℕ) (hn : 6 ≤ n) :
    (numB n).coeff 2 * (numB n).coeff 4 ≤ (numB n).coeff 3 ^ 2 := by
  rw [numB_even_part n]
  exact third_edge_even (n/2) (by omega)

end
end Swarm.ChatGPTThirdEdge
