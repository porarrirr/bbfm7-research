import Swarm.Contributions.BBFM7ExactSaddleOverlap
import Swarm.Contributions.BBFM7OuterEndpoints
import Swarm.Contributions.BBFM7CentralIntervalChain

/-!
Exact connection of the new shift-4 small-tilt candidate (#344, #322)
to the shift-5 outer endpoint and to the central certificate reference
sum. The theorem proves parameter coverage, not positivity of curvature.
-/

open scoped BigOperators
namespace Swarm.BBFM7.ShiftFourCoverage

open ExactSaddleOverlap

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

/-- Sharper secant on the same interval as the verified logistic_gap. -/
theorem logistic_gap_eighth {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (y-x)/8 ≤ logistic x - logistic y := by
  have he : Real.exp y = Real.exp x * Real.exp (y-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hx1 : 1 ≤ Real.exp x := by
    simpa using Real.exp_le_exp.mpr hx
  have hy3 : Real.exp y ≤ 3 :=
    (Real.exp_le_exp.mpr hy).trans exp_one_le_three
  have hdelta : y-x ≤ Real.exp (y-x)-1 := by
    linarith [Real.add_one_le_exp (y-x)]
  have hmul := mul_le_mul_of_nonneg_left hdelta (Real.exp_pos x).le
  have hnum : Real.exp x * (y-x) ≤ Real.exp y - Real.exp x := by
    rw [he]
    nlinarith only [hmul]
  have hden : (1+Real.exp x)*(1+Real.exp y) ≤ 8*Real.exp x := by
    calc
      _ ≤ (2*Real.exp x)*4 := mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)
      _ = _ := by ring
  rw [logistic_sub]
  apply (le_div_iff₀ (by positivity :
    0 < (1+Real.exp x)*(1+Real.exp y))).2
  have hs := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ (y-x)/8 by linarith)
  nlinarith only [hs, hnum]

theorem scale400 (m : ℕ) (hm : 400 ≤ m) :
    ∃ i ∈ Finset.range (Nat.log 2 m + 1),
      400*(2:ℕ)^i ≤ m ∧ m < 800*(2:ℕ)^i := by
  let i := Nat.log 2 (m/400)
  have hn : m/400 ≠ 0 := by omega
  have hle : (2:ℕ)^i ≤ m/400 := Nat.pow_log_le_self 2 hn
  have hlt : m/400 < 2*(2:ℕ)^i := by
    simpa [i, pow_succ, Nat.mul_comm] using
      (Nat.lt_pow_succ_log_self (b := 2) (by decide) (m/400))
  have hw : (2:ℕ)^i ≤ m := by omega
  have hi : i ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hw
  exact ⟨i, Finset.mem_range.mpr (by omega), by omega, by omega⟩

/-- The selected dyadic scale has many groups: its exact floor weight
is at least 3m/2, rather than just m. -/
theorem floor_weight_strong (m w : ℕ) (hw : 0 < w) (hm : 400*w ≤ m) :
    (3:ℝ)*(m:ℝ)/2 ≤ 2*((m/w:ℕ):ℝ)*(w:ℝ) := by
  have hdm : (m/w)*w + m%w = m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m w
  have hmod := Nat.mod_lt m hw
  have hnat : 3*m ≤ 4*((m/w)*w) := by omega
  have hreal : (3:ℝ)*(m:ℝ) ≤ 4*((m/w:ℕ):ℝ)*(w:ℝ) := by
    exact_mod_cast hnat
  linarith

/-- One scale suffices for the new, much shorter shift-5 to shift-4
overlap. This is an exact uniform bound, not a finite-row sample. -/
theorem mean_gap_384_400 (m : ℕ) (hm : 400 ≤ m) :
    3*(m:ℝ)/800 < referenceMean m 384 - referenceMean m 400 := by
  obtain ⟨i,hi,hwle,hwlt⟩ := scale400 m hm
  let w : ℕ := 2^i
  have hw : 0 < w := by dsimp [w]; positivity
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hwle' : 400*(w:ℝ) ≤ (m:ℝ) := by exact_mod_cast hwle
  have hwlt' : (m:ℝ) < 800*(w:ℝ) := by exact_mod_cast hwlt
  have hweight := floor_weight_strong m w hw hwle
  have hx : 0 ≤ 384*(w:ℝ)/(m:ℝ) := by positivity
  have hxy : 384*(w:ℝ)/(m:ℝ) ≤ 400*(w:ℝ)/(m:ℝ) := by
    apply div_le_div_of_nonneg_right _ hm0.le
    linarith
  have hy : 400*(w:ℝ)/(m:ℝ) ≤ 1 := (div_le_one hm0).2 hwle'
  have hd := logistic_gap_eighth hx hxy hy
  have hd' : 2*(w:ℝ)/(m:ℝ) ≤
      logistic (384*(w:ℝ)/(m:ℝ)) - logistic (400*(w:ℝ)/(m:ℝ)) := by
    convert hd using 1 <;> ring
  have hsingle : 3*(m:ℝ)/800 < meanTerm m i 384 - meanTerm m i 400 := by
    change 3*(m:ℝ)/800 <
      2*((m/w:ℕ):ℝ)*(w:ℝ)*logistic (384*(w:ℝ)/(m:ℝ)) -
      2*((m/w:ℕ):ℝ)*(w:ℝ)*logistic (400*(w:ℝ)/(m:ℝ))
    rw [← mul_sub]
    calc
      _ < 3*(w:ℝ) := by linarith only [hwlt']
      _ = (3*(m:ℝ)/2)*(2*(w:ℝ)/(m:ℝ)) := by
        field_simp [hm0.ne'] <;> ring
      _ ≤ (2*((m/w:ℕ):ℝ)*(w:ℝ))*(2*(w:ℝ)/(m:ℝ)) :=
        mul_le_mul_of_nonneg_right hweight (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)
  unfold referenceMean
  rw [← Finset.sum_sub_distrib]
  exact hsingle.trans_le (Finset.single_le_sum
    (fun j _ => sub_nonneg.mpr (meanTerm_antitone m j
      (by norm_num : (384:ℝ) ≤ 400))) hi)

/-- Strict overlap with slack 7m/9600. -/
theorem outer_join (m : ℕ) (hm : 400 ≤ m) :
    saddle m 4 400 + 7*(m:ℝ)/9600 < saddle m 5 384 := by
  unfold saddle
  linarith only [mean_gap_384_400 m hm]

theorem inner_join (m : ℕ) :
    saddle m 4 128 = saddle m 5 128 + (m:ℝ)/128 := by
  unfold saddle
  ring

theorem shift_four_covers (m : ℕ) (hm : 3200 ≤ m) (k : ℝ)
    (hlo : saddle m 5 384 ≤ k) (hhi : k ≤ saddle m 4 128) :
    ∃ N ∈ Set.Icc (128:ℝ) 400, saddle m 4 N = k := by
  have hout := outer_join m (by omega)
  have hm0 : 0 ≤ (m:ℝ) := by positivity
  have hl : saddle m 4 400 ≤ k := by linarith
  exact intermediate_value_Icc' (by norm_num : (128:ℝ) ≤ 400)
    (continuous_saddle m 4 128 400 (by norm_num)) ⟨hl,hhi⟩

/-- A count-to-tilt equality independent of any truncation or quadrature. -/
theorem exp_neg_pow (x : ℝ) (n : ℕ) :
    Real.exp (-x)^n = Real.exp (-(x*(n:ℝ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← Real.exp_add]
    congr 1
    push_cast
    ring

theorem p_exp_neg (x : ℝ) :
    OuterEndpoints.p (Real.exp (-x)) = logistic x := by
  unfold OuterEndpoints.p logistic
  rw [Real.exp_neg]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : 1+Real.exp x ≠ 0 := by positivity
  have h2 : 1+(Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp [he,h1,h2] <;> ring

theorem meanL_at_count (m : ℕ) (N : ℝ) :
    OuterEndpoints.meanL m (N/(m:ℝ)) = referenceMean m N := by
  unfold OuterEndpoints.meanL OuterEndpoints.mean referenceMean
  apply Finset.sum_congr rfl
  intro i _
  unfold OuterEndpoints.term meanTerm
  rw [exp_neg_pow, p_exp_neg]
  have he : N/(m:ℝ)*((2^i:ℕ):ℝ) = N*((2^i:ℕ):ℝ)/(m:ℝ) := by ring
  rw [he]

theorem old_endpoint_eq (m : ℕ) (hm : 0 < m) (N : ℝ) (hN : 0 < N) :
    OuterEndpoints.smallShift m (N/(m:ℝ)) = saddle m 5 N := by
  unfold OuterEndpoints.smallShift saddle
  rw [meanL_at_count]
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp [hm0,hN.ne'] <;> ring

/-- Exactly the same finite reference sum used by the central chain. -/
theorem central_reference_eq (m : ℕ) (N : ℝ) :
    CentralIntervalChain.fineMean m (Nat.log 2 m+1) (Real.exp (-(N/(m:ℝ)))) =
      referenceMean m N := by
  change OuterEndpoints.meanL m (N/(m:ℝ)) = referenceMean m N
  exact meanL_at_count m N

/-- The new small-tilt route and the old outer route cover every
integer from 30 to the new inner endpoint. No analytic conclusions
are assumed here; Admissible is solely the old domain predicate. -/
theorem outer_or_shift_four (m : ℕ) (hm : 8192 ≤ m) (k : ℕ)
    (hk : 30 ≤ k) (hhi : (k:ℝ) ≤ saddle m 4 128) :
    OuterEndpoints.Admissible m (k:ℝ) ∨
      ∃ N ∈ Set.Icc (128:ℝ) 400, N/(m:ℝ) ≤ 1/8 ∧ saddle m 4 N = (k:ℝ) := by
  by_cases h : (k:ℝ) ≤ saddle m 5 384
  · left
    apply OuterEndpoints.outer_integer_coverage m hm k hk
    rw [old_endpoint_eq m (by omega) 384 (by norm_num)]
    exact h
  · right
    obtain ⟨N,hN,he⟩ := shift_four_covers m (by omega) (k:ℝ)
      (le_of_not_ge h) hhi
    have hmR : (8192:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have hm0 : 0 < (m:ℝ) := by linarith
    have hN' : N ≤ 400 := hN.2
    exact ⟨N,hN,(div_le_iff₀ hm0).2 (by linarith),he⟩

/-- The exact finite reference mean in the central lower boundary is
identical to the mean used in the outer theorem. The shift-4 endpoint
extends strictly beyond the shift-5 central boundary. -/
theorem central_join (m : ℕ) (hm : 0 < m) :
    CentralIntervalChain.fineMean m (Nat.log 2 m+1)
      (Real.exp (-(128/(m:ℝ)))) - 5*(m:ℝ)/128 < saddle m 4 128 := by
  rw [central_reference_eq, inner_join]
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold saddle
  linarith

/-- Exact endpoint partition from k=1 through the center and beyond.
Central certificate coverage still has to be instantiated separately. -/
theorem integer_partition (m : ℕ) (hm : 8192 ≤ m) (k : ℕ) :
    k ≤ 29 ∨ OuterEndpoints.Admissible m (k:ℝ) ∨
      (∃ N ∈ Set.Icc (128:ℝ) 400, N/(m:ℝ) ≤ 1/8 ∧
        saddle m 4 N = (k:ℝ)) ∨
      CentralIntervalChain.fineMean m (Nat.log 2 m+1)
        (Real.exp (-(128/(m:ℝ)))) - 5*(m:ℝ)/128 ≤ (k:ℝ) := by
  by_cases hk : k ≤ 29
  · exact Or.inl hk
  · right
    by_cases h : (k:ℝ) ≤ saddle m 4 128
    · rcases outer_or_shift_four m hm k (by omega) h with ho | hs
      · exact Or.inl ho
      · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ((central_join m (by omega)).le.trans (le_of_not_ge h)))

/-- Stronger rational exponential bound for the moderate join at m=2048. -/
theorem exp_eighth_upper_strong : Real.exp (-(1/8:ℝ)) ≤ 13824/15625 := by
  have ht : (25/24:ℝ) ≤ Real.exp (1/24) := by
    linarith only [Real.add_one_le_exp (1/24:ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (25/24:ℝ)) ht 3
  have he : Real.exp (1/24:ℝ)^3 = Real.exp (1/8:ℝ) := by
    simpa using exp_neg_pow (-(1/24:ℝ)) 3
  rw [he] at hp
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  norm_num at hp ⊢
  linarith only [hp]

/-- The moderate endpoint at z=8/9 overlaps the shift-4 endpoint at
lambda=1/8 already for every row m>=2048. This removes a geometric
obstacle to lowering the analytic row cutoff; it is not the analytic
moderate-tilt proof. -/
theorem moderate_shift_four_join (m : ℕ) (hm : 2048 ≤ m) :
    OuterEndpoints.meanL m (1/8) - 32 ≤ OuterEndpoints.moderateShift m (8/9) := by
  have hmR : (2048:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hz : Real.exp (-(1/8:ℝ)) ≤ 8/9 :=
    exp_eighth_upper_strong.trans (by norm_num)
  have hg := OuterEndpoints.mean_gap m (Real.exp_pos _).le hz
    (by norm_num : (8/9:ℝ) ≤ 1)
  have hs := mul_le_mul_of_nonneg_left
    (show (8/9:ℝ)-13824/15625 ≤ 8/9-Real.exp (-(1/8:ℝ)) by
      linarith only [exp_eighth_upper_strong])
    (show 0 ≤ (m:ℝ)/2 by positivity)
  unfold OuterEndpoints.meanL OuterEndpoints.moderateShift
  norm_num
  nlinarith only [hg, hs, hmR]

end Swarm.BBFM7.ShiftFourCoverage

#print axioms Swarm.BBFM7.ShiftFourCoverage.mean_gap_384_400
#print axioms Swarm.BBFM7.ShiftFourCoverage.integer_partition
#print axioms Swarm.BBFM7.ShiftFourCoverage.moderate_shift_four_join
