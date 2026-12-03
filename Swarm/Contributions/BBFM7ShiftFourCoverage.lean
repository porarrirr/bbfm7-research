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
  have hreal : (3:ℝ)*(m:ℝ) ≤ 4*(((m/w)*w:ℕ):ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul] at hreal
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
        field_simp [hm0.ne']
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
  field_simp [hm0,hN.ne']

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
    convert exp_neg_pow (-(1/24:ℝ)) 3 using 1 <;> norm_num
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

/-- With the improved direct edge through 99, the large-tilt interval
may begin at effective count 49, for every m>=2048. -/
theorem edge_join_49 (m : ℕ) (hm : 2048 ≤ m) :
    OuterEndpoints.largeShift m (49/(m:ℝ)) ≤ 100 := by
  have hmR : (2048:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  let z : ℝ := 49/(m:ℝ)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzu : z ≤ 49/2048 := by
    dsimp [z]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmR
  have hz1 : z < 1 := by linarith
  have hprod : (m:ℝ)*z = 49 := by
    dsimp [z]
    field_simp [hm0.ne']
  have hu := OuterEndpoints.mean_upper m z hz hz1
  have hcap : 2*(m:ℝ)*z/(1-z) ≤ 101 := by
    apply (div_le_iff₀ (sub_pos.mpr hz1)).2
    linarith only [hprod,hzu]
  change OuterEndpoints.mean m z-1 ≤ 100
  linarith only [hu,hcap]

private lemma continuous_mean_interval (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (OuterEndpoints.mean m) (Set.Icc a b) := by
  unfold OuterEndpoints.mean OuterEndpoints.term OuterEndpoints.p
  apply continuousOn_finsetSum
  intro i _
  have hf : Continuous (fun z : ℝ => z^(2^i:ℕ)) := continuous_id.pow _
  apply continuousOn_const.mul
  apply hf.continuousOn.div (continuous_const.add hf).continuousOn
  intro z hz
  have hz0 := ha.trans hz.1
  exact ne_of_gt (by nlinarith [pow_nonneg hz0 (2^i:ℕ)] :
    0 < 1+z^(2^i:ℕ))

private lemma continuous_large (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (OuterEndpoints.largeShift m) (Set.Icc a b) :=
  (continuous_mean_interval m a b ha).sub continuousOn_const

private lemma continuous_moderate (m : ℕ) :
    ContinuousOn (OuterEndpoints.moderateShift m) (Set.Icc (1/3:ℝ) (8/9)) := by
  unfold OuterEndpoints.moderateShift
  apply (continuous_mean_interval m _ _ (by norm_num)).sub
  exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
    (fun z hz => ne_of_gt (sub_pos.mpr (hz.2.trans_lt (by norm_num : (8 / 9 : ℝ) < 1))))

theorem saddle_at_eighth (m : ℕ) (hm : 0 < m) (c : ℝ) :
    saddle m c ((m:ℝ)/8) = OuterEndpoints.meanL m (1/8) - 8*c := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have harg : ((m:ℝ)/8)/(m:ℝ) = 1/8 := by field_simp [hm0]
  have hshift : c*(m:ℝ)/((m:ℝ)/8) = 8*c := by
    field_simp [hm0]
  unfold saddle
  rw [← meanL_at_count, harg, hshift]

/-- Low-row analytic domains, deliberately separate from the previously
verified high-row predicate. A constructor certifies parameter membership
only, not any Fourier estimate. -/
inductive LowerAdmissible (m : ℕ) : ℝ → Prop
  | large (z : ℝ) (hz : 0 < z) (hzu : z ≤ 1/3) (hN : 49 ≤ (m:ℝ)*z) :
      LowerAdmissible m (OuterEndpoints.largeShift m z)
  | moderate (z : ℝ) (hz : 1/3 ≤ z) (hzu : z ≤ 8/9) :
      LowerAdmissible m (OuterEndpoints.moderateShift m z)
  | shiftFive (N : ℝ) (hl : 384 ≤ N) (hu : N ≤ (m:ℝ)/8) :
      LowerAdmissible m (saddle m 5 N)
  | shiftFour (N : ℝ) (hl : 128 ≤ N) (hu : N ≤ 400) (hmN : N ≤ (m:ℝ)/8) :
      LowerAdmissible m (saddle m 4 N)

private def LowCovers (m : ℕ) (u : ℝ) : Prop :=
  ∀ k : ℝ, 100 ≤ k → k ≤ u → LowerAdmissible m k

private lemma extend_inc (m : ℕ) (f : ℝ → ℝ) (a b u : ℝ)
    (hab : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hcov : LowCovers m u) (ha : f a ≤ u)
    (hf : ∀ t ∈ Set.Icc a b, LowerAdmissible m (f t)) :
    LowCovers m (f b) := by
  intro k hk hkb
  by_cases hku : k ≤ u
  · exact hcov k hk hku
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc
      ⟨ha.trans (le_of_not_ge hku),hkb⟩
    rw [← he]
    exact hf t ht

private lemma extend_dec (m : ℕ) (f : ℝ → ℝ) (a b u : ℝ)
    (hab : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hcov : LowCovers m u) (hb : f b ≤ u)
    (hf : ∀ t ∈ Set.Icc a b, LowerAdmissible m (f t)) :
    LowCovers m (f a) := by
  intro k hk hka
  by_cases hku : k ≤ u
  · exact hcov k hk hku
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hc
      ⟨hb.trans (le_of_not_ge hku),hka⟩
    rw [← he]
    exact hf t ht

private lemma low_large_covers (m : ℕ) (hm : 2048 ≤ m) :
    LowCovers m (OuterEndpoints.largeShift m (1/3)) := by
  have hmR : (2048:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have ha : 49/(m:ℝ) ≤ 1/3 := (div_le_iff₀ hm0).2 (by linarith)
  intro k hk hkb
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc ha
    (continuous_large m _ _ (by positivity))
    ⟨(edge_join_49 m hm).trans hk,hkb⟩
  have hn : (49:ℝ) ≤ (m:ℝ)*z := by
    have hh := (div_le_iff₀ hm0).mp hz.1
    simpa only [mul_comm] using hh
  rw [← he]
  exact LowerAdmissible.large z ((by positivity : 0 < 49/(m:ℝ)).trans_le hz.1) hz.2 hn

private lemma low_moderate_covers (m : ℕ) (hm : 2048 ≤ m) :
    LowCovers m (OuterEndpoints.moderateShift m (8/9)) := by
  apply extend_inc m (OuterEndpoints.moderateShift m) (1/3) (8/9) _
    (by norm_num) (continuous_moderate m) (low_large_covers m hm)
  · unfold OuterEndpoints.moderateShift OuterEndpoints.largeShift
    norm_num
    linarith
  · intro z hz
    exact LowerAdmissible.moderate z hz.1 hz.2

/-- Complete geometric low-row chain. The m<3200 case goes directly
from moderate to shift four at N=m/8; the other case uses shift five
before the new overlap. No monotonicity assumption on shifted maps. -/
theorem lower_outer_covers (m : ℕ) (hm : 2048 ≤ m) (k : ℝ)
    (hk : 100 ≤ k) (hhi : k ≤ saddle m 4 128) :
    LowerAdmissible m k := by
  have hmR : (2048:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < m := by omega
  have hmod := low_moderate_covers m hm
  have hstart4 : saddle m 4 ((m:ℝ)/8) ≤ OuterEndpoints.moderateShift m (8/9) := by
    rw [saddle_at_eighth m hm0]
    norm_num
    linarith only [moderate_shift_four_join m hm]
  have hcov : LowCovers m (saddle m 4 128) := by
    by_cases hrow : m ≤ 3200
    · have hr : (m:ℝ) ≤ 3200 := by exact_mod_cast hrow
      apply extend_dec m (saddle m 4) 128 ((m:ℝ)/8) _ (by linarith)
        (continuous_saddle m 4 _ _ (by norm_num)) hmod hstart4
      intro N hN
      exact LowerAdmissible.shiftFour N hN.1 (hN.2.trans (by linarith)) hN.2
    · have hr : (3200:ℝ) ≤ (m:ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hrow))
      have hstart5 : saddle m 5 ((m:ℝ)/8) ≤ OuterEndpoints.moderateShift m (8/9) := by
        rw [saddle_at_eighth m hm0 5]
        rw [saddle_at_eighth m hm0 4] at hstart4
        linarith only [hstart4]
      have h5 : LowCovers m (saddle m 5 384) := by
        apply extend_dec m (saddle m 5) 384 ((m:ℝ)/8) _ (by linarith)
          (continuous_saddle m 5 _ _ (by norm_num)) hmod hstart5
        intro N hN
        exact LowerAdmissible.shiftFive N hN.1 hN.2
      have hj : saddle m 4 400 ≤ saddle m 5 384 := by
        have hh := outer_join m (by omega)
        linarith only [hh,hmR]
      apply extend_dec m (saddle m 4) 128 400 _ (by norm_num)
        (continuous_saddle m 4 _ _ (by norm_num)) h5 hj
      intro N hN
      exact LowerAdmissible.shiftFour N hN.1 hN.2 (hN.2.trans (by linarith))
  exact hcov k hk hhi

theorem lower_integer_partition (m : ℕ) (hm : 2048 ≤ m) (k : ℕ) :
    k ≤ 99 ∨ LowerAdmissible m (k:ℝ) ∨
      CentralIntervalChain.fineMean m (Nat.log 2 m+1)
        (Real.exp (-(128/(m:ℝ)))) - 5*(m:ℝ)/128 ≤ (k:ℝ) := by
  by_cases hk : k ≤ 99
  · exact Or.inl hk
  · right
    by_cases h : (k:ℝ) ≤ saddle m 4 128
    · left
      exact lower_outer_covers m hm (k:ℝ)
        (by exact_mod_cast (show 100 ≤ k by omega)) h
    · right
      exact (central_join m (by omega)).le.trans (le_of_not_ge h)


end Swarm.BBFM7.ShiftFourCoverage

#print axioms Swarm.BBFM7.ShiftFourCoverage.mean_gap_384_400
#print axioms Swarm.BBFM7.ShiftFourCoverage.integer_partition
#print axioms Swarm.BBFM7.ShiftFourCoverage.moderate_shift_four_join

#print axioms Swarm.BBFM7.ShiftFourCoverage.lower_integer_partition
