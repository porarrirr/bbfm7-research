import Swarm.Contributions.BBFM7ShiftFourCoverage
import Swarm.Contributions.BBFM7UnboundedShiftFour

/-!
Three-domain coverage for all rows >=2048. In the new small-tilt
domain the effective count has no artificial upper limit of 400.
This removes shift-five, aggregate and unshifted-small branches from
the geometric partition, NOT the remaining three curvature proofs.

The source-specific normalized lag bound and volume bound are used
to remove upper endpoints from the moderate/large certificates.
-/

open scoped BigOperators
namespace Swarm.BBFM7.ThreeDomainCoverage
open ExactSaddleOverlap ShiftFourCoverage

private lemma mean_cont (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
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

private lemma large_cont (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (OuterEndpoints.largeShift m) (Set.Icc a b) :=
  (mean_cont m a b ha).sub continuousOn_const

private lemma moderate_cont (m : ℕ) :
    ContinuousOn (OuterEndpoints.moderateShift m) (Set.Icc (1/3:ℝ) (8/9)) := by
  unfold OuterEndpoints.moderateShift
  apply (mean_cont m _ _ (by norm_num)).sub
  exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
    (fun z hz => ne_of_gt (sub_pos.mpr (hz.2.trans_lt (by norm_num : (8 / 9 : ℝ) < 1))))

/-- Every admissible real point is covered by one of exactly three
original-source saddle domains. No analytic hypotheses enter. -/
theorem three_outer_covers (m : ℕ) (hm : 2048 ≤ m) (k : ℝ)
    (hk : 100 ≤ k) (hhi : k ≤ saddle m 4 128) :
    (∃ z : ℝ, 0 < z ∧ z ≤ 1/3 ∧ 49 ≤ (m:ℝ)*z ∧
      OuterEndpoints.largeShift m z = k) ∨
    (∃ z : ℝ, 1/3 ≤ z ∧ z ≤ 8/9 ∧ OuterEndpoints.moderateShift m z = k) ∨
    (∃ N : ℝ, 128 ≤ N ∧ N ≤ (m:ℝ)/8 ∧ saddle m 4 N = k) := by
  have hmR : (2048:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  by_cases hL : k ≤ OuterEndpoints.largeShift m (1/3)
  · left
    have ha : 49/(m:ℝ) ≤ 1/3 := (div_le_iff₀ hm0).2 (by linarith)
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc ha
      (large_cont m _ _ (by positivity))
      ⟨(edge_join_49 m hm).trans hk,hL⟩
    have hn : (49:ℝ) ≤ (m:ℝ)*z := by
      have hh := (div_le_iff₀ hm0).mp hz.1
      simpa only [mul_comm] using hh
    exact ⟨z,((by positivity : 0 < 49/(m:ℝ)).trans_le hz.1),hz.2,hn,he⟩
  · right
    by_cases hM : k ≤ OuterEndpoints.moderateShift m (8/9)
    · left
      have hj : OuterEndpoints.moderateShift m (1/3) ≤
          OuterEndpoints.largeShift m (1/3) := by
        unfold OuterEndpoints.moderateShift OuterEndpoints.largeShift
        norm_num
        linarith
      obtain ⟨z,hz,he⟩ := intermediate_value_Icc
        (by norm_num : (1/3:ℝ) ≤ 8/9) (moderate_cont m)
        ⟨hj.trans (le_of_not_ge hL),hM⟩
      exact ⟨z,hz.1,hz.2,he⟩
    · right
      have hstart : saddle m 4 ((m:ℝ)/8) ≤ OuterEndpoints.moderateShift m (8/9) := by
        rw [saddle_at_eighth m (by omega)]
        norm_num
        linarith only [moderate_shift_four_join m hm]
      obtain ⟨N,hN,he⟩ := intermediate_value_Icc'
        (show (128:ℝ) ≤ (m:ℝ)/8 by linarith)
        (continuous_saddle m 4 128 ((m:ℝ)/8) (by norm_num))
        ⟨hstart.trans (le_of_not_ge hM),hhi⟩
      exact ⟨N,hN.1,hN.2,he⟩

/-- Direct integer partition with no shift-five or separate shoulder. -/
theorem integer_partition (m : ℕ) (hm : 2048 ≤ m) (k : ℕ) :
    k ≤ 99 ∨
    (∃ z : ℝ, 0 < z ∧ z ≤ 1/3 ∧ 49 ≤ (m:ℝ)*z ∧
      OuterEndpoints.largeShift m z = (k:ℝ)) ∨
    (∃ z : ℝ, 1/3 ≤ z ∧ z ≤ 8/9 ∧ OuterEndpoints.moderateShift m z = (k:ℝ)) ∨
    (∃ N : ℝ, 128 ≤ N ∧ N ≤ (m:ℝ)/8 ∧ saddle m 4 N = (k:ℝ)) ∨
    CentralIntervalChain.fineMean m (Nat.log 2 m+1)
      (Real.exp (-(128/(m:ℝ)))) - 5*(m:ℝ)/128 ≤ (k:ℝ) := by
  by_cases hk : k ≤ 99
  · exact Or.inl hk
  · right
    by_cases h : (k:ℝ) ≤ saddle m 4 128
    · rcases three_outer_covers m hm (k:ℝ)
        (by exact_mod_cast (show 100 ≤ k by omega)) h with hL | hM | hS
      · exact Or.inl hL
      · exact Or.inr (Or.inl hM)
      · exact Or.inr (Or.inr (Or.inl hS))
    · exact Or.inr (Or.inr (Or.inr
        ((central_join m (by omega)).le.trans (le_of_not_ge h))))

/-- Uniform exponential payment for polynomial growth of order at most 2.
This avoids replacing a finite upper endpoint by a fictitious infinite
volume in the high frequency tail. -/
theorem squared_volume_le (x n c : ℝ) (hn : 0 < n)
    (hx : n ≤ x) (hc : 2 ≤ c*n) :
    (x/n)^2 * Real.exp (-c*x) ≤ Real.exp (-c*n) := by
  have hx0 : 0 ≤ x := hn.le.trans hx
  have hr : x/n ≤ Real.exp ((x-n)/n) := by
    have he := Real.add_one_le_exp ((x-n)/n)
    have heq : x/n = (x-n)/n+1 := by field_simp [hn.ne']; ring
    linarith only [he,heq]
  have hcn : 2/n ≤ c := (div_le_iff₀ hn).2 (by linarith only [hc])
  have harg : (x-n)/n+(x-n)/n ≤ c*(x-n) := by
    calc
      _ = (2/n)*(x-n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcn (sub_nonneg.mpr hx)
  have hsq := pow_le_pow_left₀ (div_nonneg hx0 hn.le) hr 2
  have h : (x/n)^2 ≤ Real.exp (c*(x-n)) := by
    calc
      _ ≤ (Real.exp ((x-n)/n))^2 := hsq
      _ = Real.exp ((x-n)/n+(x-n)/n) := by rw [pow_two,Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr harg
  calc
    _ ≤ Real.exp (c*(x-n)) * Real.exp (-c*x) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem cubic_sqrt_volume_le (x n c : ℝ) (hn : 0 < n)
    (hx : n ≤ x) (hc : 2 ≤ c*n) :
    x*Real.sqrt x*Real.exp (-c*x) ≤
      n*Real.sqrt n*Real.exp (-c*n) := by
  have hx0 : 0 ≤ x := hn.le.trans hx
  have hr : 1 ≤ x/n := (le_div_iff₀ hn).2 (by simpa using hx)
  have hr0 : 0 ≤ x/n := div_nonneg hx0 hn.le
  have hprod : x ≤ ((x/n)*Real.sqrt n)^2 := by
    calc
      x ≤ x*(x/n) := by simpa using mul_le_mul_of_nonneg_left hr hx0
      _ = _ := by rw [mul_pow, Real.sq_sqrt hn.le]; field_simp [hn.ne']
  have hs := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_sq (mul_nonneg hr0 (Real.sqrt_nonneg n))] at hs
  have hb : x*Real.sqrt x ≤ n*Real.sqrt n*(x/n)^2 := by
    calc
      _ ≤ x*((x/n)*Real.sqrt n) := mul_le_mul_of_nonneg_left hs hx0
      _ = _ := by field_simp [hn.ne']
  calc
    _ ≤ (n*Real.sqrt n*(x/n)^2)*Real.exp (-c*x) :=
      mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = n*Real.sqrt n*((x/n)^2*Real.exp (-c*x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (squared_volume_le x n c hn hx hc)
      (by positivity)

end Swarm.BBFM7.ThreeDomainCoverage

namespace Swarm.BBFM7.SourcePathKernel
open JointMoments SmallTilt AllTiltDisplacement UnboundedShiftFour

/-- One formula covers the moderate count m (r=1), large count mz
(r=z) and small count m*lambda (r=lambda), under the actual lag law.
The uniform moment and the floor capacity concern exactly the same
pathExpect. No independence or artificial upper count is required. -/
theorem actual_normalized_lag_by_scale (i m b : ℕ) (z r N0 : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) (hr : 0 < r)
    (hN0 : 0 < N0) (hN : N0 ≤ (m:ℝ)*r) :
    Real.sqrt (pathExpect i m m b z
      (fun l => (prob (levelTilt i z)*(l:ℝ))^2)) /
      Real.sqrt ((m:ℝ)*r) ≤
    min ((7/4:ℝ)/Real.sqrt N0)
      (Real.sqrt ((prob (levelTilt i z)/((2:ℝ)^i*r))*(7/4))) := by
  let p := prob (levelTilt i z)
  let t := (2:ℝ)^i*r
  let Q := Real.sqrt (pathExpect i m m b z (fun l => (p*(l:ℝ))^2))
  change Q/Real.sqrt ((m:ℝ)*r) ≤
    min ((7/4:ℝ)/Real.sqrt N0) (Real.sqrt ((p/t)*(7/4)))
  have hp : 0 ≤ p := prob_nonneg _ (tilt_all i z hz hhi).1.le
  have ht : 0 < t := by dsimp [t]; positivity
  have hrow : (levelRow i m:ℝ)*(2:ℝ)^i ≤ (m:ℝ) := by
    exact_mod_cast level_capacity i m
  have hrow' : (levelRow i m:ℝ) ≤ (m:ℝ)*r/t := by
    apply (le_div_iff₀ ht).2
    calc
      _ = ((levelRow i m:ℝ)*(2:ℝ)^i)*r := by dsimp [t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrow hr.le
  have hcap : Q ≤ (p/t)*((m:ℝ)*r) := by
    calc
      Q ≤ p*(levelRow i m:ℝ) := literal_scaled_capacity i m b z hz hhi
      _ ≤ p*((m:ℝ)*r/t) := mul_le_mul_of_nonneg_left hrow' hp
      _ = _ := by ring
  have hmoment : Q ≤ (7/4:ℝ) := by
    have h := Real.sqrt_le_sqrt (actual_scaled_lag_moments i m b z hz hhi).2
    have h3 := Real.sqrt_le_sqrt (show (3:ℝ) ≤ (7/4)^2 by norm_num)
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 7/4)] at h3
    exact h.trans h3
  exact normalized_two_caps Q (p/t) (7/4) ((m:ℝ)*r) N0
    (Real.sqrt_nonneg _) (div_nonneg hp ht.le) (by norm_num) hN0 hN hcap hmoment

end Swarm.BBFM7.SourcePathKernel

#print axioms Swarm.BBFM7.ThreeDomainCoverage.integer_partition
#print axioms Swarm.BBFM7.ThreeDomainCoverage.cubic_sqrt_volume_le
#print axioms Swarm.BBFM7.SourcePathKernel.actual_normalized_lag_by_scale
