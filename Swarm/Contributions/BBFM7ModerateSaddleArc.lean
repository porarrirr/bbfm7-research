import Mathlib.Analysis.Real.Pi.Bounds
import Swarm.Contributions.BBFM7ActualMixtureError
import Swarm.Contributions.BBFM7OuterEndpoints
import Swarm.Contributions.BBFM7SingleGeometricLedger

/-!
Exact seams from the three-domain integer partition to the literal
moderate signed Fourier problem. The quantitative saddle secant and
strict arc reserve do not assume the moment evaluator or curvature
integral is sound. This module does not claim signed-integral positivity.
-/
open Polynomial Finset BinaryResearch MeasureTheory
open scoped BigOperators Interval
namespace Swarm.BBFM7.ModerateSaddleArc
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open SingleGeometricLedger

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

/-- The reference mean in the partition is exactly the reference mean
of the original finite-depth bit list, including its floor capacities. -/
theorem mean_eq_actual_refMean (m : ℕ) (z : ℝ) :
    OuterEndpoints.mean m z = refMean (Nat.log 2 m+1) m z := by
  unfold OuterEndpoints.mean refMean
  apply Finset.sum_congr rfl
  intro i _
  simp only [OuterEndpoints.term, OuterEndpoints.p, probability,
    levelRow_div, levelTilt_pow, Nat.cast_pow, Nat.cast_ofNat]

theorem moderateShift_eq_refMean (m : ℕ) (z : ℝ) :
    OuterEndpoints.moderateShift m z =
      refMean (Nat.log 2 m+1) m z - 4/(1-z) := by
  unfold OuterEndpoints.moderateShift
  rw [mean_eq_actual_refMean]

/-- The orientation on the left is exactly integer_partition's branch. -/
theorem partition_saddle_iff (m k : ℕ) (z : ℝ) :
    OuterEndpoints.moderateShift m z = (k:ℝ) ↔
      (k:ℝ) = refMean (Nat.log 2 m+1) m z - 4/(1-z) := by
  rw [moderateShift_eq_refMean]
  exact eq_comm

theorem depth_exhaust (m : ℕ) : m < 2^(Nat.log 2 m+1) :=
  Nat.lt_pow_succ_log_self (by norm_num) m

theorem depth_at_least_nine (m : ℕ) (hm : 2048 ≤ m) :
    9 ≤ Nat.log 2 m+1 := by
  by_cases h : 9 ≤ Nat.log 2 m+1
  · exact h
  · have hd : Nat.log 2 m+1 ≤ 8 := by omega
    have hp : (2:ℕ)^(Nat.log 2 m+1) ≤ 2^8 :=
      Nat.pow_le_pow_right (by decide) hd
    have he := depth_exhaust m
    omega

/-- Literal centered bit mean, on every supported lag path. -/
theorem actual_centered_shift (m k : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hk : OuterEndpoints.moderateShift m z = (k:ℝ))
    (hl : CapOK (Nat.log 2 m+1) m l) :
    bitsMean (actualBits (Nat.log 2 m+1) m z l) - (k:ℝ) =
      4/(1-z) - meanLoss (Nat.log 2 m+1) z l := by
  rw [actual_mean _ _ _ _ hl, (partition_saddle_iff m k z).mp hk]
  ring

lemma shift_mono {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) :
    4/(1-x) ≤ 4/(1-y) := by
  apply (div_le_div_iff₀ (show 0 < 1-x by linarith)
    (show 0 < 1-y by linarith)).2
  linarith

theorem shift_bounds (z : ℝ) (hz0 : 1/3 ≤ z) (hz1 : z ≤ 8/9) :
    (6:ℝ) ≤ 4/(1-z) ∧ 4/(1-z) ≤ 36 := by
  have hden : 0 < 1-z := by linarith
  exact ⟨(le_div_iff₀ hden).2 (by linarith),
    (div_le_iff₀ hden).2 (by linarith)⟩

/-- A secant bound for the rational saddle subtraction, no derivative
or moving cell boundary is needed. -/
lemma shift_cost_gap (x y : ℝ) (hxy : x ≤ y) (hy : y ≤ 8/9) :
    4/(1-y)-4/(1-x) ≤ 324*(y-x) := by
  have hx' : 0 < 1-x := by linarith
  have hy' : 0 < 1-y := by linarith
  have hx9 : (1/9:ℝ) ≤ 1-x := by linarith
  have hy9 : (1/9:ℝ) ≤ 1-y := by linarith
  have hden : (1/9:ℝ)*(1/9) ≤ (1-x)*(1-y) :=
    mul_le_mul hx9 hy9 (by norm_num) hx'.le
  have he : 4/(1-y)-4/(1-x) = 4*(y-x)/((1-x)*(1-y)) := by
    field_simp [hx'.ne',hy'.ne']
    ring
  rw [he]
  apply (div_le_iff₀ (mul_pos hx' hy')).2
  have hmul := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ 324*(y-x) by linarith)
  nlinarith only [hmul]

/-- The actual moderate saddle is quantitatively increasing on the
whole closed tilt range, not merely continuous. -/
theorem moderateShift_secant (m : ℕ) (hm : 2048 ≤ m)
    (x y : ℝ) (hx : 1/3 ≤ x) (hxy : x ≤ y) (hy : y ≤ 8/9) :
    (700:ℝ)*(y-x) ≤
      OuterEndpoints.moderateShift m y - OuterEndpoints.moderateShift m x := by
  have hmean := OuterEndpoints.mean_gap m (show 0 ≤ x by linarith)
    hxy (show y ≤ 1 by linarith)
  have hcost := shift_cost_gap x y hxy hy
  have hmR : (2048:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hscale := mul_le_mul_of_nonneg_right
    (show (1024:ℝ) ≤ (m:ℝ)/2 by linarith) (sub_nonneg.mpr hxy)
  unfold OuterEndpoints.moderateShift
  nlinarith only [hmean,hcost,hscale]

theorem moderateShift_strictMonoOn (m : ℕ) (hm : 2048 ≤ m) :
    StrictMonoOn (OuterEndpoints.moderateShift m) (Set.Icc (1/3:ℝ) (8/9)) := by
  intro x hx y hy hxy
  have h := moderateShift_secant m hm x y hx.1 hxy.le hy.2
  linarith

/-- The moderate branch never accidentally contains a nonpositive
integer coefficient index. -/
theorem moderateShift_lower (m : ℕ) (z : ℝ)
    (hz0 : 1/3 ≤ z) (hz1 : z ≤ 8/9) :
    (m:ℝ)/2-36 ≤ OuterEndpoints.moderateShift m z := by
  have hp : (1/4:ℝ) ≤ OuterEndpoints.p z := by
    unfold OuterEndpoints.p
    apply (le_div_iff₀ (show 0 < 1+z by linarith)).2
    linarith
  have hroot : (m:ℝ)/2 ≤ OuterEndpoints.term m 0 z := by
    simp only [OuterEndpoints.term, pow_zero, Nat.div_one, Nat.cast_one,
      pow_one, mul_one]
    have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*(m:ℝ) by positivity)
    linarith only [hh]
  have hsum : OuterEndpoints.term m 0 z ≤ OuterEndpoints.mean m z := by
    unfold OuterEndpoints.mean
    have hz : 0 ≤ z := by linarith
    have hnn : ∀ i ∈ Finset.range (Nat.log 2 m+1),
        0 ≤ OuterEndpoints.term m i z := by
      intro i _
      unfold OuterEndpoints.term OuterEndpoints.p
      positivity
    exact Finset.single_le_sum (f := fun i => OuterEndpoints.term m i z) hnn
      (Finset.mem_range.mpr (Nat.succ_pos _))
  have hs := (shift_bounds z hz0 hz1).2
  unfold OuterEndpoints.moderateShift
  linarith only [hroot,hsum,hs]

theorem moderate_index_lower (m k : ℕ) (hm : 2048 ≤ m) (z : ℝ)
    (hz0 : 1/3 ≤ z) (hz1 : z ≤ 8/9)
    (hk : OuterEndpoints.moderateShift m z = (k:ℝ)) : 988 ≤ k := by
  have h := moderateShift_lower m z hz0 hz1
  rw [hk] at h
  have hmR : (2048:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  exact_mod_cast (show (988:ℝ) ≤ (k:ℝ) by linarith)

/-- Endpoints and arc of the literal #541/#559 cell. -/
def cellLo (c : Cell) : ℝ := 1/3+5*(c.l:ℝ)/(9*4096)
def cellHi (c : Cell) : ℝ := 1/3+5*(c.u:ℝ)/(9*4096)
def cellArc (c : Cell) : ℝ := (c.a:ℝ)/256

/-- Strict integer guards on precisely the original 115 tilt cells.
The last two constants improve the existing non-strict scalar guards
by 2944 and 3072 respectively. No new cell evaluator is used. -/
def geom (c : Cell) : Prop :=
  c.l < c.u ∧ c.u ≤ 4096 ∧ 0 < c.a ∧
    144*c.a + 5*c.u ≤ 21632 ∧ 1152*c.a + 15*c.u ≤ 70656

instance (c : Cell) : Decidable (geom c) := by
  unfold geom
  infer_instance

theorem all_geom : cells.all (fun c => decide (geom c)) = true := by
  decide +kernel

theorem geom_of_mem (c : Cell) (hc : c ∈ cells) : geom c :=
  of_decide_eq_true (List.all_eq_true.mp all_geom c hc)

/-- Exact real transport of the integer guards. Both endpoints remain
closed, and S is the actual source shift, not either endpoint value.
In particular, the phase sign requirement in #542 has strict slack
uniformly over every accepted cell and every row band. -/
theorem cell_actual_phase_guards (c : Cell) (hc : c ∈ cells)
    (z theta : ℝ) (hzl : cellLo c ≤ z) (hzu : z ≤ cellHi c)
    (ht0 : 0 ≤ theta) (hta : theta ≤ cellArc c) :
    1/3 ≤ z ∧ z ≤ 8/9 ∧ 0 < cellArc c ∧
    cellArc c + 23/288 ≤ 1-z ∧
    4/(1-cellLo c) ≤ 4/(1-z) ∧ 4/(1-z) ≤ 4/(1-cellHi c) ∧
    0 ≤ 4/(1-z) ∧ 0 ≤ (4/(1-z))*theta ∧
    (4/(1-z))*theta ≤ 23/16 ∧ (4/(1-z))*theta ≤ Real.pi/2 := by
  obtain ⟨_,hu,ha,hgap,hcut⟩ := geom_of_mem c hc
  have hlR : 0 ≤ (c.l:ℝ) := by positivity
  have huR : (c.u:ℝ) ≤ 4096 := by exact_mod_cast hu
  have haR : 0 < (c.a:ℝ) := by exact_mod_cast ha
  have hgapR : 144*(c.a:ℝ)+5*(c.u:ℝ) ≤ 21632 := by exact_mod_cast hgap
  have hcutR : 1152*(c.a:ℝ)+15*(c.u:ℝ) ≤ 70656 := by exact_mod_cast hcut
  have hlo : (1/3:ℝ) ≤ cellLo c := by
    unfold cellLo
    linarith only [hlR]
  have hhi : cellHi c ≤ (8/9:ℝ) := by
    unfold cellHi
    linarith only [huR]
  have hz0 := hlo.trans hzl
  have hz1 := hzu.trans hhi
  have hapos : 0 < cellArc c := by
    unfold cellArc
    positivity
  have hden : 0 < 1-z := by linarith
  have hs0 : 0 ≤ 4/(1-z) := div_nonneg (by norm_num) hden.le
  have hmargin : cellArc c+23/288 ≤ 1-cellHi c := by
    unfold cellArc cellHi
    linarith only [hgapR]
  have hbase : 4*cellArc c+1/24 ≤ (3/2:ℝ)*(1-cellHi c) := by
    unfold cellArc cellHi
    linarith only [hcutR]
  have hreal : 4*cellArc c ≤ (23/16:ℝ)*(1-z) := by
    linarith only [hbase,hzu,hz0]
  have hSa : (4/(1-z))*cellArc c ≤ (23/16:ℝ) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hden).2 hreal
  have hSt := (mul_le_mul_of_nonneg_left hta hs0).trans hSa
  exact ⟨hz0,hz1,hapos,by linarith only [hmargin,hzu],
    shift_mono hzl (by linarith),shift_mono hzu (by linarith),
    hs0,mul_nonneg hs0 ht0,hSt,hSt.trans (by linarith [Real.pi_gt_three])⟩

/-- Literal source integral is exactly the joint signed curvature
integral at the partition depth. This does not assert its sign. -/
theorem source_curve_eq_joint (m k : ℕ) (z : ℝ) (hz : 1/3 ≤ z) :
    (∫ theta in (0:ℝ)..Real.pi, ExactFourier.curve (numB (2*m)) z k theta) =
    (∫ theta in (0:ℝ)..Real.pi,
      2*(1-Real.cos theta)*jointPhase (Nat.log 2 m+1) m z k theta) := by
  simp only [ExactFourier.curve,
    jointPhase_eq (Nat.log 2 m+1) m (depth_exhaust m) z
      (show 0 ≤ z by linarith) k]

end
#print axioms mean_eq_actual_refMean
#print axioms moderateShift_eq_refMean
#print axioms partition_saddle_iff
#print axioms depth_exhaust
#print axioms depth_at_least_nine
#print axioms actual_centered_shift
#print axioms moderateShift_secant
#print axioms moderateShift_strictMonoOn
#print axioms moderate_index_lower
#print axioms all_geom
#print axioms geom_of_mem
#print axioms cell_actual_phase_guards
#print axioms source_curve_eq_joint
end Swarm.BBFM7.ModerateSaddleArc
