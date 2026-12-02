import Swarm.Contributions.BBFM7CentralAdaptiveCurvature
import Swarm.Contributions.BBFM7CentralConcreteBand

/-!
# Actual witness-adaptive replay schedule

The cutoff is selected from the stored integer B alone. A closed proof
for each of nine cases pays the full discarded probability and signed
curvature, for every admissible witness radius. The original modes,
radius, widths, endpoints, and overlap proof are unchanged.

This reduces the *logical* source replay contract rather than trusting
an external computation or replacing the reference checker.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralSourceEnvelope
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralConcreteBand
open Swarm.BBFM7.CentralAdaptiveCurvature
open scoped BigOperators

namespace Swarm.BBFM7.CentralAdaptiveAssembly

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def cutoffFor (b : ℕ) : ℕ :=
  if 26309547305 ≤ b then 16 else
  if 5196947618 ≤ b then 17 else
  if 1026557556 ≤ b then 18 else
  if 202776803 ≤ b then 19 else
  if 40054679 ≤ b then 20 else
  if 7912037 ≤ b then 21 else
  if 1562873 ≤ b then 22 else
  if 308718 ≤ b then 23 else
  24

theorem cutoffFor_le (b : ℕ) : cutoffFor b ≤ 32 := by
  unfold cutoffFor
  split_ifs <;> norm_num

theorem cutoffFor_range (b : ℕ) : 16 ≤ cutoffFor b ∧ cutoffFor b ≤ 24 := by
  unfold cutoffFor
  split_ifs <;> norm_num


lemma badBudget_upper (c : ℕ) :
    badBudget c ≤ 63*(4/9:ℝ)^(2*c+1)+1/(10:ℝ)^20+1/(10:ℝ)^40 := by
  have h140 : (4/9:ℝ)^257 ≤ (4/9)^140 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hp257 : 1008*(4/9:ℝ)^257 ≤ 1/(10:ℝ)^40 := by
    calc
      1008*(4/9:ℝ)^257 ≤ 1008*(4/9)^140 :=
        mul_le_mul_of_nonneg_left h140 (by norm_num)
      _ ≤ 1/(10:ℝ)^40 := by norm_num
  unfold badBudget
  generalize hX : (4/9:ℝ)^257 = X
  have hpX : 16*63*X ≤ 1/(10:ℝ)^40 := by
    rw [← hX]
    rw [show (16:ℝ)*63 = 1008 by norm_num]
    exact hp257
  nlinarith only [hpX]

/-- These are closed rational payments, not coefficient comparisons.
The threshold is rounded up strictly to preserve the original margin. -/
theorem cutoffFor_budget (b r : ℕ) (hb : 65536 ≤ b) (hr : r < 10^9) :
    (r : ℝ) * badBudget (cutoffFor b) < 1/2 ∧
      (4/(3/8 : ℝ)^3) * badBudget (cutoffFor b) < ((b : ℝ)/2^60)/2 := by
  have hr' : (r : ℝ) ≤ 10^9 := by exact_mod_cast hr.le
  unfold cutoffFor
  split_ifs with h16 h17 h18 h19 h20 h21 h22 h23
  · constructor
    · calc
        (r : ℝ) * badBudget 16 ≤ (10^9 : ℝ) * badBudget 16 :=
          mul_le_mul_of_nonneg_right hr' (by unfold badBudget; positivity)
        _ ≤ (10^9 : ℝ) * (63*(4/9:ℝ)^(2*16+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 16) (by norm_num)
        _ < 1/2 := by norm_num
    · calc
        (4/(3/8 : ℝ)^3) * badBudget 16 ≤ (4/(3/8 : ℝ)^3) *
          (63*(4/9:ℝ)^(2*16+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 16) (by norm_num)
        _ < ((26309547305 : ℝ)/2^60)/2 := by norm_num
        _ ≤ ((b : ℝ)/2^60)/2 := by
          have h : (26309547305 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h16
          linarith
  · constructor
    · calc
        (r : ℝ) * badBudget 17 ≤ (10^9 : ℝ) * badBudget 17 :=
          mul_le_mul_of_nonneg_right hr' (by unfold badBudget; positivity)
        _ ≤ (10^9 : ℝ) * (63*(4/9:ℝ)^(2*17+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 17) (by norm_num)
        _ < 1/2 := by norm_num
    · calc
        (4/(3/8 : ℝ)^3) * badBudget 17 ≤ (4/(3/8 : ℝ)^3) *
          (63*(4/9:ℝ)^(2*17+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 17) (by norm_num)
        _ < ((5196947618 : ℝ)/2^60)/2 := by norm_num
        _ ≤ ((b : ℝ)/2^60)/2 := by
          have h : (5196947618 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h17
          linarith
  · constructor
    · calc
        (r : ℝ) * badBudget 18 ≤ (10^9 : ℝ) * badBudget 18 :=
          mul_le_mul_of_nonneg_right hr' (by unfold badBudget; positivity)
        _ ≤ (10^9 : ℝ) * (63*(4/9:ℝ)^(2*18+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 18) (by norm_num)
        _ < 1/2 := by norm_num
    · calc
        (4/(3/8 : ℝ)^3) * badBudget 18 ≤ (4/(3/8 : ℝ)^3) *
          (63*(4/9:ℝ)^(2*18+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 18) (by norm_num)
        _ < ((1026557556 : ℝ)/2^60)/2 := by norm_num
        _ ≤ ((b : ℝ)/2^60)/2 := by
          have h : (1026557556 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h18
          linarith
  · constructor
    · calc
        (r : ℝ) * badBudget 19 ≤ (10^9 : ℝ) * badBudget 19 :=
          mul_le_mul_of_nonneg_right hr' (by unfold badBudget; positivity)
        _ ≤ (10^9 : ℝ) * (63*(4/9:ℝ)^(2*19+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 19) (by norm_num)
        _ < 1/2 := by norm_num
    · calc
        (4/(3/8 : ℝ)^3) * badBudget 19 ≤ (4/(3/8 : ℝ)^3) *
          (63*(4/9:ℝ)^(2*19+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 19) (by norm_num)
        _ < ((202776803 : ℝ)/2^60)/2 := by norm_num
        _ ≤ ((b : ℝ)/2^60)/2 := by
          have h : (202776803 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h19
          linarith
  · constructor
    · calc
        (r : ℝ) * badBudget 20 ≤ (10^9 : ℝ) * badBudget 20 :=
          mul_le_mul_of_nonneg_right hr' (by unfold badBudget; positivity)
        _ ≤ (10^9 : ℝ) * (63*(4/9:ℝ)^(2*20+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 20) (by norm_num)
        _ < 1/2 := by norm_num
    · calc
        (4/(3/8 : ℝ)^3) * badBudget 20 ≤ (4/(3/8 : ℝ)^3) *
          (63*(4/9:ℝ)^(2*20+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 20) (by norm_num)
        _ < ((40054679 : ℝ)/2^60)/2 := by norm_num
        _ ≤ ((b : ℝ)/2^60)/2 := by
          have h : (40054679 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h20
          linarith
  · constructor
    · calc
        (r : ℝ) * badBudget 21 ≤ (10^9 : ℝ) * badBudget 21 :=
          mul_le_mul_of_nonneg_right hr' (by unfold badBudget; positivity)
        _ ≤ (10^9 : ℝ) * (63*(4/9:ℝ)^(2*21+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 21) (by norm_num)
        _ < 1/2 := by norm_num
    · calc
        (4/(3/8 : ℝ)^3) * badBudget 21 ≤ (4/(3/8 : ℝ)^3) *
          (63*(4/9:ℝ)^(2*21+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 21) (by norm_num)
        _ < ((7912037 : ℝ)/2^60)/2 := by norm_num
        _ ≤ ((b : ℝ)/2^60)/2 := by
          have h : (7912037 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h21
          linarith
  · constructor
    · calc
        (r : ℝ) * badBudget 22 ≤ (10^9 : ℝ) * badBudget 22 :=
          mul_le_mul_of_nonneg_right hr' (by unfold badBudget; positivity)
        _ ≤ (10^9 : ℝ) * (63*(4/9:ℝ)^(2*22+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 22) (by norm_num)
        _ < 1/2 := by norm_num
    · calc
        (4/(3/8 : ℝ)^3) * badBudget 22 ≤ (4/(3/8 : ℝ)^3) *
          (63*(4/9:ℝ)^(2*22+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 22) (by norm_num)
        _ < ((1562873 : ℝ)/2^60)/2 := by norm_num
        _ ≤ ((b : ℝ)/2^60)/2 := by
          have h : (1562873 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h22
          linarith
  · constructor
    · calc
        (r : ℝ) * badBudget 23 ≤ (10^9 : ℝ) * badBudget 23 :=
          mul_le_mul_of_nonneg_right hr' (by unfold badBudget; positivity)
        _ ≤ (10^9 : ℝ) * (63*(4/9:ℝ)^(2*23+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 23) (by norm_num)
        _ < 1/2 := by norm_num
    · calc
        (4/(3/8 : ℝ)^3) * badBudget 23 ≤ (4/(3/8 : ℝ)^3) *
          (63*(4/9:ℝ)^(2*23+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 23) (by norm_num)
        _ < ((308718 : ℝ)/2^60)/2 := by norm_num
        _ ≤ ((b : ℝ)/2^60)/2 := by
          have h : (308718 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h23
          linarith
  · constructor
    · calc
        (r : ℝ) * badBudget 24 ≤ (10^9 : ℝ) * badBudget 24 :=
          mul_le_mul_of_nonneg_right hr' (by unfold badBudget; positivity)
        _ ≤ (10^9 : ℝ) * (63*(4/9:ℝ)^(2*24+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 24) (by norm_num)
        _ < 1/2 := by norm_num
    · calc
        (4/(3/8 : ℝ)^3) * badBudget 24 ≤ (4/(3/8 : ℝ)^3) *
          (63*(4/9:ℝ)^(2*24+1)+1/(10:ℝ)^20+1/(10:ℝ)^40) :=
          mul_le_mul_of_nonneg_left (badBudget_upper 24) (by norm_num)
        _ < ((65536 : ℝ)/2^60)/2 := by norm_num
        _ ≤ ((b : ℝ)/2^60)/2 := by
          have h : (65536 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          linarith

def AdaptiveWitnessReplay (M : ℕ) (w : Witness) : Prop :=
  ∀ d : Fin (cutoffFor w.B + 1),
    referenceCheck (M-d.val) d.val w.n w.B w.R2 (w.modeAt (32-d.val)) = true

instance (M : ℕ) (w : Witness) : Decidable (AdaptiveWitnessReplay M w) := by
  unfold AdaptiveWitnessReplay
  infer_instance

def adaptiveReplayCheck (M : ℕ) (xs : List Witness) : Bool :=
  decide (∀ i : Fin xs.length, AdaptiveWitnessReplay M (atWitness xs i.val))

def adaptiveFullReplay : Bool :=
  (List.range 256).all (fun i => adaptiveReplayCheck (256+i) (concreteRow (256+i)))

theorem adaptive_replay_row (h : adaptiveFullReplay = true) (M : ℕ)
    (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    adaptiveReplayCheck M (concreteRow M) = true := by
  have hi : M-256 ∈ List.range 256 := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp h (M-256) hi
  simpa only [Nat.add_sub_of_le hlo] using hh

noncomputable section

def toAdaptiveEnvelope (M : ℕ) (w : Witness) (hM : 32 ≤ M)
    (hg : Geometry M w) (hc : AdaptiveWitnessReplay M w) :
    AdaptiveEnvelope M (tiltR w) :=
  AdaptiveEnvelope.ofOldSlack M (cutoffFor w.B) (tiltR w) ((w.B : ℝ)/2^60)
    (w.R2 : ℝ) (w.gamma : ℝ) (widthR w) (w.dm : ℝ) (w.dp : ℝ)
    (xiR M w)
    (by
      rcases hg with ⟨_, _, _, _, _, hB, _⟩
      have h : (65536 : ℝ) ≤ (w.B : ℝ) := by exact_mod_cast hB
      norm_num at ⊢
      linarith)
    (by positivity)
    (by
      rcases hg with ⟨_, _, _, _, h, _⟩
      exact_mod_cast h)
    (by
      rcases hg with ⟨_, _, h, _⟩
      have hh : (4 : ℝ) ≤ (w.h8 : ℝ) := by exact_mod_cast h
      unfold widthR
      linarith)
    (by positivity) (by positivity) (by positivity)
    (cutoffFor_budget w.B w.R2 hg.2.2.2.2.2.1 hg.2.2.2.2.1).1
    (cutoffFor_budget w.B w.R2 hg.2.2.2.2.2.1 hg.2.2.2.2.1).2
    (by
      intro a ha ha' j
      let d : Fin (cutoffFor w.B + 1) := ⟨M-a, by omega⟩
      have hd : d.val = M-a := rfl
      have hai : M-d.val = a := by dsimp [d]; omega
      have hs := referenceCheck_sound (M-d.val) d.val
        w.n w.B w.R2 (w.modeAt (32-d.val)) (hc d) j
      rw [hai, hd, Nat.add_sub_of_le ha'] at hs
      exact hs)
    (by
      intro a ha ha'
      have hcut := cutoffFor_le w.B
      rcases hg with ⟨_, _, _, _, _, _, hmode, _⟩
      let i : Fin 33 := ⟨32-(M-a), by omega⟩
      have hi : 32-i.val = M-a := by dsimp [i]; omega
      obtain ⟨hl, hu⟩ := hmode i
      rw [hi] at hu
      rw [xi_at_row]
      constructor
      · change -(w.dm : ℝ) ≤ (w.modeAt 32 : ℝ)-(w.modeAt i.val : ℝ)
        exact_mod_cast hl
      · change (w.modeAt 32 : ℝ)-(w.modeAt i.val : ℝ) ≤
          ((M-a : ℕ) : ℝ)+(w.dp : ℝ)
        exact_mod_cast hu)
    (by
      rcases hg with ⟨_, _, _, _, _, _, _, hs, hr⟩
      apply radius_upper _ ((w.su8 : ℝ)/8) _ _
      · positivity
      · positivity
      · unfold widthR; positivity
      · unfold oldBudgetQ at hs
        have hh := (Rat.cast_le (K := ℝ)).mpr hs
        push_cast at hh
        exact hh
      · unfold widthQ at hr
        unfold widthR
        have hh := (Rat.cast_le (K := ℝ)).mpr hr
        push_cast at hh
        exact hh)

lemma adaptive_envelope_shift (M : ℕ) (w : Witness) (hM : 32 ≤ M)
    (hg : Geometry M w) (hc : AdaptiveWitnessReplay M w) :
    (toAdaptiveEnvelope M w hM hg hc).xi M-(toAdaptiveEnvelope M w hM hg hc).gamma =
      shiftR w := by
  change xiR M w M-(w.gamma : ℝ) = shiftR w
  rw [xi_at_row]
  rfl

theorem actual_band_of_adaptive_replay (s m q : ℕ) (xs : List Witness)
    (hs : 1 ≤ s) (hM : 256 ≤ levelRow s m) (hM' : levelRow s m ≤ 511)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m)
    (hg : RowGeometry (levelRow s m) xs)
    (hc : adaptiveReplayCheck (levelRow s m) xs = true)
    (k : ℕ) (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m (s+9)
      (Real.exp (-(128:ℝ)/(m:ℝ)))-5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)-(q:ℝ)/2) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ)^2 <
      (2:ℝ)^28*(m:ℝ)^2*((F.coeff k : ℝ)^2-
        (F.coeff (k-1):ℝ)*(F.coeff (k+1):ℝ)) ∧
    F.coeff (k-1)*F.coeff (k+1) < F.coeff k^2 := by
  let M := levelRow s m
  let n := xs.length-1
  rcases hg with ⟨hlen, hlocal, hadjQ, hfirst, hinitQ, hlast, hfinalQ⟩
  have hsource : ∀ i : Fin xs.length, AdaptiveWitnessReplay M (atWitness xs i.val) :=
    of_decide_eq_true hc
  let w (j : ℕ) := atWitness xs (min j n)
  have hwindex (j : ℕ) : min j n < xs.length := by
    have hmin := min_le_right j n
    dsimp [n] at hmin
    omega
  have wg (j : ℕ) : Geometry M (w j) := hlocal ⟨min j n, hwindex j⟩
  have wr (j : ℕ) : AdaptiveWitnessReplay M (w j) := hsource ⟨min j n, hwindex j⟩
  have h32 : 32 ≤ M := by dsimp [M]; omega
  let y (j : ℕ) := tiltR (w j)
  let z (j : ℕ) := liftTilt s (y j)
  let env (j : ℕ) := toAdaptiveEnvelope M (w j) h32 (wg j) (wr j)
  have hy (j : ℕ) : (3/8:ℝ) ≤ y j ∧ y j ≤ 1 := geom_tilt M (w j) (wg j)
  have hypos (j : ℕ) : 0 < y j := by linarith [(hy j).1]
  have hpow (j : ℕ) : (z j)^(2^s : ℕ) = y j :=
    liftTilt_pow s (y j) (hypos j)
  have hshift (j : ℕ) : (env j).xi M-(env j).gamma = shiftR (w j) :=
    adaptive_envelope_shift M (w j) h32 (wg j) (wr j)
  have hwidth (j : ℕ) : (env j).h = widthR (w j) := rfl
  have hwfirst : w 0 = atWitness xs 0 := by simp [w]
  have hwlast : w n = atWitness xs (xs.length-1) := by simp [w, n]
  have hrootfirst : z 0 = 1 := by
    have h1 : y 0 = 1 := by
      change tiltR (w 0) = 1
      rw [hwfirst]
      unfold tiltR
      rw [hfirst]
      norm_num
    change liftTilt s (y 0) = 1
    rw [h1, liftTilt_one]
  have hMW : M*2^s ≤ m := by
    dsimp [M]
    rw [levelRow_eq_div s m]
    exact Nat.div_mul_le_self _ _
  have hdepth : m < 2^(s+9) := by
    have hlt := CentralIntervalChain.row_lt m (2^s) (by positivity)
    rw [← levelRow_eq_div s m] at hlt
    calc
      m < (M+1)*2^s := hlt
      _ ≤ 512*2^s := Nat.mul_le_mul_right _ (by dsimp [M]; omega)
      _ = 2^(s+9) := by
        rw [pow_add]
        norm_num
        ring
  have hrootlast : z n ≤ Real.exp (-(128:ℝ)/(m:ℝ)) := by
    apply CentralContiguousCover.final_root_bound m M (2^s) hM (by positivity) hMW
    rw [hpow]
    change tiltR (w n) ≤ _
    rw [hwlast]
    exact CentralContiguousCover.final_grid_of_cross M
      (atWitness xs (xs.length-1)).n 4096 hM (by decide) hlast
  have hover (j : ℕ) (hj : j < n) :
      |(env (j+1)).xi M-(env (j+1)).gamma-
        ((env j).xi M-(env j).gamma)|+
      ((M:ℝ)+1)/2*(|y (j+1)-y j|/min (y (j+1)) (y j)) ≤
      (env j).h+(env (j+1)).h := by
    rw [hshift (j+1), hshift j, hwidth j, hwidth (j+1)]
    have hj' : j < xs.length-1 := hj
    have h1 : j ≤ n := by omega
    have h2 : j+1 ≤ n := by omega
    have he := adjacent_real M (atWitness xs j) (atWitness xs (j+1))
      (hadjQ ⟨j, hj'⟩)
    simpa [y, w, min_eq_left h1, min_eq_left h2] using he
  have hi : |(BinaryResearch.center (2*M):ℝ)-
      ((env 0).xi M-(env 0).gamma)|+1 ≤ (env 0).h := by
    rw [hshift 0, hwidth 0, hwfirst]
    unfold shiftR widthR
    unfold shiftQ widthQ at hinitQ
    have hh := (Rat.cast_le (K := ℝ)).mpr hinitQ
    push_cast at hh
    exact hh
  have hf : (env n).xi M-(env n).gamma-(env n).h ≤
      CentralIntervalChain.fineMean M 9 (y n)-5*((M:ℝ)+1)/128 := by
    rw [hshift n, hwidth n, hwlast]
    have hyLast : y n = ((tiltQ (atWitness xs (xs.length-1)) : ℚ) : ℝ) := by
      change tiltR (w n) = _
      rw [hwlast, tilt_cast]
    rw [hyLast, ← mean_cast]
    have hq' : ((shiftQ (atWitness xs (xs.length-1)) -
          widthQ (atWitness xs (xs.length-1)) : ℚ):ℝ) ≤
        ((meanQ M (tiltQ (atWitness xs (xs.length-1))) -
          5*((M:ℚ)+1)/128 : ℚ):ℝ) := by exact_mod_cast hfinalQ
    push_cast at hq'
    simpa only [shift_cast, width_cast] using hq'
  exact Swarm.BBFM7.CentralAdaptiveCurvature.actual_central_band_turan s 9 m q n hs hM hq hb hdepth z y env
    (Real.exp (-(128:ℝ)/(m:ℝ)))
    (fun j _ => liftTilt_pos s (y j) (hypos j))
    (fun j _ => liftTilt_le_one s (y j) (hypos j) (hy j).2)
    (fun j _ => (hpow j).symm) (fun j _ => (hy j).1)
    hrootfirst hrootlast hover hi hf k hk hklo hkhi


theorem actual_central_band_adaptive (h : adaptiveFullReplay = true)
    (m q d k : ℕ) (hm : 512 ≤ m) (hq : q ≤ 2) (hd : m < 2^d)
    (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128:ℝ)/(m:ℝ))) -
      5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)-(q:ℝ)/2) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ)^2 <
      (2:ℝ)^28*(m:ℝ)^2*((F.coeff k : ℝ)^2-
        (F.coeff (k-1):ℝ)*(F.coeff (k+1):ℝ)) ∧
    F.coeff (k-1)*F.coeff (k+1) < F.coeff k^2 := by
  obtain ⟨s, hs, hl, hu⟩ := exists_cut m hm
  have hbase : if q = 0 then True else 1 ≤ m := by
    cases q with
    | zero => trivial
    | succ q => exact le_trans (show 1 ≤ 512 by norm_num) hm
  have hdepth := depth_bound s m hu
  have he := mean_eq_complete m d (s+9) (Real.exp (-(128:ℝ)/(m:ℝ))) hd hdepth
  rw [he] at hklo
  exact actual_band_of_adaptive_replay s m q (concreteRow (levelRow s m)) hs hl hu hq hbase
    (concrete_geometry (levelRow s m) hl hu) (adaptive_replay_row h (levelRow s m) hl hu) k hk hklo hkhi

theorem actual_numB_central_lc_adaptive (h : adaptiveFullReplay = true)
    (m d k : ℕ) (hm : 512 ≤ m) (hd : m < 2^d)
    (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128:ℝ)/(m:ℝ))) -
      5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) <
      (numB (2*m)).coeff k^2 := by
  have hh := actual_central_band_adaptive h m 0 d k hm (by decide) hd hk hklo
    (by simpa using hkhi)
  simpa only [sourceFamily_zero] using hh.2.2


end

#print axioms cutoffFor_budget
#print axioms toAdaptiveEnvelope
#print axioms actual_central_band_adaptive
#print axioms actual_numB_central_lc_adaptive

end Swarm.BBFM7.CentralAdaptiveAssembly
