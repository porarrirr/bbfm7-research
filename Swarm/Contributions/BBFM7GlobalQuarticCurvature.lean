import Swarm.Contributions.BBFM7GlobalQuarticTails

/-! Certificate-free source curvature for effective count at least 20000.
The low arc uses the new global fourth-moment damping. The signed
path error and Gaussian substitution are adapted from the audited
PR #410, with the same literal joint law and no new premises. -/

open Finset Polynomial BinaryResearch MeasureTheory Set
open scoped BigOperators Interval
namespace Swarm.BBFM7.GlobalQuarticDamping
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.OneSided RetainedFourier.SourceTaylor
open RetainedFourier.LogisticSigns
open ActualSignedArc128
open ReferenceVariance ExactShiftedGaussian ActualGaussianIntegral
open OuterReferenceMoments OuterDependentMoments OuterFourierDamping OuterUnconditionalCurvature
noncomputable section
set_option maxHeartbeats 2000000

private lemma log_le_div_2000 {N : ℝ} (hN : 20000 ≤ N) :
    Real.log N ≤ N / 2000 := by
  have hNpos : 0 < N := by linarith
  have hexp5 : (142 : ℝ) ≤ Real.exp 5 := by
    have h := Real.sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 11
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have hexp10 : (20000 : ℝ) ≤ Real.exp 10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 142) hexp5 2
    have heq : (Real.exp 5)^2 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heq] at h
    linarith only [h]
  have hlog : Real.log 20000 ≤ 10 := by
    calc Real.log 20000 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) hexp10
      _ = 10 := Real.log_exp 10
  have hsplit : Real.log N = Real.log (N / 20000) + Real.log 20000 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1; ring
  have hlog_div : Real.log (N / 20000) ≤ N / 20000 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  linarith only [hsplit, hlog_div, hlog, hN]

private lemma quartic_sqrt_pi : Real.sqrt (15 * Real.pi / 4) ≤ 4 := by
  calc Real.sqrt (15 * Real.pi / 4) ≤ Real.sqrt ((4 : ℝ)^2) := by
        apply Real.sqrt_le_sqrt
        linarith only [Real.pi_lt_four]
    _ = 4 := Real.sqrt_sq (by norm_num)

private lemma gauss_moment_6_quartic :
    (∫ s in Ioi (0 : ℝ), s ^ 6 * Real.exp (-(4 / 15 : ℝ) * s ^ 2)) ≤ 200 := by
  have hd : (0 : ℝ) < 4 / 15 := by norm_num
  have h0 := gauss_moment_0 (d := (4 / 15 : ℝ))
  have h2 := gauss_moment_step hd 0
  have h4 := gauss_moment_step hd 2
  have h6 := gauss_moment_step hd 4
  have heq : (∫ s in Ioi (0 : ℝ), s ^ 6 * Real.exp (-(4 / 15 : ℝ) * s ^ 2)) =
      (50625 / 1024 : ℝ) * Real.sqrt (15 * Real.pi / 4) := by
    rw [h6, h4, h2, h0]
    have hdiv : Real.pi / (4 / 15 : ℝ) = 15 * Real.pi / 4 := by ring
    rw [hdiv]; ring
  rw [heq]
  linarith only [quartic_sqrt_pi]

private lemma gauss_moment_8_quartic :
    (∫ s in Ioi (0 : ℝ), s ^ 8 * Real.exp (-(4 / 15 : ℝ) * s ^ 2)) ≤ 2600 := by
  have hd : (0 : ℝ) < 4 / 15 := by norm_num
  have h0 := gauss_moment_0 (d := (4 / 15 : ℝ))
  have h2 := gauss_moment_step hd 0
  have h4 := gauss_moment_step hd 2
  have h6 := gauss_moment_step hd 4
  have h8 := gauss_moment_step hd 6
  have heq : (∫ s in Ioi (0 : ℝ), s ^ 8 * Real.exp (-(4 / 15 : ℝ) * s ^ 2)) =
      (5315625 / 8192 : ℝ) * Real.sqrt (15 * Real.pi / 4) := by
    rw [h8, h6, h4, h2, h0]
    have hdiv : Real.pi / (4 / 15 : ℝ) = 15 * Real.pi / 4 := by ring
    rw [hdiv]; ring
  rw [heq]
  linarith only [quartic_sqrt_pi]

private lemma quad_sub_two_one_sub_cos_bounds (x : ℝ) :
    0 ≤ x ^ 2 - 2 * (1 - Real.cos x) ∧ x ^ 2 - 2 * (1 - Real.cos x) ≤ x ^ 4 / 12 := by
  constructor
  · linarith only [Real.one_sub_sq_div_two_le_cos (x := x)]
  · linarith only [cos_fourth_upper x]

private lemma continuous_jointExpect :
    ∀ (d m a b : ℕ) (z : ℝ) (f : ℝ → (ℕ → ℕ) → ℝ),
      (∀ l, Continuous (fun t => f t l)) →
      Continuous (fun t => jointExpect d m a b z (f t)) := by
  intro d
  induction d with
  | zero => intro m a b z f hf; simp only [jointExpect]; exact hf _
  | succ d ih =>
    intro m a b z f hf
    simp only [jointExpect, conditional, weighted]
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (ih _ _ _ _ (fun t tail => f t (consLag (m - a + j) tail)) (fun tail => hf _)))).div_const _

lemma joint_signedPathErrorS_quartic_le (m : ℕ) (lam S theta : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 20000 ≤ (m : ℝ) * lam)
    (hS0 : 0 ≤ S) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 9 * lam / 32) :
    let d1 := Nat.log 2 m + 1
    let z := Real.exp (-lam)
    let V0 := V m lam
    let N := (m : ℝ) * lam
    jointExpect d1 m m 0 z (signedPathErrorS d1 m lam S theta) ≤
      ((6 / 5 : ℝ) * (9 / (24 * N) + (11 / 2 : ℝ) * Real.log N * (4 / (6 * N))) *
          (V0 ^ 2 * theta ^ 4) +
        (6 / 5 : ℝ) * (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6)) *
      Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2) := by
  dsimp only
  let d := Nat.log 2 m
  let d1 := d + 1
  let z := Real.exp (-lam)
  let V0 := V m lam
  let N := (m : ℝ) * lam
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hN128 : 128 ≤ N := by linarith only [hN]
  have hN20k : 20000 ≤ N := by linarith only [hN]
  have hNpos : 0 < N := by linarith only [hN]
  have hV_lo : (23 / 20 : ℝ) * (m : ℝ) / lam ≤ V0 :=
    variance_small_lower_eighth m lam hl hl8 hN128
  have hV_pos : 0 < V0 := by
    have hm_pos : 0 < (m : ℝ) := by
      by_contra hle; push Not at hle
      have : N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hl.le
      linarith only [hN, this]
    have : 0 < (23 / 20 : ℝ) * (m : ℝ) / lam := by positivity
    linarith only [this, hV_lo]
  have hlam2V : N ≤ lam ^ 2 * V0 := by
    have h1 : (m : ℝ) / lam ≤ V0 := by
      have hml : 0 ≤ (m : ℝ) / lam := by
        have hm_pos : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        positivity
      have h23 : (23 / 20 : ℝ) * (m : ℝ) / lam = (23 / 20 : ℝ) * ((m : ℝ) / lam) := by ring
      linarith only [hV_lo, hml, h23]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg lam)
    have hrew : lam ^ 2 * ((m : ℝ) / lam) = N := by dsimp [N]; field_simp [hl.ne']
    linarith only [h2, hrew]
  -- Pointwise bound on every CapOK path
  have hpw : ∀ l, CapOK d1 m l →
      signedPathErrorS d1 m lam S theta l ≤
        ((6 / 5 : ℝ) * (9 / (24 * N)) * (V0 ^ 2 * theta ^ 4) +
          (6 / 5 : ℝ) * (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6)) *
          Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2) +
        ((6 / 5 : ℝ) * (4 / (6 * N)) * (V0 ^ 2 * theta ^ 4) *
          Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)) *
          max 0 (lam * meanLoss d1 z l - S) := by
    intro l hcap
    let bs := actualBits d1 m z l
    let fs := signedFactors bs theta
    let B3 := payoff (fun b => b.1 * |b.2| ^ 3) bs
    let B4 := payoff (fun b => b.1 * |b.2| ^ 4) bs
    have hlag : ∀ i ≤ d, l i ≤ m / 2 ^ i := fun i hi => hcap i (Nat.lt_succ_of_le hi)
    have hbs_probs : ∀ b ∈ bs, 0 ≤ b.1 ∧ b.1 ≤ 1 := by
      dsimp [bs]; rw [actualBits_dyadic]
      exact path_probs _ (dyadic_layers_ok m d 0 z l hz.le hz1 hlag (Nat.zero_le _))
    have hfs_valid : ∀ f ∈ fs, Valid f := fun f hf =>
      (actual_valid_signed d m lam theta l hl ht0 ht1 f hf).1
    have hret1 : retained 1 fs ≤ (6 / 5 : ℝ) * Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2) :=
      low_arc_retained_damping_quartic m 1 lam theta l hl hl8 hN128 ht0 ht1 (by norm_num) hcap
    have hret2 : retained 2 fs ≤ (6 / 5 : ℝ) * Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2) :=
      low_arc_retained_damping_quartic m 2 lam theta l hl hl8 hN128 ht0 ht1 (by norm_num) hcap
    have hmom := normalized_actual_moments_eighth m d lam l hl hl8 hN128 hcap
    have hB3_sq : N * B3 ^ 2 ≤ 16 * V0 ^ 3 := hmom.1
    have hB4 : N * B4 ≤ 9 * V0 ^ 2 := hmom.2
    have hB3_nn : 0 ≤ B3 := by
      dsimp [B3, payoff]
      apply List.sum_nonneg
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (hbs_probs b hb).1 (pow_nonneg (abs_nonneg _) 3)
    have hsumE : sumE fs ≤ (theta ^ 4 / 24) * B4 := sumE_signedFactors_le bs theta hbs_probs
    have hsumI : sumI fs ≤ (theta ^ 3 / 6) * B3 := sumI_signedFactors_le bs theta hbs_probs ht0
    have hpairI : pairI fs ≤ (sumI fs) ^ 2 / 2 := pairI_le_half_sumI_sq fs hfs_valid
    have hsumE_nn : 0 ≤ sumE fs := (raw_nonneg fs hfs_valid).2.1
    have hsumI_nn : 0 ≤ sumI fs := (raw_nonneg fs hfs_valid).1
    have hpairI_nn : 0 ≤ pairI fs := (raw_nonneg fs hfs_valid).2.2
    -- Term 1: retained 1 * sumE
    have hterm1 : retained 1 fs * sumE fs ≤
        (6 / 5 : ℝ) * (9 / (24 * N)) * (V0 ^ 2 * theta ^ 4) *
          Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2) := by
      have hB4_le : B4 ≤ (9 / N) * V0 ^ 2 := by
        rw [show (9 / N) * V0 ^ 2 = (9 * V0 ^ 2) / N by ring, le_div_iff₀ hNpos]
        linarith only [hB4]
      have hsE : sumE fs ≤ (9 / (24 * N)) * (V0 ^ 2 * theta ^ 4) := by
        have h1 := mul_le_mul_of_nonneg_left hB4_le (show 0 ≤ theta ^ 4 / 24 by positivity)
        have h2 := hsumE.trans h1
        have hrew : theta ^ 4 / 24 * (9 / N * V0 ^ 2) = 9 / (24 * N) * (V0 ^ 2 * theta ^ 4) := by
          field_simp [hNpos.ne']
        linarith only [h2, hrew]
      have hmul := mul_le_mul hret1 hsE hsumE_nn (by positivity)
      linarith only [hmul]
    -- Term 2: retained 2 * pairI
    have hterm2 : retained 2 fs * pairI fs ≤
        (6 / 5 : ℝ) * (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6) *
          Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2) := by
      have hB3_le : B3 ^ 2 ≤ (16 / N) * V0 ^ 3 := by
        rw [show (16 / N) * V0 ^ 3 = (16 * V0 ^ 3) / N by ring, le_div_iff₀ hNpos]
        linarith only [hB3_sq]
      have hpI : pairI fs ≤ (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6) := by
        have hsq : (sumI fs) ^ 2 ≤ ((theta ^ 3 / 6) * B3) ^ 2 :=
          pow_le_pow_left₀ hsumI_nn hsumI 2
        have h1 : pairI fs ≤ (theta ^ 6 / 72) * B3 ^ 2 := by
          have : ((theta ^ 3 / 6) * B3) ^ 2 / 2 = (theta ^ 6 / 72) * B3 ^ 2 := by ring
          linarith only [hpairI, hsq, this]
        have h2 := mul_le_mul_of_nonneg_left hB3_le (show 0 ≤ theta ^ 6 / 72 by positivity)
        have h3 := h1.trans h2
        have hrew : theta ^ 6 / 72 * (16 / N * V0 ^ 3) = 16 / (72 * N) * (V0 ^ 3 * theta ^ 6) := by
          field_simp [hNpos.ne']
        linarith only [h3, hrew]
      have hmul := mul_le_mul hret2 hpI hpairI_nn (by positivity)
      linarith only [hmul]
    -- Term 3: (theta / lam) * max 0 (lam * meanLoss - S) * (retained 1 * sumI)
    have hterm3 : (theta / lam) * max 0 (lam * meanLoss d1 z l - S) * (retained 1 fs * sumI fs) ≤
        ((6 / 5 : ℝ) * (4 / (6 * N)) * (V0 ^ 2 * theta ^ 4) *
          Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)) *
          max 0 (lam * meanLoss d1 z l - S) := by
      have hB3_div_lam : B3 / lam ≤ (4 / N) * V0 ^ 2 := by
        -- (B3 / lam)^2 = B3^2 / lam^2 <= (16 V0^3 / N) / (N / V0) = 16 V0^4 / N^2 = ((4/N)*V0^2)^2!
        have hsq : (B3 / lam) ^ 2 ≤ ((4 / N) * V0 ^ 2) ^ 2 := by
          rw [div_pow, div_le_iff₀ (sq_pos_of_pos hl)]
          have h1 : B3 ^ 2 ≤ 16 * V0 ^ 3 / N := (le_div_iff₀ hNpos).mpr (by linarith only [hB3_sq])
          have h2 : ((4 / N) * V0 ^ 2) ^ 2 * lam ^ 2 = (16 * V0 ^ 3 / N) * (lam ^ 2 * V0 / N) := by
            field_simp [hNpos.ne']; ring
          rw [h2]
          have hratio : 1 ≤ lam ^ 2 * V0 / N := (one_le_div hNpos).mpr hlam2V
          have h3 := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 16 * V0 ^ 3 / N by positivity)
          linarith only [h1, h3]
        nlinarith only [hsq, div_nonneg hB3_nn hl.le, show 0 ≤ (4 / N) * V0 ^ 2 by positivity]
      have hcoef : (theta / lam) * (retained 1 fs * sumI fs) ≤
          (6 / 5 : ℝ) * (4 / (6 * N)) * (V0 ^ 2 * theta ^ 4) *
            Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2) := by
        have h1 : retained 1 fs * sumI fs ≤
            ((6 / 5 : ℝ) * Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)) * ((theta ^ 3 / 6) * B3) :=
          mul_le_mul hret1 hsumI hsumI_nn (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg ht0 hl.le)
        have hrew1 : (theta / lam) *
            (((6 / 5 : ℝ) * Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)) * ((theta ^ 3 / 6) * B3)) =
            ((6 / 5 : ℝ) * (theta ^ 4 / 6) * Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)) *
              (B3 / lam) := by ring
        rw [hrew1] at h2
        have h3 := mul_le_mul_of_nonneg_left hB3_div_lam
          (show 0 ≤ (6 / 5 : ℝ) * (theta ^ 4 / 6) * Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2) by
            positivity)
        have hrew2 : ((6 / 5 : ℝ) * (theta ^ 4 / 6) * Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)) *
            ((4 / N) * V0 ^ 2) =
            (6 / 5 : ℝ) * (4 / (6 * N)) * (V0 ^ 2 * theta ^ 4) *
              Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2) := by
          field_simp [hNpos.ne']
        linarith only [h2, h3, hrew2]
      have hmax_nn : 0 ≤ max 0 (lam * meanLoss d1 z l - S) := le_max_left _ _
      have h4 := mul_le_mul_of_nonneg_right hcoef hmax_nn
      linarith only [h4]
    unfold signedPathErrorS
    change retained 1 fs * sumE fs + retained 2 fs * pairI fs +
      (theta / lam) * max 0 (lam * meanLoss d1 z l - S) * (retained 1 fs * sumI fs) ≤ _
    linarith only [hterm1, hterm2, hterm3]
  -- Average over jointExpect
  let C0 : ℝ := ((6 / 5 : ℝ) * (9 / (24 * N)) * (V0 ^ 2 * theta ^ 4) +
      (6 / 5 : ℝ) * (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6)) *
    Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)
  let C1 : ℝ := (6 / 5 : ℝ) * (4 / (6 * N)) * (V0 ^ 2 * theta ^ 4) *
    Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)
  have havg := joint_mono_cap d1 m m 0 le_rfl z hz.le
    (signedPathErrorS d1 m lam S theta)
    (fun l => C0 + C1 * max 0 (lam * meanLoss d1 z l - S)) hpw
  have hlin : jointExpect d1 m m 0 z (fun l => C0 + C1 * max 0 (lam * meanLoss d1 z l - S)) =
      C0 + C1 * jointExpect d1 m m 0 z (fun l => max 0 (lam * meanLoss d1 z l - S)) := by
    have heq : (fun l => C0 + C1 * max 0 (lam * meanLoss d1 z l - S)) =
        (fun l => C1 * max 0 (lam * meanLoss d1 z l - S) + 0 * (fun _ => (0 : ℝ)) l + C0) := by
      funext l; ring
    rw [heq, joint_linear d1 m m 0 le_rfl z hz.le]
    ring
  rw [hlin] at havg
  have hexcess := joint_meanLoss_excess_le d1 m lam S hl hN20k hS0
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hmul := mul_le_mul_of_nonneg_left hexcess hC1_nn
  have hrew : C0 + C1 * ((11 / 2 : ℝ) * Real.log N) =
      ((6 / 5 : ℝ) * (9 / (24 * N) + (11 / 2 : ℝ) * Real.log N * (4 / (6 * N))) *
          (V0 ^ 2 * theta ^ 4) +
        (6 / 5 : ℝ) * (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6)) *
      Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2) := by
    dsimp [C0, C1]; ring
  linarith only [havg, hmul, hrew]

lemma low_arc_signed_error_integral_quartic_le (m : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 20000 ≤ (m : ℝ) * lam) :
    let V0 := V m lam
    let a := 9 * lam / 32
    V0 ^ ((3 : ℝ) / 2) *
      (∫ theta in (0 : ℝ)..a,
        2 * (1 - Real.cos theta) *
          (((6 / 5 : ℝ) * (9 / (24 * ((m : ℝ) * lam)) +
              (11 / 2 : ℝ) * Real.log ((m : ℝ) * lam) * (4 / (6 * ((m : ℝ) * lam)))) *
              (V0 ^ 2 * theta ^ 4) +
            (6 / 5 : ℝ) * (16 / (72 * ((m : ℝ) * lam))) * (V0 ^ 3 * theta ^ 6)) *
          Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2))) ≤ 12 / 25 := by
  dsimp only
  let V0 := V m lam
  let N := (m : ℝ) * lam
  let a := 9 * lam / 32
  let CE : ℝ := (6 / 5 : ℝ) * (9 / (24 * N) + (11 / 2 : ℝ) * Real.log N * (4 / (6 * N)))
  let CP : ℝ := (6 / 5 : ℝ) * (16 / (72 * N))
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hNpos : 0 < N := by linarith only [hN]
  have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by linarith only [hN])
  have hCE_nn : 0 ≤ CE := by dsimp [CE]; positivity
  have hCP_nn : 0 ≤ CP := by dsimp [CP]; positivity
  have hV_lo : (23 / 20 : ℝ) * (m : ℝ) / lam ≤ V0 :=
    variance_small_lower_eighth m lam hl hl8 (by linarith only [hN])
  have hV_pos : 0 < V0 := by
    have hm_pos : 0 < (m : ℝ) := by
      by_contra hle; push Not at hle
      have : N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hl.le
      linarith only [hN, this]
    have : 0 < (23 / 20 : ℝ) * (m : ℝ) / lam := by positivity
    linarith only [this, hV_lo]
  have hsqV_pos : 0 < Real.sqrt V0 := Real.sqrt_pos.mpr hV_pos
  have hV32 : V0 ^ ((3 : ℝ) / 2) = V0 * Real.sqrt V0 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hV_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  -- Pointwise bound 2*(1-cos theta) <= theta^2
  have hpw : ∀ theta ∈ uIcc (0 : ℝ) a,
      2 * (1 - Real.cos theta) *
        ((CE * (V0 ^ 2 * theta ^ 4) + CP * (V0 ^ 3 * theta ^ 6)) *
          Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)) ≤
      theta ^ 2 *
        ((CE * (V0 ^ 2 * theta ^ 4) + CP * (V0 ^ 3 * theta ^ 6)) *
          Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)) := by
    intro theta _
    have hcos : 2 * (1 - Real.cos theta) ≤ theta ^ 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := theta); linarith only [this]
    exact mul_le_mul_of_nonneg_right hcos (by positivity)
  have hint_le : (∫ theta in (0 : ℝ)..a,
        2 * (1 - Real.cos theta) *
          ((CE * (V0 ^ 2 * theta ^ 4) + CP * (V0 ^ 3 * theta ^ 6)) *
            Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2))) ≤
      ∫ theta in (0 : ℝ)..a,
        theta ^ 2 *
          ((CE * (V0 ^ 2 * theta ^ 4) + CP * (V0 ^ 3 * theta ^ 6)) *
            Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)) :=
    intervalIntegral.integral_mono_on ha0
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun theta h => hpw theta (by rwa [uIcc_of_le ha0]))
  -- Substitute s = sqrt(V0) * theta
  let g : ℝ → ℝ := fun s =>
    (CE * s ^ 6 + CP * s ^ 8) * Real.exp (-(4 / 15 : ℝ) * s ^ 2)
  have hsubst : V0 ^ ((3 : ℝ) / 2) *
      (∫ theta in (0 : ℝ)..a,
        theta ^ 2 *
          ((CE * (V0 ^ 2 * theta ^ 4) + CP * (V0 ^ 3 * theta ^ 6)) *
            Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2))) =
      ∫ s in (0 : ℝ)..(Real.sqrt V0 * a), g s := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := a)
      (c := Real.sqrt V0) g
    simp only [mul_zero] at hcomp
    have hinv : (∫ s in (0 : ℝ)..(Real.sqrt V0 * a), g s) =
        Real.sqrt V0 * ∫ theta in (0 : ℝ)..a, g (Real.sqrt V0 * theta) := by
      rw [hcomp hsqV_pos.ne', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsqV_pos.ne', one_mul]
    rw [hinv, hV32, mul_comm V0 (Real.sqrt V0), mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro theta _
    dsimp [g]
    have hsq : (Real.sqrt V0 * theta) ^ 2 = V0 * theta ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hV_pos.le]
    have h6 : (Real.sqrt V0 * theta) ^ 6 = V0 ^ 3 * theta ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hsq, mul_pow, ← pow_mul]
    have h8 : (Real.sqrt V0 * theta) ^ 8 = V0 ^ 4 * theta ^ 8 := by
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hsq, mul_pow, ← pow_mul]
    rw [hsq, h6, h8]; ring
  -- Extend integral from [0, sqrt(V0)*a] to Ioi 0
  have hg_int : IntegrableOn g (Ioi 0) := by
    have h1 : IntegrableOn (fun s => CE * (s ^ 6 * Real.exp (-(4 / 15 : ℝ) * s ^ 2))) (Ioi 0) :=
      (gauss_moment_integrable (by norm_num) 6).const_mul CE
    have h2 : IntegrableOn (fun s => CP * (s ^ 8 * Real.exp (-(4 / 15 : ℝ) * s ^ 2))) (Ioi 0) :=
      (gauss_moment_integrable (by norm_num) 8).const_mul CP
    refine (h1.add h2).congr_fun (fun s _ => by dsimp [g]; ring) measurableSet_Ioi
  have hs0_nn : 0 ≤ Real.sqrt V0 * a := mul_nonneg hsqV_pos.le ha0
  have hext : (∫ s in (0 : ℝ)..(Real.sqrt V0 * a), g s) ≤ ∫ s in Ioi (0 : ℝ), g s := by
    rw [intervalIntegral.integral_of_le hs0_nn]
    exact setIntegral_mono_set hg_int
      (ae_of_all _ (fun s => by dsimp [g]; positivity))
      (Filter.Eventually.of_forall (fun s hs => hs.1))
  have hg_eval : (∫ s in Ioi (0 : ℝ), g s) ≤ CE * 200 + CP * 2600 := by
    have hrew : (∫ s in Ioi (0 : ℝ), g s) =
        CE * (∫ s in Ioi (0 : ℝ), s ^ 6 * Real.exp (-(4 / 15 : ℝ) * s ^ 2)) +
        CP * (∫ s in Ioi (0 : ℝ), s ^ 8 * Real.exp (-(4 / 15 : ℝ) * s ^ 2)) := by
      have h1 : IntegrableOn (fun s => CE * (s ^ 6 * Real.exp (-(4 / 15 : ℝ) * s ^ 2))) (Ioi 0) :=
        (gauss_moment_integrable (by norm_num) 6).const_mul CE
      have h2 : IntegrableOn (fun s => CP * (s ^ 8 * Real.exp (-(4 / 15 : ℝ) * s ^ 2))) (Ioi 0) :=
        (gauss_moment_integrable (by norm_num) 8).const_mul CP
      rw [show (∫ s in Ioi (0 : ℝ), g s) =
            ∫ s in Ioi (0 : ℝ),
              (CE * (s ^ 6 * Real.exp (-(4 / 15 : ℝ) * s ^ 2)) +
               CP * (s ^ 8 * Real.exp (-(4 / 15 : ℝ) * s ^ 2))) by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro s _; dsimp [g]; ring,
        integral_add h1 h2, integral_const_mul, integral_const_mul]
    rw [hrew]
    exact add_le_add (mul_le_mul_of_nonneg_left gauss_moment_6_quartic hCE_nn)
      (mul_le_mul_of_nonneg_left gauss_moment_8_quartic hCP_nn)
  -- Numerical bound: CE * 200 + CP * 2600 <= 12 / 25 for N >= 20000
  have hnum : CE * 200 + CP * 2600 ≤ 12 / 25 := by
    have hlogN : Real.log N / N ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      have := log_le_div_2000 hN
      linarith only [this]
    have hinvN : 1 / N ≤ 1 / 20000 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hN
    have hCE_ub : CE ≤ (6 / 5 : ℝ) * (9 / (24 * 20000) + (11 / 2 : ℝ) * (1 / 2000) * (4 / 6)) := by
      dsimp [CE]
      have h1 : 9 / (24 * N) ≤ 9 / (24 * 20000) := by
        rw [show 9 / (24 * N) = (9 / 24) * (1 / N) by ring,
          show 9 / (24 * 20000 : ℝ) = (9 / 24) * (1 / 20000) by ring]
        exact mul_le_mul_of_nonneg_left hinvN (by norm_num)
      have h2 : (11 / 2 : ℝ) * Real.log N * (4 / (6 * N)) ≤ (11 / 2 : ℝ) * (1 / 2000) * (4 / 6) := by
        have hrew : (11 / 2 : ℝ) * Real.log N * (4 / (6 * N)) =
            (11 / 2 : ℝ) * (Real.log N / N) * (4 / 6) := by ring
        rw [hrew]
        linarith only [hlogN]
      linarith only [h1, h2]
    have hCP_ub : CP ≤ (6 / 5 : ℝ) * (16 / (72 * 20000)) := by
      dsimp [CP]
      rw [show 16 / (72 * N) = (16 / 72) * (1 / N) by ring,
        show 16 / (72 * 20000 : ℝ) = (16 / 72) * (1 / 20000) by ring]
      have := mul_le_mul_of_nonneg_left hinvN (by norm_num : (0 : ℝ) ≤ 16 / 72)
      linarith only [this]
    linarith only [hCE_ub, hCP_ub]
  have hmul_le := mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hV_pos.le ((3 : ℝ) / 2))
  rw [hsubst] at hmul_le
  exact hmul_le.trans (hext.trans (hg_eval.trans hnum))

lemma low_arc_gaussian_integral_lower_20k (m k : ℕ) (lam S : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 20000 ≤ (m : ℝ) * lam)
    (hS0 : 0 ≤ S) (hS5 : S ≤ 5)
    (hk : (k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - S / lam) :
    let d1 := Nat.log 2 m + 1
    let z := Real.exp (-lam)
    let V0 := V m lam
    let a := 9 * lam / 32
    (27 / 50 - 2 / 1000 : ℝ) ≤
      V0 ^ ((3 : ℝ) / 2) *
        (∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * mixGaussian d1 m z theta k) := by
  dsimp only
  let d1 := Nat.log 2 m + 1
  let z := Real.exp (-lam)
  let V0 := V m lam
  let N := (m : ℝ) * lam
  let a := 9 * lam / 32
  let s0 := Real.sqrt V0 * a
  have hz : 0 < z := Real.exp_pos _
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha_ub : a ≤ 9 / 256 := by dsimp [a]; linarith only [hl8]
  have hN128 : 128 ≤ N := by linarith only [hN]
  have hN20k : 20000 ≤ N := by linarith only [hN]
  have hV_lo : (23 / 20 : ℝ) * (m : ℝ) / lam ≤ V0 :=
    variance_small_lower_eighth m lam hl hl8 hN128
  have hV_pos : 0 < V0 := by
    have hm_pos : 0 < (m : ℝ) := by
      by_contra hle; push Not at hle
      have : N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hl.le
      linarith only [hN, this]
    have : 0 < (23 / 20 : ℝ) * (m : ℝ) / lam := by positivity
    linarith only [this, hV_lo]
  have hsqV_pos : 0 < Real.sqrt V0 := Real.sqrt_pos.mpr hV_pos
  have hV32 : V0 ^ ((3 : ℝ) / 2) = V0 * Real.sqrt V0 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hV_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs0_ge : 40 ≤ s0 := by
    have hsq : (40 : ℝ) ^ 2 ≤ s0 ^ 2 := by
      dsimp [s0, a]
      rw [mul_pow, Real.sq_sqrt hV_pos.le]
      have h1 : V0 * (9 * lam / 32) ^ 2 = (81 / 1024 : ℝ) * (lam ^ 2 * V0) := by ring
      rw [h1]
      have h2 : (23 / 20 : ℝ) * N ≤ lam ^ 2 * V0 := by
        have h3 := mul_le_mul_of_nonneg_left hV_lo (sq_nonneg lam)
        have hrew : lam ^ 2 * ((23 / 20 : ℝ) * (m : ℝ) / lam) = (23 / 20 : ℝ) * N := by
          dsimp [N]; field_simp [hl.ne']
        linarith only [h3, hrew]
      linarith only [h2, hN]
    nlinarith only [hsq, show 0 ≤ s0 by dsimp [s0]; positivity]
  have hVref : V0 = refVariance d1 m z := (refVariance_eq_V m lam).symm
  have hres35 : (3 / 5 : ℝ) * V0 ≤ varianceReserve d1 m z := by
    have h := varianceReserve_ge_three_fifths m lam hl hl8 hN128
    rwa [refVariance_eq_V] at h
  -- Pointwise |mixGaussian| <= exp(-(3/10) * V0 * theta^2)
  have hmix_abs : ∀ theta : ℝ,
      |mixGaussian d1 m z theta k| ≤ Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2) := by
    intro theta
    have hpath : ∀ l, CapOK d1 m l →
        |shiftedGaussian (actualBits d1 m z l) theta (k : ℝ)| ≤
          Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2) := by
      intro l hcap
      unfold shiftedGaussian
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcos : |Real.cos ((bitsMean (actualBits d1 m z l) - (k : ℝ)) * theta)| ≤ 1 :=
        Real.abs_cos_le_one _
      have hvar : (3 / 5 : ℝ) * V0 ≤ bitsVariance (actualBits d1 m z l) :=
        hres35.trans (actual_variance_ge_reserve d1 m z l hcap)
      have hexp : Real.exp (-(bitsVariance (actualBits d1 m z l) * theta ^ 2 / 2)) ≤
          Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hvar, sq_nonneg theta]
      calc _ ≤ 1 * Real.exp (-(bitsVariance (actualBits d1 m z l) * theta ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hcos (Real.exp_pos _).le
        _ = Real.exp (-(bitsVariance (actualBits d1 m z l) * theta ^ 2 / 2)) := one_mul _
        _ ≤ Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2) := hexp
    let B := Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2)
    have hhi := joint_mono_cap d1 m m 0 le_rfl z hz.le _ (fun _ => B)
      (fun l hl => (le_abs_self _).trans (hpath l hl))
    rw [joint_const d1 m m 0 le_rfl z hz.le B] at hhi
    have hlo := joint_mono_cap d1 m m 0 le_rfl z hz.le (fun _ => -B) _
      (fun l hl => (abs_le.mp (hpath l hl)).1)
    rw [joint_const d1 m m 0 le_rfl z hz.le (-B)] at hlo
    exact abs_le.mpr ⟨hlo, hhi⟩
  -- Continuity of mixGaussian (finite linear combination of continuous shiftedGaussians)
  have hmix_cont : Continuous (fun theta => mixGaussian d1 m z theta k) :=
    continuous_jointExpect d1 m m 0 z
      (fun t l => shiftedGaussian (actualBits d1 m z l) t (k : ℝ))
      (fun l => by unfold shiftedGaussian; fun_prop)
  -- Split 2*(1-cos theta) * mixGaussian >= theta^2 * mixGaussian - (1/9000) * theta^2 * exp(-(3/10) * V0 * theta^2)
  have hpw : ∀ theta ∈ uIcc (0 : ℝ) a,
      theta ^ 2 * mixGaussian d1 m z theta k -
        (1 / 9000 : ℝ) * theta ^ 2 * Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2) ≤
      2 * (1 - Real.cos theta) * mixGaussian d1 m z theta k := by
    intro theta hmem
    rw [uIcc_of_le ha0] at hmem
    have hdef := quad_sub_two_one_sub_cos_bounds theta
    have ht_sq : theta ^ 2 ≤ (9 / 256 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hmem.1 (hmem.2.trans ha_ub) 2
    have hdef_le : theta ^ 2 - 2 * (1 - Real.cos theta) ≤ (1 / 9000 : ℝ) * theta ^ 2 := by
      have h4 : theta ^ 4 / 12 = (theta ^ 2 / 12) * theta ^ 2 := by ring
      have hcoef : theta ^ 2 / 12 ≤ 1 / 9000 := by linarith only [ht_sq]
      have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg theta)
      linarith only [hdef.2, h4, this]
    have hdiff : (theta ^ 2 - 2 * (1 - Real.cos theta)) * mixGaussian d1 m z theta k ≤
        (1 / 9000 : ℝ) * theta ^ 2 * Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2) := by
      have h1 : (theta ^ 2 - 2 * (1 - Real.cos theta)) * mixGaussian d1 m z theta k ≤
          (theta ^ 2 - 2 * (1 - Real.cos theta)) * |mixGaussian d1 m z theta k| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hdef.1
      have h2 : (theta ^ 2 - 2 * (1 - Real.cos theta)) * |mixGaussian d1 m z theta k| ≤
          ((1 / 9000 : ℝ) * theta ^ 2) * Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2) :=
        mul_le_mul hdef_le (hmix_abs theta) (abs_nonneg _) (by positivity)
      exact h1.trans h2
    linarith only [hdiff]
  have hint_le : (∫ theta in (0 : ℝ)..a,
        (theta ^ 2 * mixGaussian d1 m z theta k -
          (1 / 9000 : ℝ) * theta ^ 2 * Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2))) ≤
      ∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * mixGaussian d1 m z theta k :=
    intervalIntegral.integral_mono_on ha0
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun theta h => hpw theta (by rwa [uIcc_of_le ha0]))
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at hint_le
  -- Bound the cosine-defect integral <= 1/1000
  have hdef_int : V0 ^ ((3 : ℝ) / 2) *
      (∫ theta in (0 : ℝ)..a,
        (1 / 9000 : ℝ) * theta ^ 2 * Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2)) ≤ 1 / 1000 := by
    let g2 : ℝ → ℝ := fun s => (1 / 9000 : ℝ) * s ^ 2 * Real.exp (-(3 / 10 : ℝ) * s ^ 2)
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := a)
      (c := Real.sqrt V0) g2
    simp only [mul_zero] at hcomp
    have hsubst : V0 ^ ((3 : ℝ) / 2) *
        (∫ theta in (0 : ℝ)..a,
          (1 / 9000 : ℝ) * theta ^ 2 * Real.exp (-(3 / 10 : ℝ) * V0 * theta ^ 2)) =
        ∫ s in (0 : ℝ)..s0, g2 s := by
      have hinv : (∫ s in (0 : ℝ)..s0, g2 s) =
          Real.sqrt V0 * ∫ theta in (0 : ℝ)..a, g2 (Real.sqrt V0 * theta) := by
        dsimp [s0]; rw [hcomp hsqV_pos.ne', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsqV_pos.ne', one_mul]
      rw [hinv, hV32, mul_comm V0 (Real.sqrt V0), mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro theta _
      dsimp [g2]
      rw [mul_pow, Real.sq_sqrt hV_pos.le]; ring
    rw [hsubst, intervalIntegral.integral_of_le (show 0 ≤ s0 by linarith only [hs0_ge])]
    have hg2_int : IntegrableOn g2 (Ioi 0) := by
      have h : IntegrableOn (fun s : ℝ => (1 / 9000 : ℝ) * (s ^ 2 * Real.exp (-(3 / 10 : ℝ) * s ^ 2))) (Ioi 0) :=
        (gauss_moment_integrable (by norm_num : (0 : ℝ) < 3 / 10) 2).const_mul (1 / 9000 : ℝ)
      exact h.congr_fun (fun s _ => by dsimp [g2]; ring) measurableSet_Ioi
    have hmono : (∫ s in Ioc (0 : ℝ) s0, g2 s) ≤ ∫ s in Ioi (0 : ℝ), g2 s :=
      setIntegral_mono_set hg2_int (ae_of_all _ (fun s => by dsimp [g2]; positivity))
        (Filter.Eventually.of_forall (fun s hs => hs.1))
    have heval : (∫ s in Ioi (0 : ℝ), g2 s) =
        (1 / 9000 : ℝ) * ((5 / 3 : ℝ) * (Real.sqrt (10 * Real.pi / 3) / 2)) := by
      have hrew : (∫ s in Ioi (0 : ℝ), g2 s) =
          (1 / 9000 : ℝ) * ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-(3 / 10 : ℝ) * s ^ 2) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s _; dsimp [g2]; ring
      rw [hrew, gauss_moment_step (by norm_num : (0 : ℝ) < 3 / 10) 0, gauss_moment_0]
      have hdiv : Real.pi / (3 / 10 : ℝ) = 10 * Real.pi / 3 := by ring
      rw [hdiv]; ring
    have hsqrt : Real.sqrt (10 * Real.pi / 3) ≤ 4 := by
      have hpi : 10 * Real.pi / 3 ≤ 4 ^ 2 := by linarith [Real.pi_lt_four]
      calc Real.sqrt (10 * Real.pi / 3) ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt hpi
        _ = 4 := Real.sqrt_sq (by norm_num)
    linarith only [hmono, heval, hsqrt]
  -- Evaluate main integral: V0^(3/2) * ∫_0^a theta^2 * mixGaussian = ∫_0^s0 normalizedCurve
  have hmain_eq : V0 ^ ((3 : ℝ) / 2) *
      (∫ theta in (0 : ℝ)..a, theta ^ 2 * mixGaussian d1 m z theta k) =
      ∫ s in (0 : ℝ)..s0, normalizedCurve d1 m z V0 k s := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := a)
      (c := Real.sqrt V0) (normalizedCurve d1 m z V0 k)
    simp only [mul_zero] at hcomp
    have hinv : (∫ s in (0 : ℝ)..s0, normalizedCurve d1 m z V0 k s) =
        Real.sqrt V0 * ∫ theta in (0 : ℝ)..a, normalizedCurve d1 m z V0 k (Real.sqrt V0 * theta) := by
      dsimp [s0]; rw [hcomp hsqV_pos.ne', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsqV_pos.ne', one_mul]
    rw [hinv, hV32, mul_comm V0 (Real.sqrt V0), mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro theta _
    -- normalizedCurve d1 m z V0 k (sqrt V0 * theta) = V0 * theta^2 * mixGaussian d1 m z theta k
    unfold normalizedCurve mixGaussian
    have hpt : ∀ l, CapOK d1 m l →
        gc (normalizedA d1 m z V0 l / 2) (normalizedB d1 m z V0 k l) 2 (Real.sqrt V0 * theta) =
        V0 * theta ^ 2 * shiftedGaussian (actualBits d1 m z l) theta (k : ℝ) := by
      intro l _
      unfold gc normalizedA normalizedB shiftedGaussian
      have hsq : (Real.sqrt V0 * theta) ^ 2 = V0 * theta ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hV_pos.le]
      have hexp : Real.exp (-(bitsVariance (actualBits d1 m z l) / V0 / 2) * (Real.sqrt V0 * theta) ^ 2) =
          Real.exp (-(bitsVariance (actualBits d1 m z l) * theta ^ 2 / 2)) := by
        congr 1; rw [hsq]; field_simp [hV_pos.ne']
      have hcos : Real.cos ((bitsMean (actualBits d1 m z l) - (k : ℝ)) / Real.sqrt V0 *
          (Real.sqrt V0 * theta)) = Real.cos ((bitsMean (actualBits d1 m z l) - (k : ℝ)) * theta) := by
        congr 1; field_simp [hsqV_pos.ne']
      rw [hexp, hcos, hsq]; ring
    have hlin : jointExpect d1 m m 0 z
        (fun l => V0 * theta ^ 2 * shiftedGaussian (actualBits d1 m z l) theta (k : ℝ)) =
        V0 * theta ^ 2 * jointExpect d1 m m 0 z
          (fun l => shiftedGaussian (actualBits d1 m z l) theta (k : ℝ)) := by
      have heq : (fun l => V0 * theta ^ 2 * shiftedGaussian (actualBits d1 m z l) theta (k : ℝ)) =
          (fun l => (V0 * theta ^ 2) * shiftedGaussian (actualBits d1 m z l) theta (k : ℝ) +
            0 * (fun _ => (0 : ℝ)) l + 0) := by funext l; ring
      rw [heq, joint_linear d1 m m 0 le_rfl z hz.le]; ring
    dsimp only
    rw [← mul_assoc, ← hlin]
    apply le_antisymm
    · exact joint_mono_cap d1 m m 0 le_rfl z hz.le _ _ (fun l hl => (hpt l hl).ge)
    · exact joint_mono_cap d1 m m 0 le_rfl z hz.le _ _ (fun l hl => (hpt l hl).le)
  -- Split ∫_{Ioi 0} normalizedCurve = ∫_0^s0 + ∫_{Ioi s0}
  have hnc_int : IntegrableOn (normalizedCurve d1 m z V0 k) (Ioi 0) := by
    have hdom : IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-(3 / 10 : ℝ) * s ^ 2)) (Ioi 0) :=
      gauss_moment_integrable (by norm_num) 2
    have hcont : Continuous (normalizedCurve d1 m z V0 k) := by
      have hrew : normalizedCurve d1 m z V0 k =
          fun s => s ^ 2 * mixGaussian d1 m z (s / Real.sqrt V0) k := by
        funext s
        unfold normalizedCurve mixGaussian
        have hpt : ∀ l, CapOK d1 m l →
            gc (normalizedA d1 m z V0 l / 2) (normalizedB d1 m z V0 k l) 2 s =
            s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ) := by
          intro l _
          unfold gc normalizedA normalizedB shiftedGaussian
          have hexp : Real.exp (-(bitsVariance (actualBits d1 m z l) / V0 / 2) * s ^ 2) =
              Real.exp (-(bitsVariance (actualBits d1 m z l) * (s / Real.sqrt V0) ^ 2 / 2)) := by
            congr 1; rw [div_pow, Real.sq_sqrt hV_pos.le]; field_simp [hV_pos.ne']
          have hcos : Real.cos ((bitsMean (actualBits d1 m z l) - (k : ℝ)) / Real.sqrt V0 * s) =
              Real.cos ((bitsMean (actualBits d1 m z l) - (k : ℝ)) * (s / Real.sqrt V0)) := by
            congr 1; field_simp [hsqV_pos.ne']
          rw [hexp, hcos]; ring
        have hlin : jointExpect d1 m m 0 z
            (fun l => s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ)) =
            s ^ 2 * jointExpect d1 m m 0 z
              (fun l => shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ)) := by
          have heq : (fun l => s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ)) =
              (fun l => s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ) +
                0 * (fun _ => (0 : ℝ)) l + 0) := by funext l; ring
          rw [heq, joint_linear d1 m m 0 le_rfl z hz.le]; ring
        rw [← hlin]
        apply le_antisymm
        · exact joint_mono_cap d1 m m 0 le_rfl z hz.le _ _ (fun l hl => (hpt l hl).le)
        · exact joint_mono_cap d1 m m 0 le_rfl z hz.le _ _ (fun l hl => (hpt l hl).ge)
      rw [hrew]
      exact (continuous_pow 2).mul (hmix_cont.comp (continuous_id.div_const _))
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ (fun s => ?_))
    rw [Real.norm_eq_abs]
    have hrew : normalizedCurve d1 m z V0 k s =
        s ^ 2 * mixGaussian d1 m z (s / Real.sqrt V0) k := by
      unfold normalizedCurve mixGaussian
      have hpt : ∀ l, CapOK d1 m l →
          gc (normalizedA d1 m z V0 l / 2) (normalizedB d1 m z V0 k l) 2 s =
          s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ) := by
        intro l _
        unfold gc normalizedA normalizedB shiftedGaussian
        have hexp : Real.exp (-(bitsVariance (actualBits d1 m z l) / V0 / 2) * s ^ 2) =
            Real.exp (-(bitsVariance (actualBits d1 m z l) * (s / Real.sqrt V0) ^ 2 / 2)) := by
          congr 1; rw [div_pow, Real.sq_sqrt hV_pos.le]; field_simp [hV_pos.ne']
        have hcos : Real.cos ((bitsMean (actualBits d1 m z l) - (k : ℝ)) / Real.sqrt V0 * s) =
            Real.cos ((bitsMean (actualBits d1 m z l) - (k : ℝ)) * (s / Real.sqrt V0)) := by
          congr 1; field_simp [hsqV_pos.ne']
        rw [hexp, hcos]; ring
      have hlin : jointExpect d1 m m 0 z
          (fun l => s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ)) =
          s ^ 2 * jointExpect d1 m m 0 z
            (fun l => shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ)) := by
        have heq : (fun l => s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ)) =
            (fun l => s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ) +
              0 * (fun _ => (0 : ℝ)) l + 0) := by funext l; ring
        rw [heq, joint_linear d1 m m 0 le_rfl z hz.le]; ring
      rw [← hlin]
      apply le_antisymm
      · exact joint_mono_cap d1 m m 0 le_rfl z hz.le _ _ (fun l hl => (hpt l hl).le)
      · exact joint_mono_cap d1 m m 0 le_rfl z hz.le _ _ (fun l hl => (hpt l hl).ge)
    rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg s)]
    have hma := hmix_abs (s / Real.sqrt V0)
    have hsq : -(3 / 10 : ℝ) * V0 * (s / Real.sqrt V0) ^ 2 = -(3 / 10 : ℝ) * s ^ 2 := by
      rw [div_pow, Real.sq_sqrt hV_pos.le]; field_simp [hV_pos.ne']
    rw [hsq] at hma
    exact mul_le_mul_of_nonneg_left hma (sq_nonneg s)
  have hsplit_Ioi : (∫ s in Ioi (0 : ℝ), normalizedCurve d1 m z V0 k s) =
      (∫ s in (0 : ℝ)..s0, normalizedCurve d1 m z V0 k s) +
      (∫ s in Ioi s0, normalizedCurve d1 m z V0 k s) := by
    have hs0_nn : 0 ≤ s0 := by linarith only [hs0_ge]
    rw [intervalIntegral.integral_of_le hs0_nn,
      ← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hnc_int.mono_set Ioc_subset_Ioi_self)
        (hnc_int.mono_set (Ioi_subset_Ioi hs0_nn)),
      Set.Ioc_union_Ioi_eq_Ioi hs0_nn]
  have htail_le : (∫ s in Ioi s0, normalizedCurve d1 m z V0 k s) ≤ 1 / 1000 := by
    have h1 : (∫ s in Ioi s0, normalizedCurve d1 m z V0 k s) ≤
        ∫ s in Ioi s0, s ^ 2 * Real.exp (-(3 / 10 : ℝ) * s ^ 2) := by
      apply setIntegral_mono_on (hnc_int.mono_set (Ioi_subset_Ioi (by linarith only [hs0_ge])))
        ((gauss_moment_integrable (by norm_num) 2).mono_set (Ioi_subset_Ioi (by linarith only [hs0_ge])))
        measurableSet_Ioi
      intro s _
      have hrew : normalizedCurve d1 m z V0 k s =
          s ^ 2 * mixGaussian d1 m z (s / Real.sqrt V0) k := by
        unfold normalizedCurve mixGaussian
        have hpt : ∀ l, CapOK d1 m l →
            gc (normalizedA d1 m z V0 l / 2) (normalizedB d1 m z V0 k l) 2 s =
            s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ) := by
          intro l _
          unfold gc normalizedA normalizedB shiftedGaussian
          have hexp : Real.exp (-(bitsVariance (actualBits d1 m z l) / V0 / 2) * s ^ 2) =
              Real.exp (-(bitsVariance (actualBits d1 m z l) * (s / Real.sqrt V0) ^ 2 / 2)) := by
            congr 1; rw [div_pow, Real.sq_sqrt hV_pos.le]; field_simp [hV_pos.ne']
          have hcos : Real.cos ((bitsMean (actualBits d1 m z l) - (k : ℝ)) / Real.sqrt V0 * s) =
              Real.cos ((bitsMean (actualBits d1 m z l) - (k : ℝ)) * (s / Real.sqrt V0)) := by
            congr 1; field_simp [hsqV_pos.ne']
          rw [hexp, hcos]; ring
        have hlin : jointExpect d1 m m 0 z
            (fun l => s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ)) =
            s ^ 2 * jointExpect d1 m m 0 z
              (fun l => shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ)) := by
          have heq : (fun l => s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ)) =
              (fun l => s ^ 2 * shiftedGaussian (actualBits d1 m z l) (s / Real.sqrt V0) (k : ℝ) +
                0 * (fun _ => (0 : ℝ)) l + 0) := by funext l; ring
          rw [heq, joint_linear d1 m m 0 le_rfl z hz.le]; ring
        rw [← hlin]
        apply le_antisymm
        · exact joint_mono_cap d1 m m 0 le_rfl z hz.le _ _ (fun l hl => (hpt l hl).le)
        · exact joint_mono_cap d1 m m 0 le_rfl z hz.le _ _ (fun l hl => (hpt l hl).ge)
      rw [hrew]
      have hma := (le_abs_self _).trans (hmix_abs (s / Real.sqrt V0))
      have hsq : -(3 / 10 : ℝ) * V0 * (s / Real.sqrt V0) ^ 2 = -(3 / 10 : ℝ) * s ^ 2 := by
        rw [div_pow, Real.sq_sqrt hV_pos.le]; field_simp [hV_pos.ne']
      rw [hsq] at hma
      exact mul_le_mul_of_nonneg_left hma (sq_nonneg s)
    exact h1.trans (gauss_tail_three_tenths hs0_ge)
  -- Lower bound on full Gaussian integral: >= sqrt(pi/2) * (9/20) >= (6/5) * (9/20) = 27/50
  have hfull_lo : (27 / 50 : ℝ) ≤ ∫ s in Ioi (0 : ℝ), normalizedCurve d1 m z V0 k s := by
    have hg1 := actual_gaussian_integral_lower_three_fifths d1 m z V0 k hz.le hV_pos hVref hres35
    have hscore := gaussianScore3_lower_unbounded m k lam S hl hl8 hN20k hS0 hS5 hk
    have hsqrt_pi : (6 / 5 : ℝ) ≤ Real.sqrt (Real.pi / 2) := by
      have hpi : (6 / 5 : ℝ) ^ 2 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
      calc (6 / 5 : ℝ) = Real.sqrt ((6 / 5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_le_sqrt hpi
    have hprod := mul_le_mul hsqrt_pi hscore (by norm_num) (Real.sqrt_nonneg _)
    linarith only [hg1, hprod]
  have hmul_le := mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hV_pos.le ((3 : ℝ) / 2))
  rw [mul_sub, hmain_eq] at hmul_le
  linarith only [hmul_le, hdef_int, hsplit_Ioi, htail_le, hfull_lo]

theorem unconditional_outer_curvature_pos_20k (m k : ℕ) (lam S : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 20000 ≤ (m : ℝ) * lam)
    (hS0 : 0 ≤ S) (hS5 : S ≤ 5)
    (hk : (k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - S / lam) :
    0 ≤ ∫ theta in (0 : ℝ)..Real.pi,
      2 * (1 - Real.cos theta) *
        jointPhase (Nat.log 2 m + 1) m (Real.exp (-lam)) k theta := by
  let d := Nat.log 2 m
  let d1 := d + 1
  let z := Real.exp (-lam)
  let V0 := V m lam
  let a := 9 * lam / 32
  have hm_lt : m < 2 ^ d1 := Nat.lt_pow_succ_log_self (by norm_num) m
  have hz : 0 < z := Real.exp_pos _
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha14 : a ≤ 1 / 4 := by dsimp [a]; linarith only [hl8]
  have h14pi : (1 / 4 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hm_ge : 8192 ≤ m := by
    have hm_r : (160000 : ℝ) ≤ (m : ℝ) := by nlinarith only [hN, hl8]
    have hm_n : (8192 : ℝ) ≤ (m : ℝ) := by linarith only [hm_r]
    exact_mod_cast hm_n
  have hV_lo : (23 / 20 : ℝ) * (m : ℝ) / lam ≤ V0 :=
    variance_small_lower_eighth m lam hl hl8 (by linarith only [hN])
  have hV_pos : 0 < V0 := by
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have : 0 < (23 / 20 : ℝ) * (m : ℝ) / lam := by positivity
    linarith only [this, hV_lo]
  have hV32_pos : 0 < V0 ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hV_pos _
  -- Continuity of jointPhase (= ExactFourier.phase)
  have hjp_cont : Continuous (fun theta => jointPhase d1 m z k theta) := by
    have heq : (fun theta => jointPhase d1 m z k theta) =
        (fun theta => ExactFourier.phase (numB (2 * m)) z k theta) := by
      funext theta; exact jointPhase_eq d1 m hm_lt z hz.le k theta
    rw [heq]
    unfold ExactFourier.phase
    apply continuous_finsetSum
    intro j _
    fun_prop
  -- Continuity of mixGaussian
  have hmix_cont : Continuous (fun theta => mixGaussian d1 m z theta k) :=
    continuous_jointExpect d1 m m 0 z
      (fun t l => shiftedGaussian (actualBits d1 m z l) t (k : ℝ))
      (fun l => by unfold shiftedGaussian; fun_prop)
  -- Split integral into [0, a] + [a, 1/4] + [1/4, pi]
  have hsplit : (∫ theta in (0 : ℝ)..Real.pi,
        2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) =
      (∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) +
      (∫ theta in a..(1 / 4 : ℝ), 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) +
      (∫ theta in (1 / 4 : ℝ)..Real.pi, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) := by
    have hint_jp : ∀ u v : ℝ, IntervalIntegrable
        (fun theta => 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) volume u v :=
      fun u v => Continuous.intervalIntegrable (by fun_prop) u v
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_jp 0 a) (hint_jp a (1 / 4))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_jp 0 (1 / 4)) (hint_jp (1 / 4) Real.pi)
    rw [← h1] at h2
    exact h2.symm
  -- 1. Low-arc [0, a] lower bound
  have hlow : (26 / 50 - 482 / 1000 : ℝ) ≤
      V0 ^ ((3 : ℝ) / 2) *
        (∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) := by
    let Ebound : ℝ → ℝ := fun theta =>
      ((6 / 5 : ℝ) * (9 / (24 * ((m : ℝ) * lam)) +
          (11 / 2 : ℝ) * Real.log ((m : ℝ) * lam) * (4 / (6 * ((m : ℝ) * lam)))) *
          (V0 ^ 2 * theta ^ 4) +
        (6 / 5 : ℝ) * (16 / (72 * ((m : ℝ) * lam))) * (V0 ^ 3 * theta ^ 6)) *
      Real.exp (-(4 / 15 : ℝ) * V0 * theta ^ 2)
    have hpw : ∀ theta ∈ uIcc (0 : ℝ) a,
        2 * (1 - Real.cos theta) * (mixGaussian d1 m z theta k - Ebound theta) ≤
        2 * (1 - Real.cos theta) * jointPhase d1 m z k theta := by
      intro theta hmem
      rw [uIcc_of_le ha0] at hmem
      have hsrc := actual_source_signed_lower_shift d m lam S theta k hm_lt hl hS5 hmem.1 hmem.2 hk
      rw [← jointPhase_eq d1 m hm_lt z hz.le k theta] at hsrc
      have herr := joint_signedPathErrorS_quartic_le m lam S theta hl hl8 hN hS0 hmem.1 hmem.2
      have hdiff : mixGaussian d1 m z theta k - Ebound theta ≤ jointPhase d1 m z k theta := by
        dsimp only [Ebound] at *
        linarith only [hsrc, herr]
      exact mul_le_mul_of_nonneg_left hdiff
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr (Real.cos_le_one theta)))
    have hint_le : (∫ theta in (0 : ℝ)..a,
          2 * (1 - Real.cos theta) * (mixGaussian d1 m z theta k - Ebound theta)) ≤
        ∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta :=
      intervalIntegral.integral_mono_on ha0
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun theta h => hpw theta (by rwa [uIcc_of_le ha0]))
    have hsub_eq : (∫ theta in (0 : ℝ)..a,
          2 * (1 - Real.cos theta) * (mixGaussian d1 m z theta k - Ebound theta)) =
        (∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * mixGaussian d1 m z theta k) -
        (∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * Ebound theta) := by
      rw [← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      apply intervalIntegral.integral_congr
      intro theta _; ring
    rw [hsub_eq] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le hV32_pos.le
    rw [mul_sub] at hmul
    have hg := low_arc_gaussian_integral_lower_20k m k lam S hl hl8 hN hS0 hS5 hk
    have he := low_arc_signed_error_integral_quartic_le m lam hl hl8 hN
    linarith only [hmul, hg, he]
  -- 2. Mid-arc [a, 1/4] lower bound
  have hmid : -(1 / 1000 : ℝ) ≤
      V0 ^ ((3 : ℝ) / 2) *
        (∫ theta in a..(1 / 4 : ℝ), 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) := by
    have hpw : ∀ theta ∈ uIcc a (1 / 4 : ℝ),
        -(2 * (1 - Real.cos theta) * Real.exp (-(m : ℝ) * theta / 180 + 1 / 360)) ≤
        2 * (1 - Real.cos theta) * jointPhase d1 m z k theta := by
      intro theta hmem
      rw [uIcc_of_le ha14] at hmem
      dsimp only [a] at hmem
      have hmb := mid_arc_phase_bound m k lam theta hl (by linarith only [hN]) hmem.1 hmem.2
      rw [← jointPhase_eq d1 m hm_lt z hz.le k theta] at hmb
      have hlo := (abs_le.mp hmb).1
      have h1 := mul_le_mul_of_nonneg_left hlo
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr (Real.cos_le_one theta)))
      linarith only [h1]
    have hint_le : (∫ theta in a..(1 / 4 : ℝ),
          -(2 * (1 - Real.cos theta) * Real.exp (-(m : ℝ) * theta / 180 + 1 / 360))) ≤
        ∫ theta in a..(1 / 4 : ℝ), 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta :=
      intervalIntegral.integral_mono_on ha14
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun theta h => hpw theta (by rwa [uIcc_of_le ha14]))
    rw [intervalIntegral.integral_neg] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le hV32_pos.le
    have hmb_int := mid_arc_integral_bound_20k m lam hl hl8 hN
    linarith only [hmul, hmb_int]
  -- 3. High-arc [1/4, pi] lower bound
  have hhigh : -(1 / 1000 : ℝ) ≤
      V0 ^ ((3 : ℝ) / 2) *
        (∫ theta in (1 / 4 : ℝ)..Real.pi, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) := by
    have hpw : ∀ theta ∈ uIcc (1 / 4 : ℝ) Real.pi,
        -(2 * (1 - Real.cos theta) * (2 * Real.exp (-(m : ℝ) / 200))) ≤
        2 * (1 - Real.cos theta) * jointPhase d1 m z k theta := by
      intro theta hmem
      rw [uIcc_of_le h14pi] at hmem
      have hhb := high_arc_phase_bound m k lam theta hl hl8 hm_ge hmem.1 hmem.2
      rw [← jointPhase_eq d1 m hm_lt z hz.le k theta] at hhb
      have hlo := (abs_le.mp hhb).1
      have h1 := mul_le_mul_of_nonneg_left hlo
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr (Real.cos_le_one theta)))
      linarith only [h1]
    have hint_le : (∫ theta in (1 / 4 : ℝ)..Real.pi,
          -(2 * (1 - Real.cos theta) * (2 * Real.exp (-(m : ℝ) / 200)))) ≤
        ∫ theta in (1 / 4 : ℝ)..Real.pi, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta :=
      intervalIntegral.integral_mono_on h14pi
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun theta h => hpw theta (by rwa [uIcc_of_le h14pi]))
    rw [intervalIntegral.integral_neg] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le hV32_pos.le
    have hhb_int := high_arc_integral_bound_20k m lam hl hl8 hN
    linarith only [hmul, hhb_int]
  -- All three arcs have a positive normalized curvature margin.
  have htot : 0 ≤ V0 ^ ((3 : ℝ) / 2) *
      (∫ theta in (0 : ℝ)..Real.pi, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) := by
    rw [hsplit, mul_add, mul_add]
    linarith only [hlow, hmid, hhigh]
  exact nonneg_of_mul_nonneg_right htot hV32_pos

/-- **MAIN THEOREM 2 (Unconditional Source-Level Log-Concavity on `numB (2 * m)` — Unbounded `N`)**:
Directly proves `(numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) <= (numB (2 * m)).coeff k ^ 2`
for all `0 < lam <= 1/8`, `m * lam >= 20000`, `0 <= S <= 5`, `1 <= k`, with
`(k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - S / lam`. -/
theorem unconditional_outer_lc_20k (m k : ℕ) (lam S : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 20000 ≤ (m : ℝ) * lam)
    (hS0 : 0 ≤ S) (hS5 : S ≤ 5) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - S / lam) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
      (numB (2 * m)).coeff k ^ 2 := by
  exact source_lc_of_joint_integral (Nat.log 2 m + 1) m
    (Nat.lt_pow_succ_log_self (by norm_num) m)
    (Real.exp (-lam)) (Real.exp_pos _) k hk1
    (unconditional_outer_curvature_pos_20k m k lam S hl hl8 hN hS0 hS5 hk)

#print axioms unconditional_outer_curvature_pos_20k
#print axioms unconditional_outer_lc_20k
end
end Swarm.BBFM7.GlobalQuarticDamping
