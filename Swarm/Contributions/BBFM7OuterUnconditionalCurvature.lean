import Mathlib.Analysis.Real.Pi.Bounds
import Swarm.Contributions.BBFM7OuterFourierDamping

/-! Unconditional outer-region Fourier curvature positivity and log-concavity
for the literal binary numerator polynomial `numB (2 * m)` across the entire
unbounded small-tilt regime `0 < lam <= 1/8`, `m * lam >= 100000`, `0 <= S <= 5`.

This module closes the entire analytical chain from the literal binary-splitting
path law (`jointExpect`), centered Bernoulli product (`actualBits`), and exact
Fourier inversion integral (`ExactFourier.phase`) to unconditional log-concavity
`(numB (2*m)).coeff (k-1) * (numB (2*m)).coeff (k+1) <= (numB (2*m)).coeff k ^ 2`
with zero unproved moment, damping, or positivity assumptions. -/

open Finset Polynomial BinaryResearch MeasureTheory Set
open scoped BigOperators Interval

namespace Swarm.BBFM7.OuterUnconditionalCurvature

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.OneSided RetainedFourier.SourceTaylor
open RetainedFourier.LogisticSigns
open ActualSignedArc128
open ReferenceVariance ExactShiftedGaussian ActualGaussianIntegral
open OuterReferenceMoments OuterDependentMoments OuterFourierDamping

noncomputable section

/-- Generalized signed path error for arbitrary saddle shift `S` (covering `0 <= S <= 5`). -/
def signedPathErrorS (d m : ℕ) (lam S theta : ℝ) (l : ℕ → ℕ) : ℝ :=
  let z := Real.exp (-lam)
  let fs := signedFactors (actualBits d m z l) theta
  retained 1 fs * sumE fs + retained 2 fs * pairI fs +
    (theta / lam) * max 0 (lam * meanLoss d z l - S) * (retained 1 fs * sumI fs)

/-- Generalized pathwise signed low-arc lower bound for any shift `S <= 5` on `theta <= 9*lam/32`. -/
theorem actual_path_signed_lower_shift (d m : ℕ) (lam S theta : ℝ) (k : ℕ)
    (l : ℕ → ℕ) (hlam : 0 < lam) (hS5 : S ≤ 5) (ht : 0 ≤ theta)
    (ht1 : theta ≤ 9 * lam / 32) (hcap : CapOK (d + 1) m l)
    (hk : (k : ℝ) = refMean (d + 1) m (Real.exp (-lam)) - S / lam) :
    shiftedGaussian (actualBits (d + 1) m (Real.exp (-lam)) l) theta (k : ℝ) -
      signedPathErrorS (d + 1) m lam S theta l ≤
      (centerFactor k theta * charProduct (d + 1) m (Real.exp (-lam))
        (centeredPoint (Real.exp (-lam)) theta) l).re := by
  let z := Real.exp (-lam)
  let bs := actualBits (d + 1) m z l
  let fs := signedFactors bs theta
  let X := lam * meanLoss (d + 1) z l
  let phase := (bitsMean bs - (k : ℝ)) * theta
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hX : 0 ≤ X := mul_nonneg hlam.le (meanLoss_nonneg _ _ hz hz1 l)
  have hsign : ∀ a ∈ fs, Valid a ∧ 0 ≤ a.re ∧ a.im ≤ 0 :=
    actual_valid_signed d m lam theta l hlam ht ht1
  have hv : ∀ a ∈ fs, Valid a := fun a ha => (hsign a ha).1
  have hs : ∀ a ∈ fs, 0 ≤ a.re ∧ a.im ≤ 0 := fun a ha => (hsign a ha).2
  have hphase : phase = (S - X) * (theta / lam) := by
    dsimp [phase, X, bs]
    rw [actual_mean (d + 1) m z l hcap, hk]
    dsimp only [z]
    field_simp [hlam.ne']
    ring
  have hb : 0 ≤ theta / lam := div_nonneg ht hlam.le
  have hb1 : theta / lam ≤ 9 / 32 := (div_le_iff₀ hlam).2 (by linarith)
  have hupper : (S - X) * (theta / lam) ≤ Real.pi := by
    have hh := mul_le_mul_of_nonneg_right (show S - X ≤ 5 by linarith only [hS5, hX]) hb
    linarith only [hh, hb1, Real.two_le_pi]
  have hclip := clipped_phase_pi (S - X) (theta / lam) hb hupper
  rw [← hphase, show -(S - X) = X - S by ring] at hclip
  have hm := mul_le_mul_of_nonneg_right hclip
    (mul_nonneg (retained_nonneg fs hv 1) (raw_nonneg fs hv).1)
  have h := rotated_lower fs hv hs phase
  rw [actual_rotated (d + 1) m z theta k l hz.le hcap]
  change shiftedGaussian bs theta (k : ℝ) -
      (retained 1 fs * sumE fs + retained 2 fs * pairI fs +
        (theta / lam) * max 0 (X - S) * (retained 1 fs * sumI fs)) ≤
      rotated bs theta (k : ℝ)
  rw [signed_prod_eq bs theta, signed_gauss_eq bs theta] at h
  change Real.cos phase * Real.exp (-(bitsVariance bs * theta ^ 2 / 2)) -
      (retained 1 fs * sumE fs + retained 2 fs * pairI fs +
        max 0 (-Real.sin phase) * (retained 1 fs * sumI fs)) ≤
      rotated bs theta (k : ℝ) at h
  unfold shiftedGaussian
  change Real.cos phase * Real.exp (-(bitsVariance bs * theta ^ 2 / 2)) - _ ≤ _
  linarith only [h, hm]

/-- Generalized source-level signed low-arc lower bound on `numB (2*m)` for `S <= 5`. -/
theorem actual_source_signed_lower_shift (d m : ℕ) (lam S theta : ℝ) (k : ℕ)
    (hd : m < 2 ^ (d + 1)) (hlam : 0 < lam) (hS5 : S ≤ 5) (ht : 0 ≤ theta)
    (ht1 : theta ≤ 9 * lam / 32)
    (hk : (k : ℝ) = refMean (d + 1) m (Real.exp (-lam)) - S / lam) :
    mixGaussian (d + 1) m (Real.exp (-lam)) theta k -
      jointExpect (d + 1) m m 0 (Real.exp (-lam))
        (signedPathErrorS (d + 1) m lam S theta) ≤
      ExactFourier.phase (numB (2 * m)) (Real.exp (-lam)) k theta := by
  let z := Real.exp (-lam)
  have hz : 0 ≤ z := (Real.exp_pos _).le
  let G := fun l => shiftedGaussian (actualBits (d + 1) m z l) theta (k : ℝ)
  let P := signedPathErrorS (d + 1) m lam S theta
  let F := fun l => (centerFactor k theta *
    charProduct (d + 1) m z (centeredPoint z theta) l).re
  have h := joint_mono_cap (d + 1) m m 0 le_rfl z hz
    (fun l => G l - P l) F
    (fun l hl => actual_path_signed_lower_shift d m lam S theta k l hlam hS5 ht ht1 hl hk)
  have he : (fun l => G l - P l) = (fun l => 1 * G l + (-1) * P l + 0) := by
    funext l; ring
  rw [he, joint_linear (d + 1) m m 0 le_rfl z hz] at h
  have hF : jointExpect (d + 1) m m 0 z F =
      ExactFourier.phase (numB (2 * m)) z k theta := jointPhase_eq _ _ hd z hz k theta
  rw [hF] at h
  simpa only [one_mul, neg_one_mul, add_zero, sub_eq_add_neg, mixGaussian, G, P, z] using h

/-- Elementary quadratic bound `pairI l <= (sumI l)^2 / 2` for valid factors. -/
lemma pairI_le_half_sumI_sq (l : List Factor) (hv : ∀ a ∈ l, Valid a) :
    pairI l ≤ (sumI l) ^ 2 / 2 := by
  induction l with
  | nil => simp [pairI, sumI]
  | cons a as ih =>
    have ha := hv a (by simp)
    have has : ∀ b ∈ as, Valid b := fun b hb => hv b (by simp [hb])
    have ih' := ih has
    have ha_nn : 0 ≤ a.imagCost := imagCost_nonneg ha
    have hs_nn : 0 ≤ sumI as := (raw_nonneg as has).1
    simp only [pairI, sumI, List.map_cons, List.sum_cons] at ih' ⊢
    nlinarith only [ih', sq_nonneg a.imagCost, ha_nn, hs_nn]

/-- Elementary logarithmic bound `log N <= N / 8000` for all `N >= 100000`. -/
lemma log_le_div_8000 {N : ℝ} (hN : 100000 ≤ N) :
    Real.log N ≤ N / 8000 := by
  have hNpos : 0 < N := by linarith
  have hexp4 : (54 : ℝ) ≤ Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]

  have hexp12 : (100000 : ℝ) ≤ Real.exp 12 := by
    have h3 : (54 : ℝ) ^ 3 ≤ (Real.exp 4) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp4 3
    have heq : (Real.exp 4) ^ 3 = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heq] at h3
    linarith only [h3]
  have hlog100k : Real.log 100000 ≤ 12 := by
    calc Real.log 100000 ≤ Real.log (Real.exp 12) := Real.log_le_log (by norm_num) hexp12
      _ = 12 := Real.log_exp 12
  have hsplit : Real.log N = Real.log (N / 100000) + Real.log 100000 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1; ring
  have hlog_div : Real.log (N / 100000) ≤ N / 100000 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  linarith only [hsplit, hlog_div, hlog100k, hN]

/-- Elementary cosine defect `0 <= x^2 - 2*(1 - cos x) <= x^4 / 12` for all `x : ℝ`. -/
private lemma quad_sub_two_one_sub_cos_bounds (x : ℝ) :
    0 ≤ x ^ 2 - 2 * (1 - Real.cos x) ∧ x ^ 2 - 2 * (1 - Real.cos x) ≤ x ^ 4 / 12 := by
  constructor
  · have h := Real.one_sub_sq_div_two_le_cos (x := x)
    linarith only [h]
  · -- Prove cos x <= 1 - x^2/2 + x^4/24 for all x (even function, sufficient for x >= 0)
    have hcos_ub : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
      intro t ht
      -- f4(t) = 1 - t^2/2 + t^4/24 - cos t >= 0 on [0, ∞) via iterated monotonicity
      have h1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := by
        intro u hu
        have hm : MonotoneOn (fun y => y - Real.sin y) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => ((hasDerivAt_id' y).sub (Real.hasDerivAt_sin y)).differentiableAt.differentiableWithinAt)
            (fun y _ => by
              have hd : HasDerivAt (fun z => z - Real.sin z) (1 - Real.cos y) y :=
                (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y)
              rw [hd.deriv]
              linarith [Real.cos_le_one y])
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      have h2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 2 / 2 - (1 - Real.cos u) := by
        intro u hu
        have hm : MonotoneOn (fun y => y ^ 2 / 2 - (1 - Real.cos y)) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => (((hasDerivAt_pow 2 y).div_const 2).sub
              ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hd : HasDerivAt (fun z => z ^ 2 / 2 - (1 - Real.cos z)) (y - Real.sin y) y := by
                exact (((hasDerivAt_pow 2 y).div_const 2).sub
                  ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y))).congr_deriv (by ring)
              rw [hd.deriv]
              exact h1 y (interior_subset hy))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      have h3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 3 / 6 - (u - Real.sin u) := by
        intro u hu
        have hm : MonotoneOn (fun y => y ^ 3 / 6 - (y - Real.sin y)) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => (((hasDerivAt_pow 3 y).div_const 6).sub
              ((hasDerivAt_id' y).sub (Real.hasDerivAt_sin y))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hd : HasDerivAt (fun z => z ^ 3 / 6 - (z - Real.sin z))
                  (y ^ 2 / 2 - (1 - Real.cos y)) y := by
                exact (((hasDerivAt_pow 3 y).div_const 6).sub
                  ((hasDerivAt_id' y).sub (Real.hasDerivAt_sin y))).congr_deriv (by ring)
              rw [hd.deriv]
              exact h2 y (interior_subset hy))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      have h4 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 4 / 24 - (u ^ 2 / 2 - (1 - Real.cos u)) := by
        intro u hu
        have hm : MonotoneOn (fun y => y ^ 4 / 24 - (y ^ 2 / 2 - (1 - Real.cos y))) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => (((hasDerivAt_pow 4 y).div_const 24).sub
              (((hasDerivAt_pow 2 y).div_const 2).sub
                ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hd : HasDerivAt (fun z => z ^ 4 / 24 - (z ^ 2 / 2 - (1 - Real.cos z)))
                  (y ^ 3 / 6 - (y - Real.sin y)) y := by
                exact (((hasDerivAt_pow 4 y).div_const 24).sub
                  (((hasDerivAt_pow 2 y).div_const 2).sub
                    ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)))).congr_deriv (by ring)
              rw [hd.deriv]
              exact h3 y (interior_subset hy))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      linarith only [h4 t ht]
    have h := hcos_ub |x| (abs_nonneg x)
    have hx4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [Real.cos_abs, sq_abs, hx4] at h
    linarith only [h]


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

/-- Joint expectation upper bound on the low-arc signed path error for all `theta in [0, 9*lam/32]`. -/
lemma joint_signedPathErrorS_le (m : ℕ) (lam S theta : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 100000 ≤ (m : ℝ) * lam)
    (hS0 : 0 ≤ S) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 9 * lam / 32) :
    let d1 := Nat.log 2 m + 1
    let z := Real.exp (-lam)
    let V0 := V m lam
    let N := (m : ℝ) * lam
    jointExpect d1 m m 0 z (signedPathErrorS d1 m lam S theta) ≤
      ((7 / 5 : ℝ) * (9 / (24 * N) + (11 / 2 : ℝ) * Real.log N * (4 / (6 * N))) *
          (V0 ^ 2 * theta ^ 4) +
        (7 / 5 : ℝ) * (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6)) *
      Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2) := by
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
        ((7 / 5 : ℝ) * (9 / (24 * N)) * (V0 ^ 2 * theta ^ 4) +
          (7 / 5 : ℝ) * (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6)) *
          Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2) +
        ((7 / 5 : ℝ) * (4 / (6 * N)) * (V0 ^ 2 * theta ^ 4) *
          Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)) *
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
    have hret1 : retained 1 fs ≤ (7 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2) :=
      low_arc_retained_damping m 1 lam theta l hl hl8 hN128 ht0 ht1 (by norm_num) hcap
    have hret2 : retained 2 fs ≤ (7 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2) :=
      low_arc_retained_damping m 2 lam theta l hl hl8 hN128 ht0 ht1 (by norm_num) hcap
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
        (7 / 5 : ℝ) * (9 / (24 * N)) * (V0 ^ 2 * theta ^ 4) *
          Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2) := by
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
        (7 / 5 : ℝ) * (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6) *
          Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2) := by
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
        ((7 / 5 : ℝ) * (4 / (6 * N)) * (V0 ^ 2 * theta ^ 4) *
          Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)) *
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
          (7 / 5 : ℝ) * (4 / (6 * N)) * (V0 ^ 2 * theta ^ 4) *
            Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2) := by
        have h1 : retained 1 fs * sumI fs ≤
            ((7 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)) * ((theta ^ 3 / 6) * B3) :=
          mul_le_mul hret1 hsumI hsumI_nn (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg ht0 hl.le)
        have hrew1 : (theta / lam) *
            (((7 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)) * ((theta ^ 3 / 6) * B3)) =
            ((7 / 5 : ℝ) * (theta ^ 4 / 6) * Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)) *
              (B3 / lam) := by ring
        rw [hrew1] at h2
        have h3 := mul_le_mul_of_nonneg_left hB3_div_lam
          (show 0 ≤ (7 / 5 : ℝ) * (theta ^ 4 / 6) * Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2) by
            positivity)
        have hrew2 : ((7 / 5 : ℝ) * (theta ^ 4 / 6) * Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)) *
            ((4 / N) * V0 ^ 2) =
            (7 / 5 : ℝ) * (4 / (6 * N)) * (V0 ^ 2 * theta ^ 4) *
              Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2) := by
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
  let C0 : ℝ := ((7 / 5 : ℝ) * (9 / (24 * N)) * (V0 ^ 2 * theta ^ 4) +
      (7 / 5 : ℝ) * (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6)) *
    Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)
  let C1 : ℝ := (7 / 5 : ℝ) * (4 / (6 * N)) * (V0 ^ 2 * theta ^ 4) *
    Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)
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
      ((7 / 5 : ℝ) * (9 / (24 * N) + (11 / 2 : ℝ) * Real.log N * (4 / (6 * N))) *
          (V0 ^ 2 * theta ^ 4) +
        (7 / 5 : ℝ) * (16 / (72 * N)) * (V0 ^ 3 * theta ^ 6)) *
      Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2) := by
    dsimp [C0, C1]; ring
  linarith only [havg, hmul, hrew]

/-- Normalized low-arc signed error integral is at most `371 / 1000` for `N >= 100000`. -/
lemma low_arc_signed_error_integral_le (m : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 100000 ≤ (m : ℝ) * lam) :
    let V0 := V m lam
    let a := 9 * lam / 32
    V0 ^ ((3 : ℝ) / 2) *
      (∫ theta in (0 : ℝ)..a,
        2 * (1 - Real.cos theta) *
          (((7 / 5 : ℝ) * (9 / (24 * ((m : ℝ) * lam)) +
              (11 / 2 : ℝ) * Real.log ((m : ℝ) * lam) * (4 / (6 * ((m : ℝ) * lam)))) *
              (V0 ^ 2 * theta ^ 4) +
            (7 / 5 : ℝ) * (16 / (72 * ((m : ℝ) * lam))) * (V0 ^ 3 * theta ^ 6)) *
          Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2))) ≤ 371 / 1000 := by
  dsimp only
  let V0 := V m lam
  let N := (m : ℝ) * lam
  let a := 9 * lam / 32
  let CE : ℝ := (7 / 5 : ℝ) * (9 / (24 * N) + (11 / 2 : ℝ) * Real.log N * (4 / (6 * N)))
  let CP : ℝ := (7 / 5 : ℝ) * (16 / (72 * N))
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
          Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)) ≤
      theta ^ 2 *
        ((CE * (V0 ^ 2 * theta ^ 4) + CP * (V0 ^ 3 * theta ^ 6)) *
          Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)) := by
    intro theta _
    have hcos : 2 * (1 - Real.cos theta) ≤ theta ^ 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := theta); linarith only [this]
    exact mul_le_mul_of_nonneg_right hcos (by positivity)
  have hint_le : (∫ theta in (0 : ℝ)..a,
        2 * (1 - Real.cos theta) *
          ((CE * (V0 ^ 2 * theta ^ 4) + CP * (V0 ^ 3 * theta ^ 6)) *
            Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2))) ≤
      ∫ theta in (0 : ℝ)..a,
        theta ^ 2 *
          ((CE * (V0 ^ 2 * theta ^ 4) + CP * (V0 ^ 3 * theta ^ 6)) *
            Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)) :=
    intervalIntegral.integral_mono_on ha0
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun theta h => hpw theta (by rwa [uIcc_of_le ha0]))
  -- Substitute s = sqrt(V0) * theta
  let g : ℝ → ℝ := fun s =>
    (CE * s ^ 6 + CP * s ^ 8) * Real.exp (-(1 / 5 : ℝ) * s ^ 2)
  have hsubst : V0 ^ ((3 : ℝ) / 2) *
      (∫ theta in (0 : ℝ)..a,
        theta ^ 2 *
          ((CE * (V0 ^ 2 * theta ^ 4) + CP * (V0 ^ 3 * theta ^ 6)) *
            Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2))) =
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
    have h1 : IntegrableOn (fun s => CE * (s ^ 6 * Real.exp (-(1 / 5 : ℝ) * s ^ 2))) (Ioi 0) :=
      (gauss_moment_integrable (by norm_num) 6).const_mul CE
    have h2 : IntegrableOn (fun s => CP * (s ^ 8 * Real.exp (-(1 / 5 : ℝ) * s ^ 2))) (Ioi 0) :=
      (gauss_moment_integrable (by norm_num) 8).const_mul CP
    refine (h1.add h2).congr_fun (fun s _ => by dsimp [g]; ring) measurableSet_Ioi
  have hs0_nn : 0 ≤ Real.sqrt V0 * a := mul_nonneg hsqV_pos.le ha0
  have hext : (∫ s in (0 : ℝ)..(Real.sqrt V0 * a), g s) ≤ ∫ s in Ioi (0 : ℝ), g s := by
    rw [intervalIntegral.integral_of_le hs0_nn]
    exact setIntegral_mono_set hg_int
      (ae_of_all _ (fun s => by dsimp [g]; positivity))
      (Filter.Eventually.of_forall (fun s hs => hs.1))
  have hg_eval : (∫ s in Ioi (0 : ℝ), g s) ≤ CE * 528 + CP * 9230 := by
    have hrew : (∫ s in Ioi (0 : ℝ), g s) =
        CE * (∫ s in Ioi (0 : ℝ), s ^ 6 * Real.exp (-(1 / 5 : ℝ) * s ^ 2)) +
        CP * (∫ s in Ioi (0 : ℝ), s ^ 8 * Real.exp (-(1 / 5 : ℝ) * s ^ 2)) := by
      have h1 : IntegrableOn (fun s => CE * (s ^ 6 * Real.exp (-(1 / 5 : ℝ) * s ^ 2))) (Ioi 0) :=
        (gauss_moment_integrable (by norm_num) 6).const_mul CE
      have h2 : IntegrableOn (fun s => CP * (s ^ 8 * Real.exp (-(1 / 5 : ℝ) * s ^ 2))) (Ioi 0) :=
        (gauss_moment_integrable (by norm_num) 8).const_mul CP
      rw [show (∫ s in Ioi (0 : ℝ), g s) =
            ∫ s in Ioi (0 : ℝ),
              (CE * (s ^ 6 * Real.exp (-(1 / 5 : ℝ) * s ^ 2)) +
               CP * (s ^ 8 * Real.exp (-(1 / 5 : ℝ) * s ^ 2))) by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro s _; dsimp [g]; ring,
        integral_add h1 h2, integral_const_mul, integral_const_mul]
    rw [hrew]
    exact add_le_add (mul_le_mul_of_nonneg_left gauss_moment_6_fifth hCE_nn)
      (mul_le_mul_of_nonneg_left gauss_moment_8_fifth hCP_nn)
  -- Numerical bound: CE * 528 + CP * 9230 <= 371 / 1000 for N >= 100000
  have hnum : CE * 528 + CP * 9230 ≤ 371 / 1000 := by
    have hlogN : Real.log N / N ≤ 1 / 8000 := by
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      have := log_le_div_8000 hN
      linarith only [this]
    have hinvN : 1 / N ≤ 1 / 100000 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hN
    have hCE_ub : CE ≤ (7 / 5 : ℝ) * (9 / (24 * 100000) + (11 / 2 : ℝ) * (1 / 8000) * (4 / 6)) := by
      dsimp [CE]
      have h1 : 9 / (24 * N) ≤ 9 / (24 * 100000) := by
        rw [show 9 / (24 * N) = (9 / 24) * (1 / N) by ring,
          show 9 / (24 * 100000 : ℝ) = (9 / 24) * (1 / 100000) by ring]
        exact mul_le_mul_of_nonneg_left hinvN (by norm_num)
      have h2 : (11 / 2 : ℝ) * Real.log N * (4 / (6 * N)) ≤ (11 / 2 : ℝ) * (1 / 8000) * (4 / 6) := by
        have hrew : (11 / 2 : ℝ) * Real.log N * (4 / (6 * N)) =
            (11 / 2 : ℝ) * (Real.log N / N) * (4 / 6) := by ring
        rw [hrew]
        linarith only [hlogN]
      linarith only [h1, h2]
    have hCP_ub : CP ≤ (7 / 5 : ℝ) * (16 / (72 * 100000)) := by
      dsimp [CP]
      rw [show 16 / (72 * N) = (16 / 72) * (1 / N) by ring,
        show 16 / (72 * 100000 : ℝ) = (16 / 72) * (1 / 100000) by ring]
      have := mul_le_mul_of_nonneg_left hinvN (by norm_num : (0 : ℝ) ≤ 16 / 72)
      linarith only [this]
    linarith only [hCE_ub, hCP_ub]
  have hmul_le := mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hV_pos.le ((3 : ℝ) / 2))
  rw [hsubst] at hmul_le
  exact hmul_le.trans (hext.trans (hg_eval.trans hnum))

/-- Normalized low-arc Gaussian mixture integral lower bound:
`27/50 - 2/1000 <= V^(3/2) * ∫_0^a 2*(1-cos theta) * mixGaussian dtheta` for `N >= 100000`. -/
lemma low_arc_gaussian_integral_lower (m k : ℕ) (lam S : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 100000 ≤ (m : ℝ) * lam)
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

/-- **MAIN THEOREM 1 (Unconditional Outer-Region Fourier Curvature Positivity — Unbounded `N`)**:
For every even binary numerator polynomial `numB (2 * m)`, every small tilt `0 < lam <= 1/8`,
every unbounded effective count `m * lam >= 100000`, and every saddle shift `0 <= S <= 5` with
`(k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - S / lam`, the exact Fourier curvature
integral under the literal joint binary-splitting path law is strictly nonnegative. -/
theorem unconditional_outer_curvature_pos_unbounded (m k : ℕ) (lam S : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 100000 ≤ (m : ℝ) * lam)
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
    have hm_r : (800000 : ℝ) ≤ (m : ℝ) := by nlinarith only [hN, hl8]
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
  have hlow : (27 / 50 - 373 / 1000 : ℝ) ≤
      V0 ^ ((3 : ℝ) / 2) *
        (∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) := by
    let Ebound : ℝ → ℝ := fun theta =>
      ((7 / 5 : ℝ) * (9 / (24 * ((m : ℝ) * lam)) +
          (11 / 2 : ℝ) * Real.log ((m : ℝ) * lam) * (4 / (6 * ((m : ℝ) * lam)))) *
          (V0 ^ 2 * theta ^ 4) +
        (7 / 5 : ℝ) * (16 / (72 * ((m : ℝ) * lam))) * (V0 ^ 3 * theta ^ 6)) *
      Real.exp (-(1 / 5 : ℝ) * V0 * theta ^ 2)
    have hpw : ∀ theta ∈ uIcc (0 : ℝ) a,
        2 * (1 - Real.cos theta) * (mixGaussian d1 m z theta k - Ebound theta) ≤
        2 * (1 - Real.cos theta) * jointPhase d1 m z k theta := by
      intro theta hmem
      rw [uIcc_of_le ha0] at hmem
      have hsrc := actual_source_signed_lower_shift d m lam S theta k hm_lt hl hS5 hmem.1 hmem.2 hk
      rw [← jointPhase_eq d1 m hm_lt z hz.le k theta] at hsrc
      have herr := joint_signedPathErrorS_le m lam S theta hl hl8 hN hS0 hmem.1 hmem.2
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
    have hg := low_arc_gaussian_integral_lower m k lam S hl hl8 hN hS0 hS5 hk
    have he := low_arc_signed_error_integral_le m lam hl hl8 hN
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
    have hmb_int := mid_arc_integral_bound m lam hl hl8 hN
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
    have hhb_int := high_arc_integral_bound m lam hl hl8 hN
    linarith only [hmul, hhb_int]
  -- Combine all three arcs: net normalized margin >= 27/50 - 375/1000 = 165/1000 > 0
  have htot : 0 ≤ V0 ^ ((3 : ℝ) / 2) *
      (∫ theta in (0 : ℝ)..Real.pi, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) := by
    rw [hsplit, mul_add, mul_add]
    linarith only [hlow, hmid, hhigh]
  exact nonneg_of_mul_nonneg_right htot hV32_pos

/-- **MAIN THEOREM 2 (Unconditional Source-Level Log-Concavity on `numB (2 * m)` — Unbounded `N`)**:
Directly proves `(numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) <= (numB (2 * m)).coeff k ^ 2`
for all `0 < lam <= 1/8`, `m * lam >= 100000`, `0 <= S <= 5`, `1 <= k`, with
`(k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - S / lam`. -/
theorem unconditional_outer_lc_unbounded (m k : ℕ) (lam S : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 100000 ≤ (m : ℝ) * lam)
    (hS0 : 0 ≤ S) (hS5 : S ≤ 5) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - S / lam) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
      (numB (2 * m)).coeff k ^ 2 := by
  exact source_lc_of_joint_integral (Nat.log 2 m + 1) m
    (Nat.lt_pow_succ_log_self (by norm_num) m)
    (Real.exp (-lam)) (Real.exp_pos _) k hk1
    (unconditional_outer_curvature_pos_unbounded m k lam S hl hl8 hN hS0 hS5 hk)

/-- Explicit shift-4 (`S = 4`, `#344/#354` saddle) unconditional source-level log-concavity
for the unbounded regime `m * lam >= 100000`, `0 < lam <= 1/8`. -/
theorem unconditional_outer_lc_shift4 (m k : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 100000 ≤ (m : ℝ) * lam) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - 4 / lam) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
      (numB (2 * m)).coeff k ^ 2 :=
  unconditional_outer_lc_unbounded m k lam 4 hl hl8 hN (by norm_num) (by norm_num) hk1 hk

/-- Explicit shift-5 (`S = 5`) unconditional source-level log-concavity
for the unbounded regime `m * lam >= 100000`, `0 < lam <= 1/8`. -/
theorem unconditional_outer_lc_shift5 (m k : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 100000 ≤ (m : ℝ) * lam) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - 5 / lam) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
      (numB (2 * m)).coeff k ^ 2 :=
  unconditional_outer_lc_unbounded m k lam 5 hl hl8 hN (by norm_num) (by norm_num) hk1 hk

/-- Finite-window (`#344/#354`) curvature-margin bridge directly to `numB (2 * m)` log-concavity:
connects any certified low-arc Gaussian margin + signed error + mid/high tail budget (for instance,
from the 2,651 exact rational interval checks on `128 <= m * lam <= 100000`) directly to the
literal polynomial `numB (2 * m)`. -/
theorem finite_window_outer_lc_of_curvature_margin (m k : ℕ) (lam S : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hS5 : S ≤ 5) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - S / lam)
    (hlow_margin :
      (∫ theta in (0 : ℝ)..(9 * lam / 32),
        2 * (1 - Real.cos theta) *
          jointExpect (Nat.log 2 m + 1) m m 0 (Real.exp (-lam))
            (signedPathErrorS (Nat.log 2 m + 1) m lam S theta)) +
      (∫ theta in (9 * lam / 32)..Real.pi,
        2 * (1 - Real.cos theta) *
          |ExactFourier.phase (numB (2 * m)) (Real.exp (-lam)) k theta|) ≤
      ∫ theta in (0 : ℝ)..(9 * lam / 32),
        2 * (1 - Real.cos theta) *
          mixGaussian (Nat.log 2 m + 1) m (Real.exp (-lam)) theta k)
    (hperr_int : IntervalIntegrable (fun theta =>
        2 * (1 - Real.cos theta) *
          jointExpect (Nat.log 2 m + 1) m m 0 (Real.exp (-lam))
            (signedPathErrorS (Nat.log 2 m + 1) m lam S theta))
      volume (0 : ℝ) (9 * lam / 32)) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
      (numB (2 * m)).coeff k ^ 2 := by
  let d := Nat.log 2 m
  let d1 := d + 1
  let z := Real.exp (-lam)
  let a := 9 * lam / 32
  have hm_lt : m < 2 ^ d1 := Nat.lt_pow_succ_log_self (by norm_num) m
  have hz : 0 < z := Real.exp_pos _
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hapi : a ≤ Real.pi := by dsimp [a]; linarith [hl8, Real.two_le_pi]
  have hjp_cont : Continuous (fun theta => jointPhase d1 m z k theta) := by
    have heq : (fun theta => jointPhase d1 m z k theta) =
        (fun theta => ExactFourier.phase (numB (2 * m)) z k theta) := by
      funext theta; exact jointPhase_eq d1 m hm_lt z hz.le k theta
    rw [heq]; unfold ExactFourier.phase; apply continuous_finsetSum; intro j _; fun_prop
  have hmix_cont : Continuous (fun theta => mixGaussian d1 m z theta k) :=
    continuous_jointExpect d1 m m 0 z
      (fun t l => shiftedGaussian (actualBits d1 m z l) t (k : ℝ))
      (fun l => by unfold shiftedGaussian; fun_prop)
  have hsplit : (∫ theta in (0 : ℝ)..Real.pi,
        2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) =
      (∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) +
      (∫ theta in a..Real.pi, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) a)
      (Continuous.intervalIntegrable (by fun_prop) a Real.pi)).symm
  have hlow : (∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * mixGaussian d1 m z theta k) -
      (∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) *
        jointExpect d1 m m 0 z (signedPathErrorS d1 m lam S theta)) ≤
      ∫ theta in (0 : ℝ)..a, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta := by
    rw [← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) hperr_int]
    apply intervalIntegral.integral_mono_on ha0
      ((Continuous.intervalIntegrable (by fun_prop) _ _).sub hperr_int)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro theta hmem
    have hsrc := actual_source_signed_lower_shift d m lam S theta k hm_lt hl hS5 hmem.1 hmem.2 hk
    rw [← jointPhase_eq d1 m hm_lt z hz.le k theta] at hsrc
    have h1 := mul_le_mul_of_nonneg_left hsrc
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr (Real.cos_le_one theta)))
    linarith only [h1]
  have htail : -(∫ theta in a..Real.pi,
        2 * (1 - Real.cos theta) * |ExactFourier.phase (numB (2 * m)) z k theta|) ≤
      ∫ theta in a..Real.pi, 2 * (1 - Real.cos theta) * jointPhase d1 m z k theta := by
    rw [← intervalIntegral.integral_neg]
    have hphase_cont : Continuous (fun theta => ExactFourier.phase (numB (2 * m)) z k theta) := by
      unfold ExactFourier.phase; apply continuous_finsetSum; intro j _; fun_prop
    apply intervalIntegral.integral_mono_on hapi
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro theta _
    rw [jointPhase_eq d1 m hm_lt z hz.le k theta]
    have hlo : -|ExactFourier.phase (numB (2 * m)) z k theta| ≤
        ExactFourier.phase (numB (2 * m)) z k theta := neg_abs_le _
    have h1 := mul_le_mul_of_nonneg_left hlo
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr (Real.cos_le_one theta)))
    linarith only [h1]
  apply source_lc_of_joint_integral d1 m hm_lt z hz k hk1
  rw [hsplit]
  linarith only [hlow, htail, hlow_margin]

#print axioms unconditional_outer_curvature_pos_unbounded
#print axioms unconditional_outer_lc_unbounded
#print axioms unconditional_outer_lc_shift4
#print axioms unconditional_outer_lc_shift5
#print axioms finite_window_outer_lc_of_curvature_margin

end
end Swarm.BBFM7.OuterUnconditionalCurvature
