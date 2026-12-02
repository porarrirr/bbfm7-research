import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! Global quartic angular reserve on the literal dyadic path.
Unlike the clipped reserve, every stride pays its variance minus its
fourth-moment correction. The two omitted factors have a uniform
small angular cost even when their stride is arbitrarily large. -/

open Finset Polynomial BinaryResearch MeasureTheory Set
open scoped BigOperators Interval

namespace Swarm.BBFM7.GlobalQuarticDamping
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open RetainedFourier.SignedError RetainedFourier.SourceTaylor RetainedFourier.LogisticSigns
open ActualSignedArc128 ReferenceVariance ActualGaussianIntegral OuterReferenceMoments
noncomputable section
set_option maxHeartbeats 2000000

private lemma angular_sum_lower (bs : List (ℝ × ℝ)) (theta : ℝ)
    (hp : ∀ b ∈ bs, 0 ≤ b.1 ∧ b.1 ≤ 1) :
    bitsVariance bs * theta ^ 2 / 2 -
        payoff (fun b => b.1 * |b.2| ^ 4) bs * theta ^ 4 / 24 ≤
      (bs.map (angular theta)).sum := by
  induction bs with
  | nil => simp [bitsVariance, payoff]
  | cons b bs ih =>
    have hb := hp b (by simp)
    have hv : 0 ≤ variance b.1 := variance_nonneg' _ hb.1 hb.2
    have hcos := mul_le_mul_of_nonneg_left (cos_fourth_upper (b.2 * theta)) hv
    have h4 := mul_le_mul_of_nonneg_right (variance_le_prob b.1)
      (show 0 ≤ b.2 ^ 4 * theta ^ 4 / 24 by positivity)
    have ht := ih (fun a ha => hp a (by simp [ha]))
    simp only [bitsVariance, payoff, List.map_cons, List.sum_cons] at ht ⊢
    have habs : |b.2| ^ 4 = b.2 ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [angular, habs]
    nlinarith only [hcos, h4, ht]

private lemma square_exp_decay (t : ℝ) (ht : 0 ≤ t) :
    t ^ 2 * Real.exp (-t) ≤ 2 := by
  have h := Real.sum_le_exp_of_nonneg (x := t) ht 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h1 : t ^ 2 ≤ 2 * Real.exp t := by linarith only [h, ht]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t)).le
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  linarith only [h2, h3]

private lemma angular_cap (b : ℝ × ℝ) (lam theta : ℝ)
    (hl : 0 < lam) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 9 * lam / 32)
    (hw : 0 ≤ b.2) (he : b.1 = logistic (lam * b.2)) :
    angular theta b ≤ 2 / 25 := by
  have hv : 0 ≤ variance b.1 := by
    rw [he]
    obtain ⟨hp,hp1,_⟩ := logistic_bounds (lam*b.2) (by positivity)
    exact variance_nonneg' _ hp (by linarith)
  have hvdec : variance b.1 ≤ Real.exp (-(lam*b.2)) := by
    rw [he]
    change v (lam*b.2) ≤ _
    exact v_le_decay _
  have hsq := mul_le_mul_of_nonneg_left hvdec (sq_nonneg (lam*b.2))
  have hdec := square_exp_decay (lam*b.2) (by positivity)
  have htheta := pow_le_pow_left₀ (mul_nonneg hw ht0)
    (mul_le_mul_of_nonneg_left ht1 hw) 2
  have htheta' : (b.2 * theta)^2 ≤ (81/1024 : ℝ)*(lam*b.2)^2 := by
    nlinarith only [htheta]
  have h1 := mul_le_mul_of_nonneg_left htheta' hv
  have h2 := mul_le_mul_of_nonneg_left
    (Real.one_sub_sq_div_two_le_cos (x := b.2 * theta)) hv
  unfold angular
  nlinarith only [h1,h2,hsq,hdec]

/-- A global retained-product estimate with no high-stride truncation. -/
theorem low_arc_retained_damping_quartic (m k : ℕ) (lam theta : ℝ) (lag : ℕ → ℕ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 128 ≤ (m : ℝ) * lam)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 9 * lam / 32) (hk : k ≤ 2)
    (hcap : CapOK (Nat.log 2 m + 1) m lag) :
    retained k (signedFactors (actualBits (Nat.log 2 m + 1) m (Real.exp (-lam)) lag) theta) ≤
      (6 / 5 : ℝ) * Real.exp (-(4 / 15 : ℝ) * V m lam * theta ^ 2) := by
  let d := Nat.log 2 m
  let z := Real.exp (-lam)
  let bs := actualBits (d+1) m z lag
  let B4 := payoff (fun b => b.1 * |b.2| ^ 4) bs
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlag : ∀ i ≤ d, lag i ≤ m / 2 ^ i := fun i hi => hcap i (Nat.lt_succ_of_le hi)
  have hp : ∀ b ∈ bs, 0 ≤ b.1 ∧ b.1 ≤ 1 := by
    dsimp [bs]; rw [actualBits_dyadic]
    exact path_probs _ (dyadic_layers_ok m d 0 z lag hz.le hz1 hlag (Nat.zero_le _))
  have hlogistic : ∀ b ∈ bs, 0 ≤ b.2 ∧ b.1 = logistic (lam*b.2) := by
    dsimp [bs,z]; rw [actualBits_dyadic]
    exact dyadic_logistic m d 0 lam lag
  have hB4 : lam ^ 3 * B4 ≤ (3382 / 315 : ℝ) * (m : ℝ) := by
    obtain ⟨_,h4⟩ := small_tilt_moments m d 0 lam lag hl hlag (Nat.zero_le _)
    dsimp [B4,bs,z]
    rw [actualBits_dyadic]
    exact h4
  have hB4nn : 0 ≤ B4 := by
    dsimp [B4,payoff]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (hp b hb).1 (pow_nonneg (abs_nonneg _) _)
  have hV := variance_small_lower_eighth m lam hl hl8 hN
  have hmV : (23 / 20 : ℝ) * (m : ℝ) ≤ lam * V m lam := by
    have h := (div_le_iff₀ hl).mp hV
    linarith only [h]
  have hres := varianceReserve_ge_three_fifths m lam hl hl8 hN
  rw [refVariance_eq_V] at hres
  have hvar : (3 / 5 : ℝ) * V m lam ≤ bitsVariance bs :=
    hres.trans (actual_variance_ge_reserve (d+1) m z lag hcap)
  have hscaled : lam ^ 2 * B4 ≤ (3382 / 315 : ℝ) * (20 / 23) * V m lam := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [hB4,hmV]
  have htheta2 : theta ^ 2 ≤ (81/1024 : ℝ) * lam ^ 2 := by
    have h := pow_le_pow_left₀ ht0 ht1 2
    nlinarith only [h]
  have hBtheta : B4 * theta ^ 2 ≤
      (81/1024 : ℝ) * (3382/315) * (20/23) * V m lam := by
    have h := mul_le_mul_of_nonneg_left htheta2 hB4nn
    linarith only [h,hscaled]
  have hA := angular_sum_lower bs theta hp
  have hvarθ := mul_le_mul_of_nonneg_right hvar (sq_nonneg theta)
  have hBθ := mul_le_mul_of_nonneg_right hBtheta (sq_nonneg theta)
  have hA' : (4/15 : ℝ) * V m lam * theta ^ 2 ≤ (bs.map (angular theta)).sum := by
    have hVnn : 0 ≤ V m lam := (by positivity : (0:ℝ) ≤ (23/20)*(m:ℝ)/lam).trans hV
    have hnn := mul_nonneg hVnn (sq_nonneg theta)
    linarith only [hA,hvarθ,hBθ,hnn]
  have hc : ∀ b ∈ bs, angular theta b ≤ (2/25 : ℝ) ∧
      (bernoulli b.1 (b.2*theta)).damp ≤ Real.exp (-1 * angular theta b) := by
    intro b hb
    refine ⟨angular_cap b lam theta hl ht0 ht1 (hlogistic b hb).1 (hlogistic b hb).2, ?_⟩
    change Real.exp (-(angular theta b)) ≤ Real.exp (-1 * angular theta b)
    rw [neg_one_mul]
  have hret := retained_weight_payment bs theta 1 (2/25)
    (by norm_num) (by norm_num) (angular theta) hp hc k
  have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hexp : Real.exp ((4/25 : ℝ)) ≤ 6/5 := by
    have h := (Real.exp_lt_two_add_div_two_sub (x := (4/25 : ℝ))
      (by norm_num) (by norm_num)).le
    linarith only [h]
  have hbound : Real.exp (-1 * ((bs.map (angular theta)).sum - (k:ℝ)*(2/25))) ≤
      Real.exp (4/25) * Real.exp (-(4/15 : ℝ)*V m lam*theta^2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hA',hkR])
  change retained k (signedFactors bs theta) ≤ _
  rw [signedFactors, signed_retained_eq]
  exact hret.trans (hbound.trans (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le))

#print axioms low_arc_retained_damping_quartic
end
end Swarm.BBFM7.GlobalQuarticDamping
