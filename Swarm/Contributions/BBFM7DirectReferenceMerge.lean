import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! Direct comparison with the all-unmerged *centered* characteristic.
The literal lag law is not replaced by independent lag variables.
The root's common unit factors are kept in the error, rather than
discarded in an undamped telescope. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.DirectReferenceComparison

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
noncomputable section

set_option maxHeartbeats 2000000

def centered (p x : ℝ) : ℂ := toComplex (bernoulli p x)

lemma centered_norm_le_one (p x : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖centered p x‖ ≤ 1 := by
  have hs : ‖centered p x‖^2 = bernRe p x^2 + bernIm p x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  rw [bernoulli_modulus_sq] at hs
  have hv := mul_nonneg (variance_nonneg' p hp hp1)
    (sub_nonneg.mpr (Real.cos_le_one x))
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by nlinarith only [hs, hv])

/-- Global quadratic sine remainder, including the large-angle case. -/
lemma sin_remainder_square (x : ℝ) : |Real.sin x-x| ≤ x^2 := by
  by_cases h : |x| ≤ 3
  · have h0 := Real.abs_sub_sin_le x
    rw [abs_sub_comm] at h0
    calc
      _ ≤ |x|^3/6 := h0
      _ ≤ |x|^2 := by
        have hh := mul_nonneg (show 0 ≤ 6-|x| by linarith) (sq_nonneg |x|)
        nlinarith only [hh]
      _ = x^2 := sq_abs x
  · have hx : 3 < |x| := lt_of_not_ge h
    have hs : |Real.sin x| ≤ 1 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
      rw [sq_abs]
      nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
    calc
      _ = |Real.sin x + -x| := by rw [sub_eq_add_neg]
      _ ≤ |Real.sin x| + |-x| := abs_add_le _ _
      _ ≤ 1 + |x| := by rw [abs_neg]; linarith
      _ ≤ x^2 := by
        have hh := mul_nonneg (show 0 ≤ |x|-3 by linarith) (abs_nonneg x)
        nlinarith only [hh, hx, sq_abs x]

lemma centered_im_square (p x : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |bernIm p x| ≤ variance p*x^2 := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  calc
    _ = |(1-p)*(Real.sin (-p*x)-(-p*x)) +
        p*(Real.sin ((1-p)*x)-(1-p)*x)| := by
      unfold bernIm
      congr 1
      ring
    _ ≤ |(1-p)*(Real.sin (-p*x)-(-p*x))| +
          |p*(Real.sin ((1-p)*x)-(1-p)*x)| := abs_add_le _ _
    _ = (1-p)*|Real.sin (-p*x)-(-p*x)| +
          p*|Real.sin ((1-p)*x)-(1-p)*x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hp]
    _ ≤ (1-p)*(-p*x)^2 + p*((1-p)*x)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (sin_remainder_square _) hq)
        (mul_le_mul_of_nonneg_left (sin_remainder_square _) hp)
    _ = _ := by unfold variance; ring

/-- Centering cancels the linear error even for very coarse dyadic strides. -/
theorem centered_near_one (p x : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖centered p x-1‖ ≤ (3/2)*variance p*x^2 := by
  have hv := variance_nonneg' p hp hp1
  have hb : bernRe p x ≤ 1 := by
    unfold bernRe
    have h0 := mul_le_mul_of_nonneg_left (Real.cos_le_one (-p*x))
      (sub_nonneg.mpr hp1)
    have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one ((1-p)*x)) hp
    linarith only [h0,h1]
  have hr : |bernRe p x-1| ≤ variance p*x^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hb)]
    linarith only [(bernoulli_re_interval p x hp hp1).1]
  have hi := centered_im_square p x hp hp1
  have hrs := (sq_le_sq₀ (abs_nonneg _) (by positivity :
    0 ≤ variance p*x^2/2)).mpr hr
  have his := (sq_le_sq₀ (abs_nonneg _) (by positivity :
    0 ≤ variance p*x^2)).mpr hi
  rw [sq_abs] at hrs his
  have hn : ‖centered p x-1‖^2 = (bernRe p x-1)^2 + bernIm p x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [centered, toComplex, bernoulli]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [hn, hrs, his, sq_nonneg (variance p*x^2)]

private lemma mul_diff (a b c e : ℂ) :
    ‖a*b-c*e‖ ≤ ‖a‖*‖b-e‖ + ‖a-c‖*‖e‖ := by
  calc
    _ = ‖a*(b-e)+(a-c)*e‖ := by congr 1; ring
    _ ≤ ‖a*(b-e)‖+‖(a-c)*e‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_mul]

private lemma norm_pow_le_one (a : ℂ) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖a^n‖ ≤ 1 := by
  rw [norm_pow]
  simpa using pow_le_pow_left₀ (norm_nonneg a) ha n

lemma pow_diff (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ (n:ℝ)*‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ ‖a^n‖*‖a-b‖ + ‖a^n-b^n‖*‖b‖ := mul_diff _ _ _ _
      _ ≤ 1*‖a-b‖ + ((n:ℝ)*‖a-b‖)*1 :=
        add_le_add (mul_le_mul_of_nonneg_right (norm_pow_le_one a ha n) (norm_nonneg _))
          (mul_le_mul ih hb (norm_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

/-- Replacing two centered Bernoulli factors by the centered merged bit
costs only a quadratic error, globally in the angle. -/
theorem centered_merge_cost (p q t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hqp : q ≤ p) :
    ‖centered q (2*t)-centered p t^2‖ ≤ 9*p*t^2 := by
  have hq1 : q ≤ 1 := hqp.trans hp1
  have hqv : variance q ≤ p := (variance_le_prob q).trans hqp
  have hpv := variance_le_prob p
  have h1 := centered_near_one q (2*t) hq hq1
  have h2 := centered_near_one p t hp hp1
  have hpow := pow_diff (centered p t) 1 (centered_norm_le_one p t hp hp1)
    (by simp) 2
  simp only [one_pow, Nat.cast_ofNat] at hpow
  have h3 : ‖centered p t^2-1‖ ≤ 3*p*t^2 := by
    calc
      _ ≤ 2*‖centered p t-1‖ := hpow
      _ ≤ 2*((3/2)*variance p*t^2) := by linarith only [h2]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hpv (sq_nonneg t)
        nlinarith only [hh]
  have h4 : ‖centered q (2*t)-1‖ ≤ 6*p*t^2 := by
    apply h1.trans
    have hh := mul_le_mul_of_nonneg_right hqv (sq_nonneg t)
    nlinarith only [hh]
  calc
    _ = ‖(centered q (2*t)-1)+(1-centered p t^2)‖ := by congr 1; ring
    _ ≤ ‖centered q (2*t)-1‖+‖1-centered p t^2‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_sub_rev (1:ℂ)]; linarith only [h3,h4]

lemma probability_child_le (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    probability (z^2) ≤ probability z := by
  unfold probability
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg hz (sub_nonneg.mpr hz1)]

def pathC : ℕ → ℕ → ℝ → ℝ → ℝ → (ℕ → ℕ) → ℂ
  | 0, _, _, _, _, _ => 1
  | d+1, m, z, w, theta, lag =>
      centered (probability z) (w*theta)^(2*(m-lag 0)) *
      centered (probability (z^2)) ((2*w)*theta)^(lag 0) *
      pathC d (m/2) (z^2) (2*w) theta (fun i => lag (i+1))

def mergeWeight : ℕ → ℝ → ℝ → (ℕ → ℕ) → ℝ
  | 0, _, _, _ => 0
  | d+1, z, w, lag =>
      w^2*probability z*(lag 0:ℝ) +
        mergeWeight d (z^2) (2*w) (fun i => lag (i+1))

lemma mergeWeight_nonneg (d : ℕ) (z w : ℝ) (lag : ℕ → ℕ) (hz : 0 ≤ z) :
    0 ≤ mergeWeight d z w lag := by
  induction d generalizing z w lag with
  | zero => simp [mergeWeight]
  | succ d ih =>
    rw [mergeWeight]
    exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (probability_bounds z hz).1)
      (Nat.cast_nonneg _)) (ih (z^2) (2*w) _ (sq_nonneg z))

lemma pathC_norm_le_one (d m : ℕ) (z w theta : ℝ) (lag : ℕ → ℕ) (hz : 0 ≤ z) :
    ‖pathC d m z w theta lag‖ ≤ 1 := by
  induction d generalizing m z w lag with
  | zero => simp [pathC]
  | succ d ih =>
    rw [pathC, norm_mul, norm_mul]
    have hp := probability_bounds z hz
    have hq := probability_bounds (z^2) (sq_nonneg z)
    have ha := norm_pow_le_one _ (centered_norm_le_one (probability z) (w*theta) hp.1 hp.2)
      (2*(m-lag 0))
    have hb := norm_pow_le_one _ (centered_norm_le_one (probability (z^2)) (2*w*theta) hq.1 hq.2)
      (lag 0)
    have hc := ih (m/2) (z^2) (2*w) (fun i => lag (i+1)) (sq_nonneg z)
    calc
      _ ≤ (1*1:ℝ)*1 := mul_le_mul
        (mul_le_mul ha hb (norm_nonneg _) (by norm_num)) hc (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num

/-- One exact retained-root telescope step; the tail cost can be arbitrary. -/
lemma root_step (a b u v : ℂ) (m l : ℕ) (hl : l ≤ m)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (C T : ℝ) (hC : ‖b-a^2‖ ≤ C) (hT : ‖u-v‖ ≤ T) :
    ‖a^(2*(m-l))*b^l*u-a^(2*m)*v‖ ≤
      ‖a‖^(2*(m-l))*((l:ℝ)*C+T) := by
  have hh : 2*m = 2*(m-l)+2*l := by omega
  have he : a^(2*(m-l))*b^l*u-a^(2*m)*v =
      a^(2*(m-l))*(b^l*u-(a^2)^l*v) := by
    conv_lhs => rw [hh, pow_add, pow_mul]
    ring
  rw [he, norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpow := pow_diff b (a^2) hb (norm_pow_le_one a ha 2) l
  have hpow' : ‖b^l-(a^2)^l‖ ≤ (l:ℝ)*C :=
    hpow.trans (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _))
  calc
    _ ≤ ‖b^l‖*‖u-v‖+‖b^l-(a^2)^l‖*‖v‖ := mul_diff _ _ _ _
    _ ≤ 1*T+((l:ℝ)*C)*1 := add_le_add
      (mul_le_mul (norm_pow_le_one b hb l) hT (norm_nonneg _) (by norm_num))
      (mul_le_mul hpow' hv (norm_nonneg _) (by positivity : 0 ≤ (l:ℝ)*C))
    _ = _ := by ring

theorem path_comparison (d m : ℕ) (z w theta : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hcap : CapOK d m lag) :
    ‖pathC d m z w theta lag-pathC d m z w theta (fun _ => 0)‖ ≤
      9*theta^2*mergeWeight d z w lag := by
  induction d generalizing m z w lag with
  | zero => simp [pathC, mergeWeight]
  | succ d ih =>
    have hl : lag 0 ≤ m := by simpa using hcap 0 (by omega)
    have hz2 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz (sub_nonneg.mpr hz1), hz1]
    have hp := probability_bounds z hz
    have hq := probability_bounds (z^2) (sq_nonneg z)
    let a := centered (probability z) (w*theta)
    let b := centered (probability (z^2)) ((2*w)*theta)
    have ha : ‖a‖ ≤ 1 := centered_norm_le_one _ _ hp.1 hp.2
    have hb : ‖b‖ ≤ 1 := centered_norm_le_one _ _ hq.1 hq.2
    have hmerge : ‖b-a^2‖ ≤ 9*probability z*(w*theta)^2 := by
      simpa only [a,b,mul_assoc] using centered_merge_cost
        (probability z) (probability (z^2)) (w*theta) hp.1 hp.2 hq.1
        (probability_child_le z hz hz1)
    have ht := ih (m/2) (z^2) (2*w) (fun i => lag (i+1))
      (sq_nonneg z) hz2 (cap_tail d m lag hcap)
    have hs := root_step a b _ _ m (lag 0) hl ha hb
      (pathC_norm_le_one d (m/2) (z^2) (2*w) theta _ (sq_nonneg z))
      (pathC_norm_le_one d (m/2) (z^2) (2*w) theta (fun _ => 0) (sq_nonneg z))
      _ _ hmerge ht
    have hs' : ‖pathC (d+1) m z w theta lag-pathC (d+1) m z w theta (fun _ => 0)‖ ≤
        ‖a‖^(2*(m-lag 0))*(9*theta^2*mergeWeight (d+1) z w lag) := by
      simpa only [pathC, Nat.sub_zero, pow_zero, mul_one, mergeWeight,
        show (lag 0:ℝ)*(9*probability z*(w*theta)^2) +
          9*theta^2*mergeWeight d (z^2) (2*w) (fun i => lag (i+1)) =
          9*theta^2*(w^2*probability z*(lag 0:ℝ) +
          mergeWeight d (z^2) (2*w) (fun i => lag (i+1))) by ring,
        a,b] using hs
    have hpa : ‖a‖^(2*(m-lag 0)) ≤ 1 := by
      simpa only [norm_pow] using norm_pow_le_one a ha (2*(m-lag 0))
    calc
      _ ≤ _ := hs'
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpa
          (mul_nonneg (by positivity : 0 ≤ 9*theta^2) (mergeWeight_nonneg _ _ _ _ hz))

/-- The retained factor is essential: this estimate is directly integrable
on the good-root event at the same Gaussian scale as the reference. -/
theorem retained_root_comparison (d m : ℕ) (z w theta : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hcap : CapOK (d+1) m lag) :
    ‖pathC (d+1) m z w theta lag-pathC (d+1) m z w theta (fun _ => 0)‖ ≤
      ‖centered (probability z) (w*theta)‖^(2*(m-lag 0)) *
        (9*theta^2*mergeWeight (d+1) z w lag) := by
  have hl : lag 0 ≤ m := by simpa using hcap 0 (by omega)
  have hz2 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz (sub_nonneg.mpr hz1), hz1]
  have hp := probability_bounds z hz
  have hq := probability_bounds (z^2) (sq_nonneg z)
  let a := centered (probability z) (w*theta)
  let b := centered (probability (z^2)) ((2*w)*theta)
  have ha : ‖a‖ ≤ 1 := centered_norm_le_one _ _ hp.1 hp.2
  have hb : ‖b‖ ≤ 1 := centered_norm_le_one _ _ hq.1 hq.2
  have hmerge : ‖b-a^2‖ ≤ 9*probability z*(w*theta)^2 := by
    simpa only [a,b,mul_assoc] using centered_merge_cost
      (probability z) (probability (z^2)) (w*theta) hp.1 hp.2 hq.1
      (probability_child_le z hz hz1)
  have ht := path_comparison d (m/2) (z^2) (2*w) theta (fun i => lag (i+1))
    (sq_nonneg z) hz2 (cap_tail d m lag hcap)
  have hs := root_step a b _ _ m (lag 0) hl ha hb
    (pathC_norm_le_one d (m/2) (z^2) (2*w) theta _ (sq_nonneg z))
    (pathC_norm_le_one d (m/2) (z^2) (2*w) theta (fun _ => 0) (sq_nonneg z))
    _ _ hmerge ht
  simpa only [pathC, Nat.sub_zero, pow_zero, mul_one, mergeWeight,
    show (lag 0:ℝ)*(9*probability z*(w*theta)^2) +
      9*theta^2*mergeWeight d (z^2) (2*w) (fun i => lag (i+1)) =
      9*theta^2*(w^2*probability z*(lag 0:ℝ) +
      mergeWeight d (z^2) (2*w) (fun i => lag (i+1))) by ring,
    a,b] using hs

#print axioms centered_merge_cost
#print axioms retained_root_comparison

end
end Swarm.BBFM7.DirectReferenceComparison
