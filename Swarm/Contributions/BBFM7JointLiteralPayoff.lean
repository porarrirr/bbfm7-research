import Swarm.Contributions.BBFM7AggregateLoss
import Swarm.Contributions.BBFM7AdaptivePhaseMoments
import Mathlib.Tactic

/-! The normalized conditional law used by the complex Fourier product
is exactly the literal real-tilted adaptive lag law.  No independent
actual lags or identification of two probability laws is assumed. -/

open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.JointLiteralPayoff

open SourcePathKernel.JointMoments SourcePathKernel.JointMoments.AggregateLoss
open LiteralDyadicPaths AdaptivePhase

noncomputable section

private lemma tilt_square (z : ℝ) (w : ℕ) :
    (z^w)^2 = z^(2*w) := by
  rw [← pow_mul, Nat.mul_comm w 2]

private theorem tilt_ratio_pos (z : ℝ) (hz : 0 ≤ z) (w : ℕ) :
    0 < tiltRatio z w := by
  unfold tiltRatio
  positivity

private theorem tilt_ratio_le_one (z : ℝ) (hz : 0 ≤ z) (w : ℕ) :
    tiltRatio z w ≤ 1 := by
  unfold tiltRatio
  rw [← tilt_square]
  apply (div_le_iff₀ (show 0 < (1+z^w)^2 by positivity)).2
  nlinarith only [pow_nonneg hz w]

private theorem base_mass_pos (z : ℝ) (hz : 0 ≤ z) (d m w : ℕ) :
    0 < baseMass z d m w := by
  induction d generalizing m w with
  | zero => norm_num [baseMass]
  | succ d ih =>
    rw [baseMass]
    exact mul_pos (by positivity) (ih (m/2) (2*w))

private theorem literal_mass_pos (r : ℕ → ℝ) (hr : ∀ w, 0 < r w)
    (d m a w : ℕ) : 0 < LiteralDyadicPaths.mass r d m a w := by
  induction d generalizing m a w with
  | zero => norm_num [LiteralDyadicPaths.mass]
  | succ d ih =>
    rw [LiteralDyadicPaths.mass, layerMass]
    let f : ℕ → ℝ := fun j =>
      r w^(m-(0+j))*LiteralDyadicPaths.mass r d (m/2) ((0+j)/2) (2*w)
    change 0 < ∑ j ∈ range (a+1-0), f j
    have h0 : 0 < f 0 := mul_pos (pow_pos (hr w) _)
      (ih (m/2) ((0+0)/2) (2*w))
    exact h0.trans_le (Finset.single_le_sum (f := f)
      (fun j _ => mul_nonneg (pow_nonneg (hr w).le _)
        (ih (m/2) ((0+j)/2) (2*w)).le)
      (show 0 ∈ range (a+1-0) by simp))

theorem literal_cut_pos (r : ℕ → ℝ) (hr : ∀ w, 0 < r w)
    (d m b a w : ℕ) (hb : b ≤ a) :
    0 < cutMass r d m b a w := by
  cases d with
  | zero => norm_num [cutMass]
  | succ d =>
    rw [cutMass, layerMass]
    let f : ℕ → ℝ := fun j =>
      r w^(m-(b+j))*LiteralDyadicPaths.mass r d (m/2) ((b+j)/2) (2*w)
    change 0 < ∑ j ∈ range (a+1-b), f j
    have h0 : 0 < f 0 := mul_pos (pow_pos (hr w) _)
      (literal_mass_pos r hr d (m/2) ((b+0)/2) (2*w))
    exact h0.trans_le (Finset.single_le_sum (f := f)
      (fun j _ => mul_nonneg (pow_nonneg (hr w).le _)
        (literal_mass_pos r hr d (m/2) ((b+j)/2) (2*w)).le)
      (show 0 ∈ range (a+1-b) by rw [mem_range]; omega))

/-- Exact factorization of the protected prefix at an arbitrary dyadic
stride. The common baseline is independent of the prefix cutoff. -/
theorem prefix_mass_factor (z : ℝ) (hz : 0 ≤ z)
    (d m a w : ℕ) (hd : m < 2^d) (ha : a ≤ m) :
    SourcePathKernel.mass (z^w) (prefixNumerator m a) =
      baseMass z d m w * LiteralDyadicPaths.mass (tiltRatio z) d m a w := by
  have h := eval_source_prefix z hz d m a w hd ha
  change ((prefixNumerator m a).comp (X^w)).eval₂ (Int.castRingHom ℝ) z = _ at h
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h
  exact h

private theorem local_factor (z : ℝ) (hz : 0 ≤ z)
    (m j w : ℕ) (hj : j ≤ m) :
    (1+z^w)^(2*j)*(1+z^(2*w))^(m-j) =
      (1+z^w)^(2*m)*(tiltRatio z w)^(m-j) := by
  have hp : (1+z^w) ≠ 0 := by positivity
  unfold tiltRatio
  let A : ℝ := 1+z^w
  let B : ℝ := 1+z^(2*w)
  change A^(2*j)*B^(m-j) = A^(2*m)*(B/A^2)^(m-j)
  rw [show 2*m=2*j+2*(m-j) by omega, pow_add A (2*j) (2*(m-j)),
    div_pow, pow_mul A 2 (m-j)]
  have hA : A ≠ 0 := hp
  have hD : (A^2)^(m-j) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hA)
  field_simp [hD, hA]

theorem block_mass_factor (z : ℝ) (hz : 0 ≤ z)
    (d m j w : ℕ) (hd : m/2 < 2^d) (hj : j ≤ m) :
    SourcePathKernel.mass (z^w) (sourceBlock m j) =
      baseMass z (d+1) m w *
        ((tiltRatio z w)^(m-j) *
          LiteralDyadicPaths.mass (tiltRatio z) d (m/2) (j/2) (2*w)) := by
  rw [SourcePathKernel.mass_block m j hj, tilt_square,
    prefix_mass_factor z hz d (m/2) (j/2) (2*w) hd (by omega),
    local_factor z hz m j w hj, baseMass]
  ring

/-- Reflect excess e=a-b-j into the literal root index b+j, and cancel
the common real baseline in every term, even for arbitrary signed f. -/
theorem reflected_weight_sum (z : ℝ) (hz : 0 ≤ z)
    (d m a b w : ℕ) (hd : m/2 < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (f : ℕ → ℝ) :
    SourcePathKernel.weighted (SourcePathKernel.excessWeight m a b (z^w))
        (fun e => f (m-a+e)) (a-b+1) =
      baseMass z (d+1) m w * ∑ j ∈ range (a+1-b),
        (tiltRatio z w)^(m-(b+j)) *
          LiteralDyadicPaths.mass (tiltRatio z) d (m/2) ((b+j)/2) (2*w) *
          f (m-(b+j)) := by
  calc
    _ = ∑ j ∈ range (a-b+1),
        SourcePathKernel.excessWeight m a b (z^w) (a-b+1-1-j) *
          f (m-a+(a-b+1-1-j)) := by
      unfold SourcePathKernel.weighted
      exact (Finset.sum_range_reflect
        (fun e => SourcePathKernel.excessWeight m a b (z^w) e *
          f (m-a+e)) (a-b+1)).symm
    _ = _ := by
      rw [Finset.mul_sum, show a+1-b=a-b+1 by omega]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have he : a-b-j ≤ a-b := by omega
      have hidx : b+j ≤ m := by omega
      rw [show a-b+1-1-j=a-b-j by omega,
        SourcePathKernel.excessWeight, ite_eq_left he,
        show a-(a-b-j)=b+j by omega,
        show m-a+(a-b-j)=m-(b+j) by omega,
        block_mass_factor z hz d m (b+j) w hd hidx]
      ring

theorem conditional_literal (z : ℝ) (hz : 0 ≤ z)
    (d m a b w : ℕ) (hd : m/2 < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (f : ℕ → ℝ) :
    conditional m a b (z^w) f =
      (∑ j ∈ range (a+1-b), (tiltRatio z w)^(m-(b+j)) *
        LiteralDyadicPaths.mass (tiltRatio z) d (m/2) ((b+j)/2) (2*w) *
        f (m-(b+j))) / cutMass (tiltRatio z) (d+1) m b a w := by
  have hden : SourcePathKernel.weighted
      (SourcePathKernel.excessWeight m a b (z^w)) (fun _ => 1) (a-b+1) =
        baseMass z (d+1) m w * cutMass (tiltRatio z) (d+1) m b a w := by
    simpa only [mul_one, cutMass, layerMass] using
      reflected_weight_sum z hz d m a b w hd ha hb (fun _ => 1)
  rw [conditional, reflected_weight_sum z hz d m a b w hd ha hb f, hden]
  have hB := base_mass_pos z hz (d+1) m w
  have hC := literal_cut_pos (tiltRatio z) (tilt_ratio_pos z hz) (d+1) m b a w hb
  field_simp [hB.ne', hC.ne']

/-- Additive lag functional, including any deterministic initial shift. -/
def lagTotal (B : ℕ → ℝ) : ℕ → ℕ → (ℕ → ℕ) → ℝ → ℝ
  | 0, _, _, x => x
  | d+1, w, l, x =>
    lagTotal B d (2*w) (fun i => l (i+1)) (x+B w*(l 0:ℝ))

theorem lagTotal_sum (B : ℕ → ℝ) (d w : ℕ) (l : ℕ → ℕ) (x : ℝ) :
    lagTotal B d w l x =
      x + ∑ i ∈ range d, B (w*2^i)*(l i:ℝ) := by
  induction d generalizing w l x with
  | zero => simp [lagTotal]
  | succ d ih =>
    rw [lagTotal, ih, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ]
    have he (i : ℕ) : 2*w*2^i = w*(2^i*2) := by ring
    simp_rw [he]
    ring

/-- The exact law identification. This holds for every real payoff F,
not merely for monotone functions or moments. Root cutoff b=0 gives
numB, b=1 the retained positive-core law. -/
theorem jointExpect_mul_eq (z : ℝ) (hz : 0 ≤ z)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (B : ℕ → ℝ) (F : ℝ → ℝ) (x : ℝ) :
    cutMass (tiltRatio z) d m b a w *
      jointExpect d m a b (z^w) (fun l => F (lagTotal B d w l x)) =
      actualLagPay (tiltRatio z) B F d m b a w x := by
  induction d generalizing m a b w x with
  | zero => simp [cutMass, jointExpect, lagTotal, actualLagPay]
  | succ d ih =>
    have hd' : m/2 < 2^d := by rw [pow_succ] at hd; omega
    have hC := literal_cut_pos (tiltRatio z) (tilt_ratio_pos z hz) (d+1) m b a w hb
    rw [jointExpect, conditional_literal z hz d m a b w hd' ha hb,
      mul_comm (cutMass (tiltRatio z) (d+1) m b a w),
      div_mul_cancel₀ _ hC.ne', actualLagPay]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hidx : b+j ≤ m := by omega
    have hlag : m-(m-(b+j)) = b+j := by omega
    have h := ih (m := m/2) (a := (b+j)/2) (b := 0) (w := 2*w)
      (x := x+B w*((m-(b+j):ℕ):ℝ)) hd' (by omega) (by omega)
    rw [cutMass_zero_lo] at h
    simp only [lagTotal, consLag, hlag, tilt_square]
    rw [mul_assoc, h]

/-- Transfer the verified adaptive domination to the normalized law
already used for the actual Fourier product. -/
theorem joint_lag_compare (z : ℝ) (hz : 0 ≤ z)
    (ρ B : ℕ → ℝ) (K : ℕ → ℕ → ℕ) (F : ℝ → ℝ)
    (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, tiltRatio z w ≤ ρ w ∨ ρ w = 1)
    (hB : ∀ w, 0 ≤ B w) (hK : ∀ n w, n ≤ K n w) (hF : Monotone F)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (p x : ℝ) (hp : ((m-a:ℕ):ℝ) ≤ p) :
    jointExpect d m a b (z^w) (fun l => F (lagTotal B d w l x)) ≤
      refLagPay ρ B K F d m w p x := by
  apply le_of_mul_le_mul_left _ (literal_cut_pos (tiltRatio z)
    (tilt_ratio_pos z hz) d m b a w hb)
  rw [jointExpect_mul_eq z hz d m a b w hd ha hb B F x]
  exact actual_lag_compare (tiltRatio z) ρ B K F (tiltRatio_nonneg z hz)
    hρ hρ' hdom hB hK hF d m b a w p x ha hb hp

/-- The Gaussian mixture signed-square charge under the actual
normalized Fourier law, not an independent approximation to that law. -/
theorem joint_signed_square (z : ℝ) (hz : 0 ≤ z)
    (ρ B : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, tiltRatio z w ≤ ρ w ∨ ρ w = 1)
    (hB : ∀ w, 0 ≤ B w) (hK : ∀ n w, n ≤ K n w)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (p x S : ℝ) (hp : ((m-a:ℕ):ℝ) ≤ p) (hx : 0 ≤ x) :
    jointExpect d m a b (z^w) (fun l => (S-lagTotal B d w l x)^2) ≤
      S^2+(x-S+lagCoeff B d w*p+refOffset ρ B K d m w)^2+
        refVariance ρ B K d m w := by
  apply le_of_mul_le_mul_left _ (literal_cut_pos (tiltRatio z)
    (tilt_ratio_pos z hz) d m b a w hb)
  rw [jointExpect_mul_eq z hz d m a b w hd ha hb B
    (fun y => (S-y)^2) x]
  exact actual_signed_square (tiltRatio z) ρ B K (tiltRatio_nonneg z hz)
    hρ hρ' hdom hB hK d m b a w p x S ha hb hp hx

/-- Tunable rational quadratic majorant of the adverse side of the
saddle displacement. No square root is required in certificate replay. -/
theorem adverse_quadratic (y S t : ℝ) (_ht : 0 < t) :
    (4*t)*max 0 (y-S) ≤ (y-(S-t))^2 := by
  by_cases h : y-S ≤ 0
  · rw [max_eq_left h, mul_zero]
    exact sq_nonneg _
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h))]
    nlinarith only [sq_nonneg (y-S-t)]

/-- One-sided phase/Taylor cross payment, with the same normalized
actual path law as the signed Gaussian mixture. -/
theorem joint_adverse_payment (z : ℝ) (hz : 0 ≤ z)
    (ρ B : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, tiltRatio z w ≤ ρ w ∨ ρ w = 1)
    (hB : ∀ w, 0 ≤ B w) (hK : ∀ n w, n ≤ K n w)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (p x S t : ℝ) (hp : ((m-a:ℕ):ℝ) ≤ p) (hx : 0 ≤ x) (ht : 0 < t) :
    jointExpect d m a b (z^w) (fun l => max 0 (lagTotal B d w l x-S)) ≤
      ((x-S+t+lagCoeff B d w*p+refOffset ρ B K d m w)^2+
        refVariance ρ B K d m w)/(4*t) := by
  have hp0 : 0 ≤ p := (Nat.cast_nonneg _).trans hp
  have h4 : 0 < 4*t := by positivity
  have hm : Monotone (fun y : ℝ => (4*t)*max 0 (y-S)) := by
    intro y y' hyy'
    exact mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub_right hyy' S)) h4.le
  have h1 := joint_lag_compare z hz ρ B K (fun y => (4*t)*max 0 (y-S))
    hρ hρ' hdom hB hK hm d m a b w hd ha hb p x hp
  have h2 := refLagPay_payoff_le ρ B K (fun y => (4*t)*max 0 (y-S))
    (fun y => 0+(y-(S-t))^2) hρ hρ' hB
    (fun y _ => by simpa only [zero_add] using adverse_quadratic y S t ht)
    d m w p x hp0 hx
  rw [refLagPay_square] at h2
  have h := h1.trans h2
  rw [joint_scale d m a b ha (z^w) (pow_nonneg hz w) (4*t)
    (fun l => max 0 (lagTotal B d w l x-S))] at h
  apply (le_div_iff₀ h4).2
  convert h using 1 <;> ring

/-- Actual scaled reference-mean deficit per omitted pair, including
merged bits.  For z=exp(-lambda) these are the weights in the shifted
Gaussian mixture certificate. -/
def deficitCoeff (z lam : ℝ) (w : ℕ) : ℝ :=
  2*lam*(w:ℝ)*(prob (z^w)-prob ((z^w)^2))

theorem deficitCoeff_nonneg (z lam : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hlam : 0 ≤ lam) (w : ℕ) :
    0 ≤ deficitCoeff z lam w := by
  have hw : z^w ≤ 1 := by
    induction w with
    | zero => simp
    | succ w ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hz.le).trans (by simpa using hz1)
  unfold deficitCoeff
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (prob_square_le (z^w) (pow_pos hz _) hw))

/-- A concrete all-depth payment for the original source. No stochastic
premise remains: the reference ratios are the actual tilt ratios, and
the caps are the actual layer capacities. The caller chooses any
positive rational tuning parameter t. -/
theorem source_adverse_deficit (z lam S t : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hlam : 0 ≤ lam) (ht : 0 < t) (d m : ℕ) (hd : m < 2^d) :
    jointExpect d m m 0 z (fun l =>
      max 0 ((∑ i ∈ range d, deficitCoeff z lam (2^i)*(l i:ℝ))-S)) ≤
      ((refOffset (tiltRatio z) (deficitCoeff z lam) (fun n _ => n) d m 1-S+t)^2+
        refVariance (tiltRatio z) (deficitCoeff z lam) (fun n _ => n) d m 1)/(4*t) := by
  have h := joint_adverse_payment z hz.le (tiltRatio z) (deficitCoeff z lam)
    (fun n _ => n) (tiltRatio_nonneg z hz.le) (tilt_ratio_le_one z hz.le)
    (fun _ => Or.inl le_rfl) (deficitCoeff_nonneg z lam hz hz1 hlam)
    (fun _ _ => le_rfl) d m m 0 1 hd le_rfl (Nat.zero_le m)
    0 0 S t (by simp) le_rfl ht
  simp only [pow_one, lagTotal_sum, zero_add, one_mul, mul_zero, add_zero] at h
  convert h using 1
  ring

/-- Direct interval-compatible transport: only the reference coefficients
are enlarged, never the nonmonotone actual payoff itself. -/
theorem joint_lag_compare_upper (z : ℝ) (hz : 0 ≤ z)
    (ρ A B : ℕ → ℝ) (K : ℕ → ℕ → ℕ) (F : ℝ → ℝ)
    (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, tiltRatio z w ≤ ρ w ∨ ρ w = 1)
    (hAB : ∀ w, A w ≤ B w) (hB : ∀ w, 0 ≤ B w)
    (hK : ∀ n w, n ≤ K n w) (hF : Monotone F)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (p x X : ℝ) (hp : ((m-a:ℕ):ℝ) ≤ p) (hx : x ≤ X) :
    jointExpect d m a b (z^w) (fun l => F (lagTotal A d w l x)) ≤
      refLagPay ρ B K F d m w p X := by
  apply le_of_mul_le_mul_left _ (literal_cut_pos (tiltRatio z)
    (tilt_ratio_pos z hz) d m b a w hb)
  rw [jointExpect_mul_eq z hz d m a b w hd ha hb A F x]
  exact (actualLagPay_weights_le (tiltRatio z) A B F (tiltRatio_nonneg z hz)
    hAB hF d m b a w x X hx).trans
      (actual_lag_compare (tiltRatio z) ρ B K F (tiltRatio_nonneg z hz)
        hρ hρ' hdom hB hK hF d m b a w p X ha hb hp)

theorem joint_signed_square_upper (z : ℝ) (hz : 0 ≤ z)
    (ρ A B : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, tiltRatio z w ≤ ρ w ∨ ρ w = 1)
    (hA : ∀ w, 0 ≤ A w) (hAB : ∀ w, A w ≤ B w)
    (hK : ∀ n w, n ≤ K n w)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (p x X S : ℝ) (hp : ((m-a:ℕ):ℝ) ≤ p) (hx : 0 ≤ x) (hX : x ≤ X) :
    jointExpect d m a b (z^w) (fun l => (S-lagTotal A d w l x)^2) ≤
      S^2+(X-S+lagCoeff B d w*p+refOffset ρ B K d m w)^2+
        refVariance ρ B K d m w := by
  apply le_of_mul_le_mul_left _ (literal_cut_pos (tiltRatio z)
    (tilt_ratio_pos z hz) d m b a w hb)
  rw [jointExpect_mul_eq z hz d m a b w hd ha hb A (fun y => (S-y)^2) x]
  exact actual_signed_square_upper (tiltRatio z) ρ A B K
    (tiltRatio_nonneg z hz) hρ hρ' hdom hA hAB hK
    d m b a w p x X S ha hb hp hx hX

/-- Exact deficit formula in the same levelTilt indexing as #325. -/
theorem levelTilt_pow_eq (i : ℕ) (z : ℝ) : levelTilt i z = z^(2^i:ℕ) := by
  induction i with
  | zero => simp [levelTilt]
  | succ i ih =>
    rw [levelTilt_step, ih, ← pow_mul, pow_succ]

theorem deficit_sum_eq (d : ℕ) (z lam : ℝ) (l : ℕ → ℕ) :
    (∑ i ∈ range d, deficitCoeff z lam (2^i)*(l i:ℝ)) =
      lam * ∑ i ∈ range d, 2*(2:ℝ)^i*
        (prob (levelTilt i z)-prob ((levelTilt i z)^2))*(l i:ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [levelTilt_pow_eq]
  unfold deficitCoeff
  push_cast
  ring

/-- Signed Gaussian second-moment payment with all stochastic
domination hypotheses instantiated at the actual original source. -/
theorem source_signed_deficit (z lam S : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hlam : 0 ≤ lam) (d m : ℕ) (hd : m < 2^d) :
    jointExpect d m m 0 z (fun l =>
      (S-(∑ i ∈ range d, deficitCoeff z lam (2^i)*(l i:ℝ)))^2) ≤
      S^2+(refOffset (tiltRatio z) (deficitCoeff z lam) (fun n _ => n) d m 1-S)^2+
        refVariance (tiltRatio z) (deficitCoeff z lam) (fun n _ => n) d m 1 := by
  have h := joint_signed_square z hz.le (tiltRatio z) (deficitCoeff z lam)
    (fun n _ => n) (tiltRatio_nonneg z hz.le) (tilt_ratio_le_one z hz.le)
    (fun _ => Or.inl le_rfl) (deficitCoeff_nonneg z lam hz hz1 hlam)
    (fun _ _ => le_rfl) d m m 0 1 hd le_rfl (Nat.zero_le m)
    0 0 S (by simp) le_rfl
  simp only [pow_one, lagTotal_sum, zero_add, one_mul, mul_zero, add_zero] at h
  convert h using 1
  ring

end
end Swarm.BBFM7.JointLiteralPayoff
