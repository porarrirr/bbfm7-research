import Swarm.Contributions.BBFM7JointLiteralPayoff

/-! Literal two-layer angular change of measure. The path coordinates are
the actual dependent dyadic source coordinates, not independent lags.
No previous-row log-concavity, Fourier error premise or external oracle is
used by these finite-law theorems. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.WeightedRootCurvature

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open LiteralDyadicPaths AdaptivePhase JointLiteralPayoff

noncomputable section

/-- Unnormalized arbitrary path payoff on the actual nested path set. -/
def pathPay (r : ℕ → ℝ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ((ℕ → ℕ) → ℝ) → ℝ
  | 0, _, _, _, _, F => F (fun _ => 0)
  | d+1, m, a, b, w, F =>
    ∑ j ∈ range (a+1-b), r w^(m-(b+j)) *
      pathPay r d (m/2) ((b+j)/2) 0 (2*w)
        (fun l => F (consLag (m-(b+j)) l))

theorem pathPay_one (r : ℕ → ℝ) (d m a b w : ℕ) :
    pathPay r d m a b w (fun _ => 1) = cutMass r d m b a w := by
  induction d generalizing m a b w with
  | zero => rfl
  | succ d ih =>
    rw [pathPay, cutMass, layerMass]
    apply sum_congr rfl
    intro j _
    rw [ih, cutMass_zero_lo]

theorem pathPay_scale (r : ℕ → ℝ) (d m a b w : ℕ)
    (c : ℝ) (F : (ℕ → ℕ) → ℝ) :
    pathPay r d m a b w (fun l => c*F l) =
      c*pathPay r d m a b w F := by
  induction d generalizing m a b w F with
  | zero => rfl
  | succ d ih =>
    simp only [pathPay]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [ih]
    ring

/-- Multiplicative lag payoff, with the same depth and strides as the source. -/
def weightProd (s : ℕ → ℝ) : ℕ → ℕ → (ℕ → ℕ) → ℝ
  | 0, _, _ => 1
  | d+1, w, l => s w^(l 0) * weightProd s d (2*w) (fun i => l (i+1))

theorem pathPay_reweight (r s : ℕ → ℝ) (d m a b w : ℕ)
    (F : (ℕ → ℕ) → ℝ) :
    pathPay r d m a b w (fun l => weightProd s d w l * F l) =
      pathPay (fun i => r i*s i) d m a b w F := by
  induction d generalizing m a b w F with
  | zero => simp [pathPay, weightProd]
  | succ d ih =>
    simp only [pathPay]
    apply sum_congr rfl
    intro j _
    have he :
        (fun l => weightProd s (d+1) w (consLag (m-(b+j)) l) *
          F (consLag (m-(b+j)) l)) =
        (fun l => s w^(m-(b+j)) *
          (weightProd s d (2*w) l * F (consLag (m-(b+j)) l))) := by
      funext l
      simp [weightProd, consLag, mul_assoc]
    rw [he, pathPay_scale, ih, mul_pow]
    ring

/-- Exact arbitrary-payoff source identity. The exhausting depth is
the same one used to identify the source polynomial. -/
theorem actual_pathPay (z : ℝ) (hz : 0 ≤ z)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (F : (ℕ → ℕ) → ℝ) :
    cutMass (tiltRatio z) d m b a w *
      jointExpect d m a b (z^w) F =
      pathPay (tiltRatio z) d m a b w F := by
  induction d generalizing m a b w F with
  | zero => simp [cutMass, jointExpect, pathPay]
  | succ d ih =>
    have hd' : m/2 < 2^d := by rw [pow_succ] at hd; omega
    have hp : ∀ i, 0 < tiltRatio z i := by
      intro i
      unfold tiltRatio
      positivity
    have hC := literal_cut_pos (tiltRatio z) hp (d+1) m b a w hb
    rw [jointExpect, conditional_literal z hz d m a b w hd' ha hb,
      mul_comm (cutMass (tiltRatio z) (d+1) m b a w),
      div_mul_cancel₀ _ hC.ne', pathPay]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hidx : b+j ≤ m := by omega
    have hlag : m-(m-(b+j)) = b+j := by omega
    have h := ih (m := m/2) (a := (b+j)/2) (b := 0) (w := 2*w)
      (F := fun l => F (consLag (m-(b+j)) l)) hd' (by omega) (by omega)
    rw [cutMass_zero_lo] at h
    have hpow : (z^w)^2 = z^(2*w) := by rw [← pow_mul, Nat.mul_comm w 2]
    simp only [hlag, hpow]
    rw [mul_assoc, h]

/-- Exact change of measure for every payoff, not only linear statistics.
Reweighting replaces each geometric ratio in the literal path sum. -/
theorem actual_reweighted_payoff (z : ℝ) (hz : 0 ≤ z)
    (s : ℕ → ℝ) (d m a b w : ℕ) (hd : m < 2^d)
    (ha : a ≤ m) (hb : b ≤ a) (F : (ℕ → ℕ) → ℝ) :
    cutMass (tiltRatio z) d m b a w *
      jointExpect d m a b (z^w) (fun l => weightProd s d w l * F l) =
      pathPay (fun i => tiltRatio z i*s i) d m a b w F := by
  rw [actual_pathPay z hz d m a b w hd ha hb, pathPay_reweight]

theorem actual_reweighted_normalizer (z : ℝ) (hz : 0 ≤ z)
    (s : ℕ → ℝ) (d m a b w : ℕ) (hd : m < 2^d)
    (ha : a ≤ m) (hb : b ≤ a) :
    cutMass (tiltRatio z) d m b a w *
      jointExpect d m a b (z^w) (weightProd s d w) =
      cutMass (fun i => tiltRatio z i*s i) d m b a w := by
  simpa only [mul_one, pathPay_one] using
    actual_reweighted_payoff z hz s d m a b w hd ha hb (fun _ => 1)

/-- After change of measure the conditional excess weights still have
the nested-source completion factor. The common minimum-lag power is
cancelled; no independent-geometric surrogate is used. -/
def modifiedExcess (r : ℕ → ℝ) (d m a b w e : ℕ) : ℝ :=
  if e ≤ a-b then
    r w^e * LiteralDyadicPaths.mass r d (m/2) ((a-e)/2) (2*w)
  else 0

theorem modifiedExcess_nonneg (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (d m a b w e : ℕ) : 0 ≤ modifiedExcess r d m a b w e := by
  unfold modifiedExcess
  split_ifs
  · exact mul_nonneg (pow_nonneg (hr w) _)
      (LiteralDyadicPaths.mass_nonneg r hr d (m/2) ((a-e)/2) (2*w))
  · exact le_rfl

theorem modifiedExcess_step (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (d m a b w e : ℕ) :
    modifiedExcess r d m a b w (e+1) ≤
      r w*modifiedExcess r d m a b w e := by
  by_cases he : e+1 ≤ a-b
  · have he' : e ≤ a-b := by omega
    simp only [modifiedExcess, ite_eq_left he, ite_eq_left he', pow_succ]
    have hmono := (LiteralDyadicPaths.mass_mono r hr d (m/2) (2*w))
      (show (a-(e+1))/2 ≤ (a-e)/2 by omega)
    calc
      _ ≤ (r w^e*r w)*LiteralDyadicPaths.mass r d (m/2) ((a-e)/2) (2*w) :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg (pow_nonneg (hr w) _) (hr w))
      _ = _ := by ring
  · rw [modifiedExcess, ite_eq_right he]
    exact mul_nonneg (hr w) (modifiedExcess_nonneg r hr d m a b w e)

/-- Actual conditional geometric MGF at an arbitrary prefix, including
the minimum lag induced by the preceding carry. -/
theorem conditional_excess_mgf (m a b : ℕ) (ha : a ≤ m)
    (z s : ℝ) (hz : 0 < z) (hs : 1 ≤ s) (hR : rho z*s < 1) :
    conditional m a b z (fun l => s^l) ≤
      s^(m-a)*((1-rho z)/(1-rho z*s)) := by
  let w := excessWeight m a b z
  let W := weighted w (fun _ => 1) (a-b+1)
  have hW : 0 < W := normalizer_pos m a b ha z hz.le
  have hden : 0 < 1-rho z*s := sub_pos.mpr hR
  have hm := actual_excess_mgf m a b ha z s hz hs
  change (1-rho z*s)*weighted w (fun i => s^i) (a-b+1) ≤ (1-rho z)*W at hm
  have hpay : weighted w (fun i => s^i) (a-b+1)/W ≤
      (1-rho z)/(1-rho z*s) := by
    calc
      _ ≤ ((1-rho z)*W/(1-rho z*s))/W :=
        div_le_div_of_nonneg_right
          ((le_div_iff₀ hden).2 (by simpa only [mul_comm] using hm)) hW.le
      _ = _ := by field_simp [hW.ne', hden.ne']
  unfold conditional
  change weighted w (fun i => s^(m-a+i)) (a-b+1)/W ≤ _
  simp only [pow_add, weighted_scale, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hpay (pow_nonneg (by linarith) _)

/-- This is the actual two-layer normalizer, with the carry dependency
paid explicitly. It bounds the positive exponential weight used in the
retained Fourier error; the two true lag coordinates are NOT independent. -/
theorem actual_two_layer_mgf (d m : ℕ) (z s t : ℝ)
    (hz : 0 < z) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (h1 : rho (z^2)*t < 1) (h0 : rho z*(s*t) < 1) :
    jointExpect (d+2) m m 0 z (fun l => s^(l 0)*t^(l 1)) ≤
      t*((1-rho (z^2))/(1-rho (z^2)*t))*
        ((1-rho z)/(1-rho z*(s*t))) := by
  let K := (1-rho (z^2))/(1-rho (z^2)*t)
  have hz2 : 0 < z^2 := sq_pos_of_pos hz
  have hK : 0 ≤ K := div_nonneg (sub_nonneg.mpr (rho_lt_one _ hz2).le) (sub_pos.mpr h1).le
  have hst : 1 ≤ s*t := by nlinarith only [hs, ht, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]
  change conditional m m 0 z (fun l =>
    jointExpect (d+1) (m/2) ((m-l)/2) 0 (z^2)
      (fun tail => s^l*t^(tail 0))) ≤ _
  have hpoint : ∀ l ≤ m, jointExpect (d+1) (m/2) ((m-l)/2) 0 (z^2)
        (fun tail => s^l*t^(tail 0)) ≤ (t*K)*(s*t)^l := by
    intro l hl
    have ha : (m-l)/2 ≤ m/2 := by omega
    rw [joint_scale _ _ _ _ ha _ hz2.le,
      joint_marginal (d+1) 0 _ _ _ (by omega) ha _ hz2.le]
    change s^l*conditional (m/2) ((m-l)/2) 0 (z^2) (fun j => t^j) ≤ _
    have h := conditional_excess_mgf (m/2) ((m-l)/2) 0 ha (z^2) t hz2 ht h1
    have hc : m/2-(m-l)/2 ≤ l+1 := by omega
    have hp : t^(m/2-(m-l)/2) ≤ t^(l+1) := pow_le_pow_right₀ ht hc
    calc
      _ ≤ s^l*(t^(m/2-(m-l)/2)*K) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) _)
      _ ≤ s^l*(t^(l+1)*K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hK)
          (pow_nonneg (by linarith) _)
      _ = _ := by rw [pow_succ, mul_pow]; ring
  calc
    _ ≤ conditional m m 0 z (fun l => (t*K)*(s*t)^l) :=
      conditional_mono m m 0 le_rfl z hz.le _ _ hpoint
    _ = (t*K)*conditional m m 0 z (fun l => (s*t)^l) := by
      simpa only [zero_mul, add_zero] using
        conditional_linear m m 0 le_rfl z hz.le
          (fun l => (s*t)^l) (fun _ => 0) (t*K) 0 0
    _ ≤ _ := by
      have h := conditional_excess_mgf m m 0 le_rfl z (s*t) hz hst h0
      simp only [Nat.sub_self, pow_zero, one_mul] at h
      exact mul_le_mul_of_nonneg_left h (mul_nonneg (by linarith) hK)

/-- Relative second moment for an arbitrary finite geometric-ratio
weight. The result retains the first moment in the centered square. -/
private theorem relative_second (w : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, w (i+1) ≤ r*w i) :
    (1-r)*weighted w (fun i => (i:ℝ)^2) (n+1) ≤
      (1+r)*weighted w (fun i => (i:ℝ)) (n+1) := by
  have h := affine_test w (fun i => (i:ℝ)^2-(i:ℝ)) r n hr hw
    (by
      intro i
      cases i with
      | zero => norm_num
      | succ i =>
        have hp : 0 ≤ (i:ℝ) := by positivity
        push_cast
        nlinarith only [hp, sq_nonneg (i:ℝ)])
    (by norm_num) hs
  have he : (fun i : ℕ => ((i+1:ℕ):ℝ)^2-((i+1:ℕ):ℝ)) =
      (fun i : ℕ => (i:ℝ)^2+(i:ℝ)) := by
    funext i
    push_cast
    ring
  rw [he, weighted_sub, weighted_add] at h
  nlinarith only [h]

/-- Centered quadratic under the modified ratio, without separately
discarding its negative linear term. K is the ratio inflation. -/
theorem weighted_centered_square (w : ℕ → ℝ) (R a K : ℝ) (n : ℕ)
    (hR0 : 0 ≤ R) (hR1 : R < 1) (ha : 0 ≤ a) (hK : 1 ≤ K)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, w (i+1) ≤ R*w i)
    (hfirst : a*R ≤ K*(1-R)) (hsecond : a*(1+R) ≤ 2*K*(1-R)) :
    weighted w (fun i => (a*(i:ℝ)-1)^2) (n+1) ≤
      (1+2*(K-1)*K)*weighted w (fun _ => 1) (n+1) := by
  let W := weighted w (fun _ => 1) (n+1)
  let E1 := weighted w (fun i => (i:ℝ)) (n+1)
  let E2 := weighted w (fun i => (i:ℝ)^2) (n+1)
  have hW : 0 ≤ W := by unfold W weighted; exact sum_nonneg (fun i _ => mul_nonneg (hw i) (by norm_num))
  have hE1 : 0 ≤ E1 := by unfold E1 weighted; exact sum_nonneg (fun i _ => mul_nonneg (hw i) (by positivity))
  have h := first_moment_payment w R n hR0 hw hs
  change (1-R)*E1 ≤ R*W at h
  have hs2 := relative_second w R n hR0 hw hs
  change (1-R)*E2 ≤ (1+R)*E1 at hs2
  have hden : 0 < 1-R := sub_pos.mpr hR1
  have hA : a*E1 ≤ K*W := by
    apply le_of_mul_le_mul_left _ hden
    calc
      (1-R)*(a*E1) = a*((1-R)*E1) := by ring
      _ ≤ a*(R*W) := mul_le_mul_of_nonneg_left h ha
      _ = (a*R)*W := by ring
      _ ≤ (K*(1-R))*W := mul_le_mul_of_nonneg_right hfirst hW
      _ = _ := by ring
  have hB : a*E2 ≤ 2*K*E1 := by
    apply le_of_mul_le_mul_left _ hden
    calc
      (1-R)*(a*E2) = a*((1-R)*E2) := by ring
      _ ≤ a*((1+R)*E1) := mul_le_mul_of_nonneg_left hs2 ha
      _ = (a*(1+R))*E1 := by ring
      _ ≤ (2*K*(1-R))*E1 := mul_le_mul_of_nonneg_right hsecond hE1
      _ = _ := by ring
  have hC := mul_le_mul_of_nonneg_left hB ha
  have hD := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*(K-1) by linarith)
  have he : (fun i : ℕ => (a*(i:ℝ)-1)^2) =
      (fun i : ℕ => a^2*(i:ℝ)^2+(-2*a)*(i:ℝ)+1) := by
    funext i
    ring
  rw [he]
  simp only [weighted_add, weighted_scale]
  change a^2*E2+(-2*a)*E1+W ≤ (1+2*(K-1)*K)*W
  nlinarith only [hC, hD]

/-- Literal modified completion weights inherit the centered payment
at every depth, not a separate, independently postulated root law. -/
theorem modified_centered_square (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (d m a b w : ℕ) (A K : ℝ) (hR : r w < 1)
    (hA : 0 ≤ A) (hK : 1 ≤ K)
    (hfirst : A*r w ≤ K*(1-r w))
    (hsecond : A*(1+r w) ≤ 2*K*(1-r w)) :
    weighted (modifiedExcess r d m a b w) (fun i => (A*(i:ℝ)-1)^2) (a-b+1) ≤
      (1+2*(K-1)*K)*weighted (modifiedExcess r d m a b w) (fun _ => 1) (a-b+1) :=
  weighted_centered_square _ _ _ _ _ (hr w) hR hA hK
    (modifiedExcess_nonneg r hr d m a b w)
    (modifiedExcess_step r hr d m a b w) hfirst hsecond

#print axioms actual_reweighted_payoff
#print axioms actual_reweighted_normalizer
#print axioms modifiedExcess_step
#print axioms actual_two_layer_mgf
#print axioms modified_centered_square

end
end Swarm.BBFM7.WeightedRootCurvature
