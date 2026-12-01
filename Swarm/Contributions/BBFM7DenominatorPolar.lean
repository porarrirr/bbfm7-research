import Swarm.Contributions.BBFM7DenominatorDeletion
import Swarm.Contributions.BBFM7OuterDependentMoments

/-!
The exact digit-product potential gives an all-angle lower bound for the
actual complex path modulus. The resulting deterministic quadratic loss
replaces the stochastic mergePathLoss expectation in the signed polar route.
-/

open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss
open Swarm.BBFM7.SourcePathKernel.JointFourier
open Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits

namespace Swarm.BBFM7.DenominatorDeletion

noncomputable section

def ampSeq (z : ℝ) (t : ℂ) (i : ℕ) : ℝ :=
  ‖(1+t^(2^i))/(1+(z:ℂ)^(2^i))‖

lemma ampSeq_zero (z : ℝ) (t : ℂ) :
    ampSeq z t 0 = ‖(1+t)/(1+(z:ℂ))‖ := by simp [ampSeq]

lemma ampSeq_one (z : ℝ) (t : ℂ) :
    ampSeq z t 1 = ‖(1+t^2)/(1+(z:ℂ)^2)‖ := by norm_num [ampSeq]

lemma ampSeq_shift (z : ℝ) (t : ℂ) :
    shift (ampSeq z t) = ampSeq (z^2) (t^2) := by
  funext i
  have he : (2:ℕ)^(i+1) = 2*2^i := by rw [pow_succ]; ring
  simp only [shift,ampSeq,he,pow_mul,Complex.ofReal_pow]

lemma norm_den (z : ℝ) (i : ℕ) (hz : 0 ≤ z) :
    ‖1+(z:ℂ)^(2^i)‖ = 1+z^(2^i) := by
  have h : (1+(z:ℂ)^(2^i)) = ((1+z^(2^i):ℝ):ℂ) := by push_cast; ring
  rw [h,Complex.norm_of_nonneg (by positivity)]

lemma ampSeq_bounds (z : ℝ) (t : ℂ) (hz : 0 ≤ z) (ht : ‖t‖ = z) :
    ∀ i, 0 ≤ ampSeq z t i ∧ ampSeq z t i ≤ 1 := by
  intro i
  refine ⟨norm_nonneg _,?_⟩
  have h := norm_add_le (1:ℂ) (t^(2^i))
  rw [norm_one,norm_pow,ht] at h
  unfold ampSeq
  rw [norm_div,norm_den z i hz]
  apply (div_le_iff₀ (show 0 < 1+z^(2^i) by positivity)).2
  simpa only [one_mul] using h

theorem pathProd_eq_norm (d m a : ℕ) (z : ℝ) (t : ℂ) (l : ℕ → ℕ)
    (hl : Valid d m a l) :
    pathProd d m (ampSeq z t) l = ‖charProduct d m z t l‖ := by
  induction d generalizing m a z t l with
  | zero => simp [pathProd,charProduct]
  | succ d ih =>
    obtain ⟨⟨_,hhi⟩,ht⟩ := hl
    rw [pathProd,ampSeq_zero,ampSeq_one,ampSeq_shift,
      ih (m/2) ((m-l 0)/2) (z^2) (t^2) (fun i => l (i+1)) ht]
    rw [charProduct,localRatio_bit_product,show m-(m-l 0)=l 0 by omega]
    simp only [norm_mul,norm_pow]

def refNorm (d m : ℕ) (z : ℝ) (t : ℂ) : ℝ :=
  ‖charProduct d m z t (fun _ => 0)‖

lemma refProd_eq_norm (d m : ℕ) (z : ℝ) (t : ℂ) :
    refProd d m (ampSeq z t) = refNorm d m z t := by
  rw [refProd_eq_zero_path,pathProd_eq_norm d m m z t _ (zero_valid d m)]
  rfl

/-- One normalized factor telescopes the distance to the geometric pole. -/
lemma digit_telescope (z : ℝ) (t : ℂ) (hz : 0 ≤ z) :
    ‖1-t^2‖*ampSeq z t 1 = ‖1-(t^2)^2‖/(1+z^2) := by
  have hden : ‖1+(z:ℂ)^2‖ = 1+z^2 := by simpa using norm_den z 1 hz
  rw [ampSeq_one,norm_div,hden,← mul_div_assoc,← norm_mul]
  rw [show (1-t^2)*(1+t^2) = 1-(t^2)^2 by ring]

lemma reverse_distance (z : ℝ) (t : ℂ) (ht : ‖t‖ = z) :
    1-z^2 ≤ ‖1-t^2‖ := by
  have h := norm_add_le (1-t^2) (t^2)
  rw [sub_add_cancel,norm_one,norm_pow,ht] at h
  linarith

/-- All extra digits start at stride 2, not stride 1. No discarded
high-scale term, exponential approximation, or probabilistic input. -/
theorem digit_potential (d : ℕ) (z : ℝ) (t : ℂ)
    (hz : 0 ≤ z) (ht : ‖t‖ = z) :
    1-z^2 ≤ ‖1-t^2‖*allDigits d (ampSeq z t) := by
  induction d generalizing z t with
  | zero => simpa only [allDigits,mul_one] using reverse_distance z t ht
  | succ d ih =>
    have hchild := ih (z^2) (t^2) (sq_nonneg z) (by rw [norm_pow,ht])
    calc
      1-z^2 = (1-(z^2)^2)/(1+z^2) := by
        field_simp [show 0 < 1+z^2 by positivity]; ring
      _ ≤ (‖1-(t^2)^2‖*allDigits d (ampSeq (z^2) (t^2)))/(1+z^2) :=
        div_le_div_of_nonneg_right hchild (by positivity)
      _ = (‖1-(t^2)^2‖/(1+z^2))*allDigits d (ampSeq (z^2) (t^2)) := by ring
      _ = ‖1-t^2‖*allDigits (d+1) (ampSeq z t) := by
        rw [← digit_telescope z t hz,allDigits,ampSeq_shift]
        ring

/-- The exact deterministic source modulus lower bound. This is stronger
than paying every positive merge loss separately: the whole arbitrary-depth
product loses at most the normalized geometric-pole ratio. -/
theorem actual_path_norm_ratio (d m : ℕ) (z : ℝ) (t : ℂ) (l : ℕ → ℕ)
    (hm : m < 2^d) (hz : 0 ≤ z) (ht : ‖t‖ = z)
    (hl : Valid d m m l) :
    refNorm d m z t*(1-z^2) ≤ ‖1-t^2‖*‖charProduct d m z t l‖ := by
  have hpath := actual_all_digits_product d m (ampSeq z t) l hm
    (ampSeq_bounds z t hz ht) hl
  rw [refProd_eq_norm,pathProd_eq_norm d m m z t l hl] at hpath
  calc
    _ ≤ refNorm d m z t*(‖1-t^2‖*allDigits d (ampSeq z t)) :=
      mul_le_mul_of_nonneg_left (digit_potential d z t hz ht) (norm_nonneg _)
    _ = ‖1-t^2‖*(refNorm d m z t*allDigits d (ampSeq z t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpath (norm_nonneg _)

/-- The result also holds directly for the literal joint expectation.
It is not a statement about independent or arbitrary bounded lags. -/
theorem actual_joint_norm_ratio (d m : ℕ) (z : ℝ) (t : ℂ)
    (hm : m < 2^d) (hz : 0 ≤ z) (ht : ‖t‖ = z) :
    refNorm d m z t*(1-z^2) ≤ ‖1-t^2‖ *
      jointExpect d m m 0 z (fun l => ‖charProduct d m z t l‖) := by
  have h := joint_mono_valid d m m 0 le_rfl z hz
    (fun _ => refNorm d m z t*(1-z^2))
    (fun l => ‖1-t^2‖*‖charProduct d m z t l‖)
    (fun l hl => actual_path_norm_ratio d m z t l hm hz ht hl)
  rw [joint_const d m m 0 le_rfl z hz, joint_scale d m m 0 le_rfl z hz] at h
  exact h

def poleCost (z : ℝ) : ℝ := 2*z^2/(1-z^2)^2

lemma centered_norm (z theta : ℝ) (hz : 0 ≤ z) :
    ‖centeredPoint z theta‖ = z := by
  unfold centeredPoint
  rw [norm_mul,Complex.norm_of_nonneg hz,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma centered_distance_sq (z theta : ℝ) :
    ‖1-(centeredPoint z theta)^2‖^2 =
      (1-z^2)^2+2*z^2*(1-Real.cos (2*theta)) := by
  rw [point_square,Complex.sq_norm,Complex.normSq_apply]
  simp only [centeredPoint,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  linear_combination z^4*(Real.sin_sq_add_cos_sq (2*theta))

/-- Elementary global tangent to the reciprocal square root, expressed
without a square root or any analytic subdivision. -/
theorem pole_tangent (z theta : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    ‖1-(centeredPoint z theta)^2‖*(1-poleCost z*theta^2) ≤ 1-z^2 := by
  let A := 1-z^2
  let q := poleCost z*theta^2
  let T := ‖1-(centeredPoint z theta)^2‖
  have hA : 0 < A := by
    dsimp [A]
    nlinarith only [mul_pos (sub_pos.mpr hz1) (show 0 < 1+z by linarith)]
  have hq : 0 ≤ q := by dsimp [q,poleCost]; positivity
  have hT : 0 ≤ T := norm_nonneg _
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 2*theta)
  have hcost := mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2*z^2 by positivity)
  have hsq : T^2 ≤ A^2+4*z^2*theta^2 := by
    dsimp [T,A]
    rw [centered_distance_sq]
    nlinarith only [hcost]
  have he : A^2*(1+2*q) = A^2+4*z^2*theta^2 := by
    dsimp [q,poleCost]
    change A^2*(1+2*(2*z^2/A^2*theta^2)) = _
    field_simp [hA.ne']; ring
  have hsq' : T^2 ≤ (A*(1+q))^2 := by
    calc
      _ ≤ A^2*(1+2*q) := by rw [he]; exact hsq
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg A) (sq_nonneg q)]
  have hupper : T ≤ A*(1+q) :=
    (sq_le_sq₀ hT (by positivity)).mp hsq'
  change T*(1-q) ≤ A
  by_cases hq1 : q ≤ 1
  · calc
      _ ≤ A*(1+q)*(1-q) := mul_le_mul_of_nonneg_right hupper (by linarith)
      _ ≤ A := by nlinarith only [mul_nonneg hA.le (sq_nonneg q)]
  · exact (mul_nonpos_of_nonneg_of_nonpos hT (by linarith)).trans hA.le

/-- All-angle quadratic reference amplitude lower bound. Its sole
coefficient is explicit in the tilt, independent of path, m, or depth. -/
theorem actual_path_norm_lower (d m : ℕ) (z theta : ℝ) (l : ℕ → ℕ)
    (hm : m < 2^d) (hz : 0 ≤ z) (hz1 : z < 1) (hl : Valid d m m l) :
    refNorm d m z (centeredPoint z theta)*(1-poleCost z*theta^2) ≤
      ‖charProduct d m z (centeredPoint z theta) l‖ := by
  let t := centeredPoint z theta
  have ht : ‖t‖ = z := centered_norm z theta hz
  have hA : 0 < 1-z^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hz1) (show 0 < 1+z by linarith)]
  have hp : 0 < ‖1-t^2‖ := hA.trans_le (reverse_distance z t ht)
  have h1 := actual_path_norm_ratio d m z t l hm hz ht hl
  have h2 := mul_le_mul_of_nonneg_left (pole_tangent z theta hz hz1)
    (show 0 ≤ refNorm d m z t from norm_nonneg _)
  apply (mul_le_mul_iff_of_pos_left hp).mp
  change ‖1-t^2‖*(refNorm d m z t*(1-poleCost z*theta^2)) ≤
    ‖1-t^2‖*‖charProduct d m z t l‖
  calc
    _ = refNorm d m z t*(‖1-t^2‖*(1-poleCost z*theta^2)) := by ring
    _ ≤ refNorm d m z t*(1-z^2) := h2
    _ ≤ _ := h1

/-- Exactly the adverse real-part loss relative to a fixed reference
cosine. This is not an assumed bound; it is an explicit source payoff. -/
def phaseLoss (d m k : ℕ) (z S theta : ℝ) (l : ℕ → ℕ) : ℝ :=
  max 0 (‖charProduct d m z (centeredPoint z theta) l‖*Real.cos (S*theta) -
    (centerFactor k theta*charProduct d m z (centeredPoint z theta) l).re)

/-- Literal signed source comparison with NO stochastic merge-loss term.
The only residual payment is the actual adverse phase loss. The signed
polar phase majorant in #478 can bound this payment separately. -/
theorem actual_source_no_merge_loss (d m k : ℕ) (z S theta : ℝ)
    (hm : m < 2^d) (hz : 0 ≤ z) (hz1 : z < 1)
    (hcos : 0 ≤ Real.cos (S*theta)) :
    refNorm d m z (centeredPoint z theta)*(1-poleCost z*theta^2)*Real.cos (S*theta) -
      jointExpect d m m 0 z (phaseLoss d m k z S theta) ≤
      ExactFourier.phase (numB (2*m)) z k theta := by
  let B := refNorm d m z (centeredPoint z theta)*
    (1-poleCost z*theta^2)*Real.cos (S*theta)
  let F := phaseLoss d m k z S theta
  have h := joint_mono_valid d m m 0 le_rfl z hz
    (fun l => B-F l)
    (fun l => (centerFactor k theta*charProduct d m z (centeredPoint z theta) l).re)
    (fun l hl => by
      have h1 := mul_le_mul_of_nonneg_right
        (actual_path_norm_lower d m z theta l hm hz hz1 hl) hcos
      have h2 := le_max_right (0:ℝ)
        (‖charProduct d m z (centeredPoint z theta) l‖*Real.cos (S*theta) -
          (centerFactor k theta*charProduct d m z (centeredPoint z theta) l).re)
      change B-F l ≤ _
      dsimp [B,F,phaseLoss]
      linarith only [h1,h2])
  rw [OuterDependentMoments.joint_sub d m m 0 le_rfl z hz,
    joint_const d m m 0 le_rfl z hz] at h
  change B-jointExpect d m m 0 z F ≤ jointPhase d m z k theta at h
  rw [jointPhase_eq d m hm z hz k theta] at h
  exact h

end

end Swarm.BBFM7.DenominatorDeletion

#print axioms Swarm.BBFM7.DenominatorDeletion.actual_path_norm_ratio
#print axioms Swarm.BBFM7.DenominatorDeletion.actual_source_no_merge_loss
