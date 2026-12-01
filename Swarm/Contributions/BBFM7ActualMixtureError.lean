import Swarm.Contributions.BBFM7ActualCenteredBits

/-! The exact first/second moments of the *same* bit list, and a
shift-preserving Gaussian error budget under the actual joint law.
No phase-square loss or variance replacement is charged in the
Fourier product comparison. -/
open Finset
open scoped BigOperators

namespace Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits
open JointMoments JointMoments.AggregateLoss
open Swarm.BBFM7.RetainedFourier
open Swarm.BBFM7.RetainedFourier.GoodPath
noncomputable section

def bitSum (f : ℝ × ℝ → ℝ) (l : List (ℝ × ℝ)) : ℝ :=
  (l.map f).sum

lemma bitSum_append (f : ℝ × ℝ → ℝ) (l r : List (ℝ × ℝ)) :
    bitSum f (l++r) = bitSum f l+bitSum f r := by
  simp [bitSum,List.map_append,List.sum_append]

lemma bitSum_replicate (f : ℝ × ℝ → ℝ) (n : ℕ) (a : ℝ × ℝ) :
    bitSum f (List.replicate n a) = (n:ℝ)*f a := by
  induction n with
  | zero => simp [bitSum]
  | succ n ih =>
    rw [List.replicate_succ]
    change f a+bitSum f (List.replicate n a) = _
    rw [ih,Nat.cast_succ]
    ring

lemma bitSum_layer (f : ℝ × ℝ → ℝ) (a : Layer) :
    bitSum f (layerBits a) =
      ((2*(a.cap-a.lag)-a.deleted:ℕ):ℝ)*f (probability a.tilt,a.stride)+
      (a.lag:ℝ)*f (probability (a.tilt^2),2*a.stride) := by
  rw [layerBits,bitSum_append,bitSum_replicate,bitSum_replicate]

lemma bitSum_path (f : ℝ × ℝ → ℝ) (l : List Layer) :
    bitSum f (pathBits l) = (l.map (fun a => bitSum f (layerBits a))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [pathBits,bitSum_append,ih,List.map_cons,List.sum_cons]

lemma range_map_sum (f : ℕ → ℝ) (d : ℕ) :
    ((List.range d).map f).sum = ∑ i ∈ range d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
    simp

lemma levelRow_div (i m : ℕ) : levelRow i m = m/2^i := by
  induction i generalizing m with
  | zero => simp [levelRow]
  | succ i ih =>
    rw [levelRow,ih,Nat.div_div_eq_div_mul,pow_succ,mul_comm (2^i:ℕ) 2]

lemma levelTilt_pow (i : ℕ) (z : ℝ) : levelTilt i z = z^(2^i:ℕ) := by
  induction i generalizing z with
  | zero => simp [levelTilt]
  | succ i ih =>
    rw [levelTilt,ih,← pow_mul,pow_succ,mul_comm (2^i:ℕ) 2]

/-- Exact dyadic moment transport, with the true floor capacities and
merged bit counts. The same formula applies to all bit payoffs. -/
theorem actual_bitSum (d m : ℕ) (z : ℝ) (lag : ℕ → ℕ)
    (f : ℝ × ℝ → ℝ) :
    bitSum f (actualBits d m z lag) =
      ∑ i ∈ range d, (((2*(levelRow i m-lag i):ℕ):ℝ)*
        f (probability (levelTilt i z),(2:ℝ)^i)+
      (lag i:ℝ)*f (probability ((levelTilt i z)^2),2*(2:ℝ)^i)) := by
  rw [actualBits,bitSum_path,layers_eq_range,List.map_map]
  simp only [Function.comp_apply,bitSum_layer,Nat.sub_zero,one_mul,range_map_sum,
    levelRow_div,levelTilt_pow]

def refMean (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, 2*(levelRow i m:ℝ)*(2:ℝ)^i*probability (levelTilt i z)

def refVariance (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, 2*(levelRow i m:ℝ)*((2:ℝ)^i)^2*
    variance (probability (levelTilt i z))

def meanLoss (d : ℕ) (z : ℝ) (lag : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range d, 2*(2:ℝ)^i*
    (probability (levelTilt i z)-probability ((levelTilt i z)^2))*(lag i:ℝ)

def varShift (d : ℕ) (z : ℝ) (lag : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range d, ((2:ℝ)^i)^2*
    (4*variance (probability ((levelTilt i z)^2))-
      2*variance (probability (levelTilt i z)))*(lag i:ℝ)

theorem actual_mean (d m : ℕ) (z : ℝ) (lag : ℕ → ℕ) (h : CapOK d m lag) :
    bitsMean (actualBits d m z lag) = refMean d m z-meanLoss d z lag := by
  change bitSum (fun a => a.1*a.2) (actualBits d m z lag) = _
  rw [actual_bitSum,refMean,meanLoss,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hl : lag i ≤ levelRow i m := by
    rw [levelRow_div]
    exact h i (Finset.mem_range.mp hi)
  push_cast [Nat.cast_sub hl]
  ring

theorem actual_variance (d m : ℕ) (z : ℝ) (lag : ℕ → ℕ) (h : CapOK d m lag) :
    bitsVariance (actualBits d m z lag) = refVariance d m z+varShift d z lag := by
  change bitSum (fun a => variance a.1*a.2^2) (actualBits d m z lag) = _
  rw [actual_bitSum,refVariance,varShift,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hl : lag i ≤ levelRow i m := by
    rw [levelRow_div]
    exact h i (Finset.mem_range.mp hi)
  push_cast [Nat.cast_sub hl]
  ring

/-- Finite Jensen on the actual joint law, including a zero phase
budget. This does not require a division by the phase norm. -/
theorem joint_abs_mean_le (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hsq : jointExpect d m m 0 z (fun l => (f l)^2) ≤ A^2) :
    jointExpect d m m 0 z (fun l => |f l|) ≤ A := by
  let E := jointExpect d m m 0 z
  let M := E (fun l => |f l|)
  have hM : 0 ≤ M := by
    have h := joint_mono d m m 0 le_rfl z hz (fun _ => 0)
      (fun l => |f l|) (fun l => abs_nonneg (f l))
    rw [joint_const d m m 0 le_rfl z hz] at h
    exact h
  have hn := joint_mono d m m 0 le_rfl z hz (fun _ => 0)
    (fun l => (|f l|-M)^2) (fun l => sq_nonneg _)
  rw [joint_const d m m 0 le_rfl z hz] at hn
  have he : (fun l => (|f l|-M)^2) =
      (fun l => 1*(f l)^2+(-2*M)*|f l|+M^2) := by
    funext l
    nlinarith only [sq_abs (f l)]
  rw [he,joint_linear d m m 0 le_rfl z hz] at hn
  change 0 ≤ 1*E (fun l => (f l)^2)+(-2*M)*M+M^2 at hn
  change E (fun l => (f l)^2) ≤ A^2 at hsq
  change M ≤ A
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < M+A by linarith)
  nlinarith only [hp,hn,hsq]

/-- Actual supported-path bound lifted to the normalized joint law. -/
lemma joint_abs_cap (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ)
    (h : ∀ l, CapOK d m l → |f l| ≤ g l) :
    |jointExpect d m m 0 z f| ≤ jointExpect d m m 0 z g := by
  have hhi := joint_mono_cap d m m 0 le_rfl z hz f g
    (fun l hl => (le_abs_self (f l)).trans (h l hl))
  have hlo := joint_mono_cap d m m 0 le_rfl z hz
    (fun l => (-1)*g l) f (fun l hl => by
      have hp := h l hl
      have hf := neg_abs_le (f l)
      linarith only [hp,hf])
  rw [joint_scale d m m 0 le_rfl z hz] at hlo
  exact abs_le.mpr ⟨by linarith only [hlo],hhi⟩

def mixGaussian (d m : ℕ) (z theta : ℝ) (k : ℕ) : ℝ :=
  jointExpect d m m 0 z (fun l => shiftedGaussian (actualBits d m z l) theta (k:ℝ))

/-- The actual source phase compared to the Gaussian mixture at its
actual conditional means and variances. The phase appears ONLY in the
cubic cross term; no phase-square or variance-replacement error is
added. D is the retained-two bound, U and T the fourth and third
Taylor budgets; all are on the literal bit list. -/
theorem actual_mixture_error (d m : ℕ) (z theta : ℝ) (k : ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (D U T A : ℝ)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hphase : jointExpect (d+1) m m 0 z (fun l =>
      ((bitsMean (actualBits (d+1) m z l)-(k:ℝ))*theta)^2) ≤ A^2)
    (hpay : ∀ l, CapOK (d+1) m l →
      retained 2 (factors (actualBits (d+1) m z l) theta) ≤ D ∧
      sumE (factors (actualBits (d+1) m z l) theta) ≤ U ∧
      sumI (factors (actualBits (d+1) m z l) theta) ≤ T) :
    |jointPhase (d+1) m z k theta-mixGaussian (d+1) m z theta k| ≤
      D*(U+T^2/2+A*T) := by
  let E := jointExpect (d+1) m m 0 z
  let phase := fun l => (bitsMean (actualBits (d+1) m z l)-(k:ℝ))*theta
  let F := fun l => (centerFactor k theta *
    charProduct (d+1) m z (centeredPoint z theta) l).re
  let G := fun l => shiftedGaussian (actualBits (d+1) m z l) theta (k:ℝ)
  have hpt (l : ℕ → ℕ) (hl : CapOK (d+1) m l) :
      |F l-G l| ≤ D*(U+T^2/2+|phase l| *T) := by
    obtain ⟨hd,he,hi⟩ := hpay l hl
    let bs := actualBits (d+1) m z l
    let fs := factors bs theta
    have hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
      dsimp [bs]
      rw [actualBits_dyadic]
      apply path_probs
      exact dyadic_layers_ok m d 0 z l hz hz1
        (fun i h => hl i (by omega)) (Nat.zero_le _)
    have hf : ∀ a ∈ fs, Valid a := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact valid_bernoulli b.1 (b.2*theta) (hp b hb).1 (hp b hb).2
    have hi0 := (raw_nonneg fs hf).1
    change sumI fs ≤ T at hi
    have hisq : sumI fs ^ 2 ≤ T^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (add_nonneg hi0 hT)]
    have hpair : pairI fs ≤ T^2/2 :=
      (pairI_le_square fs).trans (by linarith only [hisq])
    have hsin : |Real.sin (phase l)| *sumI fs ≤ |phase l| *T :=
      mul_le_mul (Real.abs_sin_le_abs (x := phase l)) hi hi0 (abs_nonneg _)
    have hlocal := actual_retained_error d m z theta D k l hz hz1 hl hd
    change |F l-G l| ≤ D*(sumE fs+pairI fs+|Real.sin (phase l)| *sumI fs) at hlocal
    change sumE fs ≤ U at he
    exact hlocal.trans (mul_le_mul_of_nonneg_left
      (by linarith only [he,hpair,hsin]) hD)
  have hh := joint_abs_cap (d+1) m z hz (fun l => F l-G l)
    (fun l => D*(U+T^2/2+|phase l| *T)) hpt
  have e1 : (fun l => F l-G l) = (fun l => 1*F l+(-1)*G l+0) := by
    funext l
    ring
  have e2 : (fun l => U+T^2/2+|phase l| *T) =
      (fun l => T*|phase l|+0*|phase l|+(U+T^2/2)) := by
    funext l
    ring
  rw [e1,joint_linear (d+1) m m 0 le_rfl z hz,
    joint_scale (d+1) m m 0 le_rfl z hz D,e2,
    joint_linear (d+1) m m 0 le_rfl z hz] at hh
  change |1*E F+(-1)*E G+0| ≤
    D*(T*E (fun l => |phase l|)+0*E (fun l => |phase l|)+(U+T^2/2)) at hh
  have hmean := joint_abs_mean_le (d+1) m z hz phase A hA hphase
  change E (fun l => |phase l|) ≤ A at hmean
  have hcross := mul_le_mul_of_nonneg_left hmean hT
  change |E F-E G| ≤ D*(U+T^2/2+A*T)
  calc
    _ = |1*E F+(-1)*E G+0| := by ring_nf
    _ ≤ _ := hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hcross]) hD)

end
end Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits
