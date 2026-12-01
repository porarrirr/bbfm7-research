import Swarm.Contributions.BBFM7ActualCenteredBits
import Swarm.Contributions.BBFM7AllPathReserve

/-! Low-arc modulus estimate on the literal source path: only the root
and its first child layer are needed. In particular the weight is the
original q used in the Bellman moment ledger, not a new tilted law. -/

namespace Swarm.BBFM7.TwoLayerPolarDamping

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section

def v (z : ℝ) : ℝ := variance (probability z)
def cost (z t : ℝ) : ℝ := v z * (1-Real.cos t)

lemma v_eq (z : ℝ) (hz : 0 ≤ z) : v z = z/(1+z)^2 :=
  AllPathReserve.logistic_variance z hz

lemma v_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ v z := by
  rw [v_eq z hz]
  positivity

lemma cost_nonneg (z t : ℝ) (hz : 0 ≤ z) : 0 ≤ cost z t :=
  mul_nonneg (v_nonneg z hz) (sub_nonneg.mpr (Real.cos_le_one t))

lemma child_range (z : ℝ) (hz : 0 ≤ z) (h : z ≤ 1/3) : z^2 ≤ 1/3 := by
  nlinarith only [mul_nonneg hz (show 0 ≤ 1-z by linarith), h]

lemma twice_child_v (z : ℝ) (hz : 0 ≤ z) (h : z ≤ 1/3) :
    2*v (z^2) ≤ v z := by
  have h2 := pow_le_pow_left₀ hz h 2
  have h3 := pow_le_pow_left₀ hz h 3
  have hp : 2*z*(1+z)^2 ≤ (1+z^2)^2 := by
    nlinarith only [h,h2,h3,sq_nonneg (z^2)]
  have hm := mul_le_mul_of_nonneg_left hp hz
  rw [v_eq z hz,v_eq (z^2) (sq_nonneg z)]
  apply (le_div_iff₀ (show 0 < (1+z)^2 by positivity)).2
  calc
    _ = (2*z^2*(1+z)^2)/(1+z^2)^2 := by ring
    _ ≤ _ := (div_le_iff₀ (show 0 < (1+z^2)^2 by positivity)).2
      (by nlinarith only [hm])

lemma merged_cost_le (z t : ℝ) (hz : 0 ≤ z) (h : z ≤ 1/3) :
    cost (z^2) (2*t) ≤ 2*cost z t := by
  have hc : 0 ≤ 1-Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have hcos : 1-Real.cos (2*t) ≤ 4*(1-Real.cos t) := by
    rw [Real.cos_two_mul]
    nlinarith only [sq_nonneg (1-Real.cos t)]
  have h1 := mul_le_mul_of_nonneg_left hcos (v_nonneg (z^2) (sq_nonneg z))
  have h2 := mul_le_mul_of_nonneg_right (twice_child_v z hz h) hc
  unfold cost
  nlinarith only [h1,h2]

/-- Reuse the already verified Bernoulli modulus bound rather than
reprove the real and imaginary parts of the uncentered factor. -/
lemma raw_norm_exp (z t : ℝ) :
    ‖raw (probability z) t‖ ≤ Real.exp (-cost z t) := by
  have hc : ‖cis (probability z*t)‖ = 1 := by
    rw [cis, Complex.norm_exp]
    simp [Complex.mul_re]
  rw [raw_centered,norm_mul,hc,one_mul]
  have hsq : ‖toComplex (bernoulli (probability z) t)‖^2 =
      bernRe (probability z) t ^ 2 + bernIm (probability z) t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change bernRe (probability z) t * bernRe (probability z) t +
      bernIm (probability z) t * bernIm (probability z) t = _
    ring
  have h := bernoulli_damping (probability z) t
  rw [← hsq] at h
  change ‖toComplex (bernoulli (probability z) t)‖^2 ≤
    (Real.exp (-cost z t))^2 at h
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn)
    (add_pos_of_nonneg_of_pos (norm_nonneg (toComplex (bernoulli (probability z) t)))
      (Real.exp_pos (-cost z t)))
  nlinarith only [h,hp]

lemma raw_pow_exp (z t : ℝ) (n : ℕ) :
    ‖raw (probability z) t‖^n ≤ Real.exp (-(n:ℝ)*cost z t) := by
  have h := pow_le_pow_left₀ (norm_nonneg (raw (probability z) t))
    (raw_norm_exp z t) n
  rw [← Real.exp_nat_mul] at h
  simpa only [mul_neg,neg_mul] using h

lemma local_norm (m l : ℕ) (z t : ℝ) (hz : 0 ≤ z) (hl : l ≤ m) :
    ‖localRatio z (centeredPoint z t) m (m-l)‖ =
      ‖raw (probability z) t‖^(2*(m-l)) *
      ‖raw (probability (z^2)) (2*t)‖^l := by
  have h1 := raw_probability' z t hz
  have h2 : raw (probability (z^2)) (2*t) =
      (1+(centeredPoint z t)^2)/(1+(z:ℂ)^2) := by
    rw [point_square, ← Complex.ofReal_pow]
    exact raw_probability' (z^2) (2*t) (sq_nonneg z)
  rw [localRatio_bit_product, ← h1, ← h2, show m-(m-l)=l by omega,
    norm_mul,norm_pow,norm_pow]

lemma local_exp (m l : ℕ) (z t : ℝ) (hz : 0 ≤ z) (hl : l ≤ m) :
    ‖localRatio z (centeredPoint z t) m (m-l)‖ ≤
      Real.exp (-(2*((m:ℝ)-(l:ℝ))*cost z t+(l:ℝ)*cost (z^2) (2*t))) := by
  rw [local_norm m l z t hz hl]
  calc
    _ ≤ Real.exp (-((2*(m-l):ℕ):ℝ)*cost z t) *
        Real.exp (-(l:ℝ)*cost (z^2) (2*t)) :=
      mul_le_mul (raw_pow_exp z t (2*(m-l))) (raw_pow_exp (z^2) (2*t) l)
        (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      push_cast [Nat.cast_sub hl]
      congr 1
      ring

lemma local_le_one (m l : ℕ) (z t : ℝ) (hz : 0 ≤ z) (hl : l ≤ m) :
    ‖localRatio z (centeredPoint z t) m (m-l)‖ ≤ 1 := by
  apply (local_exp m l z t hz hl).trans
  apply Real.exp_le_one_iff.mpr
  have hlr : (l:ℝ) ≤ m := by exact_mod_cast hl
  have h1 := mul_nonneg (sub_nonneg.mpr hlr) (cost_nonneg z t hz)
  have h2 := mul_nonneg (Nat.cast_nonneg l) (cost_nonneg (z^2) (2*t) (sq_nonneg z))
  linarith only [h1,h2]

lemma local_root (m l : ℕ) (z t : ℝ) (hz : 0 ≤ z) (hl : l ≤ m) :
    ‖localRatio z (centeredPoint z t) m (m-l)‖ ≤
      Real.exp (-(2*((m:ℝ)-(l:ℝ))*cost z t)) := by
  apply (local_exp m l z t hz hl).trans
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg (Nat.cast_nonneg l) (cost_nonneg (z^2) (2*t) (sq_nonneg z))
  linarith only [h]

lemma local_child (m l : ℕ) (z t : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/3)
    (hl : l ≤ m) :
    ‖localRatio z (centeredPoint z t) m (m-l)‖ ≤
      Real.exp (-(m:ℝ)*cost (z^2) (2*t)) := by
  apply (local_exp m l z t hz hl).trans
  apply Real.exp_le_exp.mpr
  have hlr : (l:ℝ) ≤ m := by exact_mod_cast hl
  have h := mul_nonneg (sub_nonneg.mpr hlr)
    (sub_nonneg.mpr (merged_cost_le z t hz hz'))
  nlinarith only [h]

/-- The remainder of any literal supported path has modulus at most one.
There is no restriction on its length or on the coarse frequencies. -/
theorem path_le_one (d m : ℕ) (z t : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (h : CapOK d m lag) :
    ‖charProduct d m z (centeredPoint z t) lag‖ ≤ 1 := by
  induction d generalizing m z t lag with
  | zero => simp [charProduct]
  | succ d ih =>
    have hl : lag 0 ≤ m := by simpa using h 0 (by omega)
    rw [charProduct,point_square,norm_mul]
    calc
      _ ≤ 1*1 := mul_le_mul (local_le_one m (lag 0) z t hz hl)
        (ih (m/2) (z^2) (2*t) (fun i => lag (i+1)) (sq_nonneg z)
          (cap_tail d m lag h)) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- Exact root-plus-one-child damping, before any low-arc Taylor bound. -/
theorem literal_two_layer (d m : ℕ) (z t : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) (h : CapOK (d+2) m lag) :
    ‖charProduct (d+2) m z (centeredPoint z t) lag‖ ≤
      Real.exp (-(2*((m:ℝ)-(lag 0:ℝ))*cost z t)-
        ((m/2:ℕ):ℝ)*cost ((z^2)^2) (2*(2*t))) := by
  have hl0 : lag 0 ≤ m := by simpa using h 0 (by omega)
  have h1 := cap_tail (d+1) m lag h
  have hl1 : lag (0+1) ≤ m/2 := by simpa using h1 0 (by omega)
  have h2 := cap_tail d (m/2) (fun i => lag (i+1)) h1
  have hr := local_root m (lag 0) z t hz hl0
  have hc := local_child (m/2) (lag (0+1)) (z^2) (2*t) (sq_nonneg z)
    (child_range z hz hz') hl1
  have ht := path_le_one d (m/2/2) ((z^2)^2) (2*(2*t))
    (fun i => lag ((i+1)+1)) (sq_nonneg (z^2)) h2
  change ‖localRatio z (centeredPoint z t) m (m-lag 0) *
    (localRatio (z^2) ((centeredPoint z t)^2) (m/2) (m/2-lag (0+1)) *
    charProduct d (m/2/2) ((z^2)^2) (((centeredPoint z t)^2)^2)
      (fun i => lag ((i+1)+1)))‖ ≤ _
  rw [point_square,point_square,norm_mul,norm_mul]
  calc
    _ ≤ Real.exp (-(2*((m:ℝ)-(lag 0:ℝ))*cost z t)) *
        (Real.exp (-((m/2:ℕ):ℝ)*cost ((z^2)^2) (2*(2*t)))*1) :=
      mul_le_mul hr (mul_le_mul hc ht (norm_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_one, ← Real.exp_add]
      congr 1
      ring

def reserveCoeff (m : ℕ) (z : ℝ) : ℝ :=
  (191/192:ℝ)*(m:ℝ)*v z+(22/3:ℝ)*((m/2:ℕ):ℝ)*v ((z^2)^2)

def oldQ (z : ℝ) : ℝ := 1/(1-v z/16)

lemma exp_v_le_oldQ (z : ℝ) : Real.exp (v z/16) ≤ oldQ z := by
  have hv : v z ≤ 1/4 := variance_quarter' (probability z)
  have hd : 0 < 1-v z/16 := by linarith
  have he : 1-v z/16 ≤ Real.exp (-(v z/16)) := by
    linarith only [Real.add_one_le_exp (-(v z/16))]
  unfold oldQ
  apply (le_div_iff₀ hd).2
  calc
    _ ≤ Real.exp (v z/16)*Real.exp (-(v z/16)) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

/-- Literal low-arc estimate with the original Bellman weight. No
third-layer reserve, improved root tilt, or acceptance premise. -/
theorem literal_two_layer_oldQ (d m : ℕ) (z t : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) (h : CapOK (d+2) m lag)
    (ht : 0 ≤ t) (ha : t ≤ 1/4) :
    ‖charProduct (d+2) m z (centeredPoint z t) lag‖ ≤
      Real.exp (-reserveCoeff m z*t^2)*oldQ z^(lag 0) := by
  have hsq := pow_le_pow_left₀ ht ha 2
  have h4 := mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
  have hc0 : (191/192:ℝ)*t^2 ≤ 2*(1-Real.cos t) := by
    nlinarith only [cos_fourth_upper t,h4]
  have hc1 : (22/3:ℝ)*t^2 ≤ 1-Real.cos (2*(2*t)) := by
    nlinarith only [cos_fourth_upper (2*(2*t)),h4]
  have h0 := mul_le_mul_of_nonneg_left hc0
    (mul_nonneg (Nat.cast_nonneg m) (v_nonneg z hz))
  have h1 := mul_le_mul_of_nonneg_left hc1
    (mul_nonneg (Nat.cast_nonneg (m/2)) (v_nonneg ((z^2)^2) (sq_nonneg (z^2))))
  have hup : 2*(1-Real.cos t) ≤ 1/16 := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := t),hsq]
  have hp := mul_le_mul_of_nonneg_left hup
    (mul_nonneg (Nat.cast_nonneg (lag 0)) (v_nonneg z hz))
  have hb : -(2*((m:ℝ)-(lag 0:ℝ))*cost z t)-
      ((m/2:ℕ):ℝ)*cost ((z^2)^2) (2*(2*t)) ≤
      -reserveCoeff m z*t^2+(lag 0:ℝ)*(v z/16) := by
    unfold reserveCoeff cost
    nlinarith only [h0,h1,hp]
  have hq := pow_le_pow_left₀ (Real.exp_pos (v z/16)).le (exp_v_le_oldQ z) (lag 0)
  rw [← Real.exp_nat_mul] at hq
  calc
    _ ≤ Real.exp (-(2*((m:ℝ)-(lag 0:ℝ))*cost z t)-
        ((m/2:ℕ):ℝ)*cost ((z^2)^2) (2*(2*t))) :=
      literal_two_layer d m z t lag hz hz' h
    _ ≤ Real.exp (-reserveCoeff m z*t^2+(lag 0:ℝ)*(v z/16)) :=
      Real.exp_le_exp.mpr hb
    _ = Real.exp (-reserveCoeff m z*t^2)*Real.exp ((lag 0:ℝ)*(v z/16)) :=
      Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le

/-- The pointwise two-layer bound pays the literal joint weighted
error, without replacing the joint law by independent lag variables. -/
theorem actual_weighted_two_layer (d m : ℕ) (z t : ℝ)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) (ht : 0 ≤ t) (ha : t ≤ 1/4)
    (f : (ℕ → ℕ) → ℝ) (hf : ∀ lag, CapOK (d+2) m lag → 0 ≤ f lag) :
    jointExpect (d+2) m m 0 z (fun lag =>
      ‖charProduct (d+2) m z (centeredPoint z t) lag‖*f lag) ≤
      Real.exp (-reserveCoeff m z*t^2)*
        jointExpect (d+2) m m 0 z (fun lag => oldQ z^(lag 0)*f lag) := by
  have h := joint_mono_cap (d+2) m m 0 le_rfl z hz
    (fun lag => ‖charProduct (d+2) m z (centeredPoint z t) lag‖*f lag)
    (fun lag => Real.exp (-reserveCoeff m z*t^2)*(oldQ z^(lag 0)*f lag))
    (fun lag hcap => by
      have hh := literal_two_layer_oldQ d m z t lag hz hz' hcap ht ha
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (hf lag hcap))
  rw [joint_scale (d+2) m m 0 le_rfl z hz] at h
  exact h

end
end Swarm.BBFM7.TwoLayerPolarDamping

#print axioms Swarm.BBFM7.TwoLayerPolarDamping.literal_two_layer_oldQ

#print axioms Swarm.BBFM7.TwoLayerPolarDamping.actual_weighted_two_layer
