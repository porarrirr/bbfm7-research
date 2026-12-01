import Swarm.Contributions.BBFM7ModeratePolarFactors
import Swarm.Contributions.BBFM7OuterDependentMoments

/-! Literal direct-source comparison with a shifted reference cosine. -/
open Polynomial Finset BinaryResearch
open scoped BigOperators
namespace Swarm.BBFM7.ModeratePolar

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section
set_option maxHeartbeats 2000000

def ampList (bs : List (ℝ × ℝ)) (theta : ℝ) : ℝ :=
  (bs.map (fun b => amplitude b.1 (b.2*theta))).prod
def argList (bs : List (ℝ × ℝ)) (theta : ℝ) : ℝ :=
  bitSum (fun b => argument b.1 (b.2*theta)) bs
def errorList (bs : List (ℝ × ℝ)) (theta : ℝ) : ℝ :=
  bitSum (fun b => phaseError b.1 (b.2*theta)) bs
def costList (bs : List (ℝ × ℝ)) (theta : ℝ) : ℝ :=
  bitSum (fun b => phaseCost b.1 (b.2*theta)) bs
def modulusCostList (bs : List (ℝ × ℝ)) (theta : ℝ) : ℝ :=
  bitSum (fun b => amplitudeCost b.1 (b.2*theta)) bs
def angularList (bs : List (ℝ × ℝ)) (theta : ℝ) : ℝ :=
  bitSum (fun b => angularCost b.1 (b.2*theta)) bs
def SmallBits (bs : List (ℝ × ℝ)) : Prop :=
  ∀ b ∈ bs, 0 ≤ b.1 ∧ b.1 ≤ 8/17 ∧ 0 ≤ b.2

lemma small_tail {b : ℝ × ℝ} {bs : List (ℝ × ℝ)}
    (h : SmallBits (b::bs)) : SmallBits bs :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

lemma modulusCostList_nonneg (bs : List (ℝ × ℝ)) (theta : ℝ)
    (h : SmallBits bs) : 0 ≤ modulusCostList bs theta := by
  induction bs with
  | nil => simp [modulusCostList,bitSum]
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    change 0 ≤ amplitudeCost b.1 (b.2*theta)+modulusCostList bs theta
    exact add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
      (mul_nonneg (by norm_num) (denominator_pos _ _ hb.1 hb.2.1).le))
      (ih (small_tail h))

lemma ampList_nonneg (bs : List (ℝ × ℝ)) (theta : ℝ) :
    0 ≤ ampList bs theta := by
  induction bs with
  | nil => simp [ampList]
  | cons b bs ih =>
    exact mul_nonneg (amplitude_nonneg _ _) ih

lemma ampList_append (bs cs : List (ℝ × ℝ)) (theta : ℝ) :
    ampList (bs++cs) theta = ampList bs theta*ampList cs theta := by
  simp [ampList]
lemma ampList_replicate (b : ℝ × ℝ) (n : ℕ) (theta : ℝ) :
    ampList (List.replicate n b) theta = amplitude b.1 (b.2*theta)^n := by
  simp [ampList]

theorem rawProd_polar_list (bs : List (ℝ × ℝ)) (theta : ℝ)
    (h : SmallBits bs) :
    rawProd bs theta = (ampList bs theta : ℂ)*cis (argList bs theta) := by
  induction bs with
  | nil => simp [rawProd,ampList,argList,bitSum,cis_zero]
  | cons b bs ih =>
    have hb := h b (by simp)
    change raw b.1 (b.2*theta)*rawProd bs theta =
      ((amplitude b.1 (b.2*theta)*ampList bs theta : ℝ):ℂ)*
        cis (argument b.1 (b.2*theta)+argList bs theta)
    rw [raw_polar b.1 (b.2*theta) hb.1 hb.2.1,ih (small_tail h),cis_add,
      Complex.ofReal_mul]
    ring

lemma argList_eq (bs : List (ℝ × ℝ)) (theta : ℝ) :
    argList bs theta = bitsMean bs*theta+errorList bs theta := by
  induction bs with
  | nil => simp [argList,bitsMean,errorList,bitSum]
  | cons b bs ih =>
    change argument b.1 (b.2*theta)+argList bs theta =
      (b.1*b.2+bitsMean bs)*theta+
        (phaseError b.1 (b.2*theta)+errorList bs theta)
    rw [ih,phaseError]
    ring

theorem errorList_bounds (bs : List (ℝ × ℝ)) (theta : ℝ)
    (ht : 0 ≤ theta) (h : SmallBits bs) :
    -costList bs theta ≤ errorList bs theta ∧ errorList bs theta ≤ 0 := by
  induction bs with
  | nil => simp [costList,errorList,bitSum]
  | cons b bs ih =>
    have hb := h b (by simp)
    have h1 := phaseError_bounds b.1 (b.2*theta) hb.1 hb.2.1
      (mul_nonneg hb.2.2 ht)
    have h2 := ih (small_tail h)
    change -(phaseCost b.1 (b.2*theta)+costList bs theta) ≤
      phaseError b.1 (b.2*theta)+errorList bs theta ∧
      phaseError b.1 (b.2*theta)+errorList bs theta ≤ 0
    exact ⟨by linarith only [h1.1,h2.1],by linarith only [h1.2,h2.2]⟩

theorem ampList_upper (bs : List (ℝ × ℝ)) (theta : ℝ) :
    ampList bs theta ≤ Real.exp (-angularList bs theta) := by
  induction bs with
  | nil => simp [ampList,angularList,bitSum]
  | cons b bs ih =>
    change amplitude b.1 (b.2*theta)*ampList bs theta ≤
      Real.exp (-(angularCost b.1 (b.2*theta)+angularList bs theta))
    rw [neg_add,Real.exp_add]
    exact mul_le_mul (amplitude_upper _ _) ih (ampList_nonneg _ _) (Real.exp_pos _).le

theorem ampList_lower (bs : List (ℝ × ℝ)) (theta : ℝ)
    (ht : 0 ≤ theta) (h : SmallBits bs) :
    Real.exp (-(bitsVariance bs*theta^2/2+modulusCostList bs theta))
      ≤ ampList bs theta := by
  induction bs with
  | nil => simp [ampList,bitsVariance,modulusCostList,bitSum]
  | cons b bs ih =>
    have hb := h b (by simp)
    have h1 := amplitude_lower b.1 (b.2*theta) hb.1 hb.2.1
      (mul_nonneg hb.2.2 ht)
    have h2 := ih (small_tail h)
    change Real.exp (-((variance b.1*b.2^2+bitsVariance bs)*theta^2/2+
      (amplitudeCost b.1 (b.2*theta)+modulusCostList bs theta))) ≤
        amplitude b.1 (b.2*theta)*ampList bs theta
    rw [show -((variance b.1*b.2^2+bitsVariance bs)*theta^2/2+
      (amplitudeCost b.1 (b.2*theta)+modulusCostList bs theta)) =
        -(variance b.1*(b.2*theta)^2/2+amplitudeCost b.1 (b.2*theta))+
        -(bitsVariance bs*theta^2/2+modulusCostList bs theta) by ring,Real.exp_add]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (amplitude_nonneg _ _)

lemma small_layer (m l : ℕ) (z w : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 8/9)
    (hw : 0 ≤ w) : SmallBits (layerBits ⟨m,l,0,z,w⟩) := by
  intro b hb
  unfold layerBits at hb
  rcases List.mem_append.mp hb with h | h
  · obtain rfl := eq_of_replicate_mem _ _ _ h
    exact ⟨(probability_cap z hz hz1).1,(probability_cap z hz hz1).2,hw⟩
  · obtain rfl := eq_of_replicate_mem _ _ _ h
    have hp := probability_cap (z^2) (sq_nonneg z) (child_tilt z hz hz1)
    exact ⟨hp.1,hp.2,by positivity⟩

lemma small_path (d m : ℕ) (z w : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 8/9) (hw : 0 ≤ w) :
    SmallBits (pathBits (layers d m z w l)) := by
  induction d generalizing m z w l with
  | zero => simp [SmallBits,layers,pathBits]
  | succ d ih =>
    intro b hb
    rw [layers,pathBits,List.mem_append] at hb
    exact hb.elim (small_layer m (l 0) z w hz hz1 hw b)
      (ih (m/2) (z^2) (2*w) (fun i => l (i+1)) (sq_nonneg z)
        (child_tilt z hz hz1) (by positivity) b)

lemma small_actual (d m : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 8/9) :
    SmallBits (actualBits d m z l) :=
  small_path d m z 1 l hz hz1 (by norm_num)

def pathAmp (d m : ℕ) (z w theta : ℝ) (l : ℕ → ℕ) : ℝ :=
  ampList (pathBits (layers d m z w l)) theta
def referenceAmp (d m : ℕ) (z w theta : ℝ) : ℝ :=
  pathAmp d m z w theta (fun _ => 0)

lemma pathAmp_step (d m : ℕ) (z w theta : ℝ) (l : ℕ → ℕ) :
    pathAmp (d+1) m z w theta l =
      amplitude (probability z) (w*theta)^(2*(m-l 0))*
      amplitude (probability (z^2)) (2*(w*theta))^(l 0)*
      pathAmp d (m/2) (z^2) (2*w) theta (fun i => l (i+1)) := by
  unfold pathAmp
  rw [layers,pathBits,ampList_append,layerBits,ampList_append,
    ampList_replicate,ampList_replicate]
  simp only [Nat.sub_zero]
  rw [show 2*w*theta=2*(w*theta) by ring]

lemma referenceAmp_step (d m : ℕ) (z w theta : ℝ) :
    referenceAmp (d+1) m z w theta =
      amplitude (probability z) (w*theta)^(2*m)*
        referenceAmp d (m/2) (z^2) (2*w) theta := by
  simp [referenceAmp,pathAmp_step]

def groupCost (z t : ℝ) : ℝ :=
  min (2*angularCost (probability z) t)
    (angularCost (probability (z^2)) (2*t))
def groupReserve : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0,_,_,_ => 0
  | d+1,m,z,t => (m:ℝ)*groupCost z t+
      groupReserve d (m/2) (z^2) (2*t)
def recoveredReserve (d m : ℕ) (z theta : ℝ) : ℝ :=
  2*(m:ℝ)*angularCost (probability z) theta+
    groupReserve d (m/2) (z^2) (2*theta)

lemma group_linear (m l : ℕ) (z t : ℝ) (hl : l ≤ m) :
    (m:ℝ)*groupCost z t ≤
      ((m-l:ℕ):ℝ)* (2*angularCost (probability z) t)+
      (l:ℝ)*angularCost (probability (z^2)) (2*t) := by
  have h1 := mul_le_mul_of_nonneg_left
    (min_le_left (2*angularCost (probability z) t)
      (angularCost (probability (z^2)) (2*t))) (Nat.cast_nonneg (m-l))
  have h2 := mul_le_mul_of_nonneg_left
    (min_le_right (2*angularCost (probability z) t)
      (angularCost (probability (z^2)) (2*t))) (Nat.cast_nonneg l)
  unfold groupCost
  rw [Nat.cast_sub hl] at h1 ⊢
  nlinarith only [h1,h2]

lemma angular_path_step (d m : ℕ) (z w theta : ℝ) (l : ℕ → ℕ) :
    angularList (pathBits (layers (d+1) m z w l)) theta =
      ((2*(m-l 0):ℕ):ℝ)*angularCost (probability z) (w*theta)+
      (l 0:ℝ)*angularCost (probability (z^2)) (2*(w*theta))+
      angularList (pathBits (layers d (m/2) (z^2) (2*w) (fun i => l (i+1)))) theta := by
  unfold angularList
  rw [layers,pathBits,bitSum_append,bitSum_layer]
  simp only [Nat.sub_zero]
  rw [show 2*w*theta=2*(w*theta) by ring]

theorem groupReserve_le (d m : ℕ) (z w theta : ℝ) (l : ℕ → ℕ)
    (hl : CapOK d m l) :
    groupReserve d m z (w*theta) ≤
      angularList (pathBits (layers d m z w l)) theta := by
  induction d generalizing m z w l with
  | zero => simp [groupReserve,layers,pathBits,angularList,bitSum]
  | succ d ih =>
    rw [groupReserve,angular_path_step]
    have h0 : l 0 ≤ m := by simpa using hl 0 (by omega)
    have h1 := group_linear m (l 0) z (w*theta) h0
    have h2 := ih (m/2) (z^2) (2*w) (fun i => l (i+1)) (cap_tail d m l hl)
    rw [show 2*w*theta=2*(w*theta) by ring] at h2
    push_cast at h1 ⊢
    linarith only [h1,h2]

def referenceCost (d m : ℕ) (z theta : ℝ) : ℝ :=
  modulusCostList (actualBits d m z (fun _ => 0)) theta

theorem referenceAmp_lower (d m : ℕ) (z theta : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 8/9) (ht : 0 ≤ theta) :
    Real.exp (-(refVariance d m z*theta^2/2+referenceCost d m z theta)) ≤
      referenceAmp d m z 1 theta := by
  have h := ampList_lower (actualBits d m z (fun _ => 0)) theta ht
    (small_actual d m z (fun _ => 0) hz hz1)
  rw [actual_variance d m z (fun _ => 0) (by intro i hi; exact Nat.zero_le _)] at h
  have he : varShift d z (fun _ => 0) = 0 := by simp [varShift]
  rw [he,add_zero] at h
  exact h

/-- The literal signed real part, with no independently supplied angle. -/
theorem actual_polar_real (d m : ℕ) (z theta : ℝ) (k : ℕ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 8/9) (hl : CapOK d m l) :
    (centerFactor k theta*charProduct d m z (centeredPoint z theta) l).re =
      pathAmp d m z 1 theta l*Real.cos
        ((refMean d m z-meanLoss d z l-(k:ℝ))*theta+
          errorList (actualBits d m z l) theta) := by
  have h := rawProd_path d m z 1 theta l hz hl
  simp only [one_mul] at h
  change rawProd (actualBits d m z l) theta = _ at h
  rw [←h,rawProd_polar_list _ _ (small_actual d m z l hz hz1),argList_eq,
    actual_mean d m z l hl]
  have hc : centerFactor k theta = cis (-(k:ℝ)*theta) := by
    simp [centerFactor,cis]
  rw [hc]
  rw [show cis (-(k:ℝ)*theta)*((ampList (actualBits d m z l) theta:ℂ)*
    cis ((refMean d m z-meanLoss d z l)*theta+errorList (actualBits d m z l) theta)) =
      (ampList (actualBits d m z l) theta:ℂ)*cis
        ((refMean d m z-meanLoss d z l-(k:ℝ))*theta+
          errorList (actualBits d m z l) theta) by
      rw [show (refMean d m z-meanLoss d z l-(k:ℝ))*theta+
        errorList (actualBits d m z l) theta =
        -(k:ℝ)*theta+((refMean d m z-meanLoss d z l)*theta+
          errorList (actualBits d m z l) theta) by ring]
      rw [cis_add (-(k:ℝ)*theta)
        ((refMean d m z-meanLoss d z l)*theta+errorList (actualBits d m z l) theta),
        cis_add ((refMean d m z-meanLoss d z l)*theta)
          (errorList (actualBits d m z l) theta)]
      ring]
  simp [pathAmp,actualBits,Complex.mul_re,cis_re]

/-- Pathwise cost of just the possible decreases of the exact modulus.
Merges that increase the modulus have zero charge. -/
def mergePathLoss : ℕ → ℝ → ℝ → (ℕ → ℕ) → ℝ
  | 0, _, _, _ => 0
  | n+1, z, t, l => (l 0:ℝ)*mergeLoss z t+
      mergePathLoss n (z^2) (2*t) (fun i => l (i+1))

theorem mergePathLoss_nonneg (n : ℕ) (z t : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 8/9) :
    0 ≤ mergePathLoss n z t l := by
  induction n generalizing z t l with
  | zero => simp [mergePathLoss]
  | succ n ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mergeLoss_nonneg z t hz hz1))
      (ih (z^2) (2*t) (fun i => l (i+1)) (sq_nonneg z) (child_tilt z hz hz1))

theorem layer_merge_loss (m l : ℕ) (z t : ℝ) (hz : 0 ≤ z)
    (hz1 : z ≤ 8/9) (ht : 0 ≤ t) (hl : l ≤ m) :
    amplitude (probability z) t^(2*m)*Real.exp (-(l:ℝ)*mergeLoss z t) ≤
      amplitude (probability z) t^(2*(m-l))*
        amplitude (probability (z^2)) (2*t)^l := by
  let A := amplitude (probability z) t
  let B := amplitude (probability (z^2)) (2*t)
  let C := mergeLoss z t
  have h := pow_le_pow_left₀
    (mul_nonneg (sq_nonneg A) (Real.exp_pos (-C)).le)
    (merge_amplitude_loss z t hz hz1 ht) l
  have he : Real.exp (-(l:ℝ)*C) = (Real.exp (-C))^l := by
    rw [show -(l:ℝ)*C=(-C)*(l:ℝ) by ring,exp_nat_mul]
  change A^(2*m)*Real.exp (-(l:ℝ)*C) ≤ A^(2*(m-l))*B^l
  calc
    _ = A^(2*(m-l))*(A^2*Real.exp (-C))^l := by
      rw [he,mul_pow,← pow_mul,← mul_assoc,← pow_add]
      congr 2
      omega
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg (amplitude_nonneg _ _) _)

theorem reference_path_loss (d m : ℕ) (z w theta : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 8/9) (hw : 0 ≤ w) (ht : 0 ≤ theta)
    (hl : CapOK d m l) :
    referenceAmp d m z w theta*Real.exp (-mergePathLoss d z (w*theta) l)
      ≤ pathAmp d m z w theta l := by
  induction d generalizing m z w l with
  | zero => simp [referenceAmp,pathAmp,layers,pathBits,ampList,mergePathLoss]
  | succ d ih =>
    rw [referenceAmp_step,pathAmp_step,mergePathLoss,neg_add,Real.exp_add]
    have h0 : l 0 ≤ m := by simpa using hl 0 (by omega)
    have h1 := layer_merge_loss m (l 0) z (w*theta) hz hz1 (mul_nonneg hw ht) h0
    have h2 := ih (m/2) (z^2) (2*w) (fun i => l (i+1)) (sq_nonneg z)
      (child_tilt z hz hz1) (by positivity) (cap_tail d m l hl)
    rw [show 2*w*theta=2*(w*theta) by ring] at h2
    have hnn : 0 ≤ referenceAmp d (m/2) (z^2) (2*w) theta :=
      ampList_nonneg _ _
    have hnn' : 0 ≤ amplitude (probability z) (w*theta)^(2*(m-l 0))*
        amplitude (probability (z^2)) (2*(w*theta))^(l 0) :=
      mul_nonneg (pow_nonneg (amplitude_nonneg _ _) _)
        (pow_nonneg (amplitude_nonneg _ _) _)
    have h := mul_le_mul h1 h2
      (mul_nonneg hnn (Real.exp_pos _).le) hnn'
    rw [neg_mul] at h
    nlinarith only [h]

lemma meanLoss_nonneg (d : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hz : 0 < z) (hz1 : z ≤ 8/9) : 0 ≤ meanLoss d z l := by
  unfold meanLoss
  apply Finset.sum_nonneg
  intro i _
  have hp := levelTilt_range i z hz (by linarith)
  have hs : (levelTilt i z)^2 ≤ levelTilt i z := by
    nlinarith only [mul_nonneg hp.1.le (sub_nonneg.mpr hp.2)]
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr
    (ActualSignedArc128.prob_mono' _ _ (sq_nonneg _) hs))) (Nat.cast_nonneg _)

lemma referenceCost_nonneg (d m : ℕ) (z theta : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 8/9) : 0 ≤ referenceCost d m z theta := by
  let bs := actualBits d m z (fun _ => 0)
  have h := small_actual d m z (fun _ => 0) hz hz1
  change 0 ≤ modulusCostList bs theta
  change SmallBits bs at h
  exact modulusCostList_nonneg bs theta h

/-- The cost of the adverse phase, clipped at the exact range of cosine.
The good-event split can use the clipped payment without an L4 moment. -/
def pathPayment (d m : ℕ) (z S theta : ℝ) (l : ℕ → ℕ) : ℝ :=
  signedPayment S (meanLoss d z l) theta (costList (actualBits d m z l) theta)

lemma pathPayment_nonneg (d m : ℕ) (z S theta : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 8/9) (ht : 0 ≤ theta) :
    0 ≤ pathPayment d m z S theta l := by
  have he := errorList_bounds (actualBits d m z l) theta ht (small_actual d m z l hz hz1)
  apply signedPayment_nonneg _ _ _ _ ht
  linarith only [he.1,he.2]

/-- The literal pointwise comparison: no conditional Gaussian, conditional
variance ratio, supporting plane, or moment assumption is present. The
reference shift is paid at the reference damping rate, and only the
adverse signed cosine loss is paid at the actual path damping rate. -/
theorem actual_path_polar_signed (d m k : ℕ) (z S theta : ℝ) (l : ℕ → ℕ)
    (hz : 0 < z) (hz1 : z ≤ 8/9) (hS : 0 ≤ S) (ht : 0 ≤ theta)
    (hcut : S*theta ≤ Real.pi/2)
    (hk : (k:ℝ)=refMean d m z-S) (hl : CapOK d m l) :
    Real.exp (-(refVariance d m z*theta^2/2)) *
        (1-(S*theta)^2/2-referenceCost d m z theta-
          mergePathLoss d z theta l) -
      pathAmp d m z 1 theta l*min 2 (pathPayment d m z S theta l) ≤
      (centerFactor k theta*charProduct d m z (centeredPoint z theta) l).re := by
  rw [actual_polar_real d m z theta k l hz.le hz1 hl,hk]
  let D := meanLoss d z l
  let T := costList (actualBits d m z l) theta
  let e := errorList (actualBits d m z l) theta
  let V := refVariance d m z
  let Q := referenceCost d m z theta
  let C := mergePathLoss d z theta l
  let A := pathAmp d m z 1 theta l
  have he := errorList_bounds (actualBits d m z l) theta ht
    (small_actual d m z l hz.le hz1)
  have hπ : S*theta ≤ Real.pi := hcut.trans (by linarith [Real.pi_pos])
  have hcos := signed_reference_cosine S D theta T e hS
    (meanLoss_nonneg d z l hz hz1) ht hπ he.1 he.2
  have hc : Real.cos (S*theta)-min 2 (pathPayment d m z S theta l) ≤
      Real.cos ((S-D)*theta+e) := by
    have hpay : Real.cos (S*theta)-Real.cos ((S-D)*theta+e) ≤
        pathPayment d m z S theta l := by
      change Real.cos (S*theta)-Real.cos ((S-D)*theta+e) ≤ signedPayment S D theta T
      linarith only [hcos]
    have htwo : Real.cos (S*theta)-Real.cos ((S-D)*theta+e) ≤ 2 := by
      linarith only [Real.cos_le_one (S*theta),Real.neg_one_le_cos ((S-D)*theta+e)]
    have hh := le_min htwo hpay
    linarith only [hh]
  have hA : 0 ≤ A := ampList_nonneg _ _
  have hc0 : 0 ≤ Real.cos (S*theta) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by have := mul_nonneg hS ht; linarith [Real.pi_pos]) hcut
  have hQ : 0 ≤ Q := referenceCost_nonneg d m z theta hz.le hz1
  have hC : 0 ≤ C := by
    exact mergePathLoss_nonneg d z theta l hz.le hz1
  have ha := reference_path_loss d m z 1 theta l hz.le hz1 (by norm_num) ht hl
  simp only [one_mul] at ha
  have hb := referenceAmp_lower d m z theta hz.le hz1 ht
  have hlow : Real.exp (-(V*theta^2/2))*Real.exp (-Q)*Real.exp (-C) ≤ A := by
    calc
      _ = Real.exp (-(V*theta^2/2+Q))*Real.exp (-C) := by
        rw [neg_add,Real.exp_add]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ha
  have hprod := deficit_product (Real.cos (S*theta)) (Real.exp (-Q))
    (Real.exp (-C)) ((S*theta)^2/2) Q C hc0 (Real.cos_le_one _)
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hQ))
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hC))
    (Real.one_sub_sq_div_two_le_cos (x := S*theta))
    (by have h := Real.add_one_le_exp (-Q); linarith only [h])
    (by have h := Real.add_one_le_exp (-C); linarith only [h])
  have hbase := mul_le_mul_of_nonneg_left hprod
    (Real.exp_pos (-(V*theta^2/2))).le
  have hweighted := mul_le_mul_of_nonneg_right hlow hc0
  have hneg := mul_le_mul_of_nonneg_left hc hA
  change Real.exp (-(V*theta^2/2))*(1-(S*theta)^2/2-Q-C)-
    A*min 2 (pathPayment d m z S theta l) ≤
    A*Real.cos ((refMean d m z-D-(refMean d m z-S))*theta+e)
  rw [show refMean d m z-D-(refMean d m z-S)=S-D by ring]
  nlinarith only [hbase,hweighted,hneg]

/-- Literal source lower bound with the exact actual-law costs. The
remaining certificate evaluates these costs, rather than assuming a
Gaussian mixture estimate or a prior-row LC theorem. -/
theorem actual_source_polar_signed (d m k : ℕ) (z S theta : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 8/9) (hS : 0 ≤ S) (ht : 0 ≤ theta)
    (hcut : S*theta ≤ Real.pi/2) (hm : m < 2^d)
    (hk : (k:ℝ)=refMean d m z-S) :
    Real.exp (-(refVariance d m z*theta^2/2)) *
      (1-(S*theta)^2/2-referenceCost d m z theta-
        jointExpect d m m 0 z (fun l => mergePathLoss d z theta l)) -
      jointExpect d m m 0 z (fun l =>
        pathAmp d m z 1 theta l*min 2 (pathPayment d m z S theta l)) ≤
      ExactFourier.phase (numB (2*m)) z k theta := by
  let B := Real.exp (-(refVariance d m z*theta^2/2))
  let c := 1-(S*theta)^2/2-referenceCost d m z theta
  let G := fun l : ℕ → ℕ => mergePathLoss d z theta l
  let F := fun l : ℕ → ℕ =>
    pathAmp d m z 1 theta l*min 2 (pathPayment d m z S theta l)
  have h := joint_mono_cap d m m 0 le_rfl z hz.le (fun l => B*(c-G l)-F l)
    (fun l => (centerFactor k theta*charProduct d m z (centeredPoint z theta) l).re)
    (fun l hl => actual_path_polar_signed d m k z S theta l hz hz1 hS ht hcut hk hl)
  have he : jointExpect d m m 0 z (fun l => B*(c-G l)-F l) =
      B*(c-jointExpect d m m 0 z G)-jointExpect d m m 0 z F := by
    rw [OuterDependentMoments.joint_sub d m m 0 le_rfl z hz.le,
      joint_scale d m m 0 le_rfl z hz.le,
      OuterDependentMoments.joint_sub d m m 0 le_rfl z hz.le,
      joint_const d m m 0 le_rfl z hz.le]
  rw [he] at h
  change _ ≤ jointPhase d m z k theta at h
  rw [jointPhase_eq d m hm z hz.le] at h
  exact h

end

#print axioms reference_path_loss
#print axioms actual_path_polar_signed
#print axioms actual_source_polar_signed

end Swarm.BBFM7.ModeratePolar
