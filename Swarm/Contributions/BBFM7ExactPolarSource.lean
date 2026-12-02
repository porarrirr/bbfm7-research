import Swarm.Contributions.BBFM7ExactPolarFactors

/-!
The exact polar representation on the existing literal dyadic source law.
Every supported path has modulus at least the zero-lag reference modulus.
The negative phase-square payment retains the actual angular damping,
without removing factors or changing the conditional path law.
-/
open Polynomial Finset BinaryResearch
open scoped BigOperators
namespace Swarm.BBFM7.ExactPolar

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
  ∀ b ∈ bs, 0 ≤ b.1 ∧ b.1 ≤ 1/4 ∧ 0 ≤ b.2

lemma small_tail {b : ℝ × ℝ} {bs : List (ℝ × ℝ)}
    (h : SmallBits (b::bs)) : SmallBits bs :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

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

lemma small_layer (m l : ℕ) (z w : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1/3)
    (hw : 0 ≤ w) : SmallBits (layerBits ⟨m,l,0,z,w⟩) := by
  intro b hb
  unfold layerBits at hb
  rcases List.mem_append.mp hb with h | h
  · obtain rfl := eq_of_replicate_mem _ _ _ h
    exact ⟨(probability_quarter z hz hz1).1,(probability_quarter z hz hz1).2,hw⟩
  · obtain rfl := eq_of_replicate_mem _ _ _ h
    have hp := probability_quarter (z^2) (sq_nonneg z) (child_tilt z hz hz1)
    exact ⟨hp.1,hp.2,by positivity⟩

lemma small_path (d m : ℕ) (z w : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1/3) (hw : 0 ≤ w) :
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
    (hz : 0 ≤ z) (hz1 : z ≤ 1/3) :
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

lemma layer_modulus_order (m l : ℕ) (z t : ℝ) (hz : 0 ≤ z)
    (hz1 : z ≤ 1/3) (hl : l ≤ m) :
    amplitude (probability z) t^(2*m) ≤
      amplitude (probability z) t^(2*(m-l))*
        amplitude (probability (z^2)) (2*t)^l := by
  have h := pow_le_pow_left₀ (sq_nonneg (amplitude (probability z) t))
    (merge_amplitude z t hz hz1) l
  calc
    _ = amplitude (probability z) t^(2*(m-l))*
          (amplitude (probability z) t^2)^l := by
      rw [← pow_mul,← pow_add]
      congr 1
      omega
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg (amplitude_nonneg _ _) _)

/-- The entire literal path has at least the unmerged modulus, uniformly
over all possible carry patterns and all frequencies. -/
theorem reference_le_path (d m : ℕ) (z w theta : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1/3) (hl : CapOK d m l) :
    referenceAmp d m z w theta ≤ pathAmp d m z w theta l := by
  induction d generalizing m z w l with
  | zero => simp [referenceAmp,pathAmp,layers,pathBits,ampList]
  | succ d ih =>
    rw [referenceAmp_step,pathAmp_step]
    have h0 : l 0 ≤ m := by simpa using hl 0 (by omega)
    have h := ih (m/2) (z^2) (2*w) (fun i => l (i+1)) (sq_nonneg z)
      (child_tilt z hz hz1) (cap_tail d m l hl)
    exact mul_le_mul (layer_modulus_order m (l 0) z (w*theta) hz hz1 h0)
      h (ampList_nonneg _ _) (by
        exact mul_nonneg (pow_nonneg (amplitude_nonneg _ _) _)
          (pow_nonneg (amplitude_nonneg _ _) _))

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

/-- Recover the full original root angular cost, paying only the actual
root lag. Every deeper layer contributes its exact group minimum. -/
theorem pathAmp_recovered_upper (d m : ℕ) (z theta : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1/3) (hl : CapOK (d+1) m l) :
    pathAmp (d+1) m z 1 theta l ≤ Real.exp
      (-recoveredReserve d m z theta+
        2*angularCost (probability z) theta*(l 0:ℝ)) := by
  have h0 : l 0 ≤ m := by simpa using hl 0 (by omega)
  have ht := groupReserve_le d (m/2) (z^2) 2 theta
    (fun i => l (i+1)) (cap_tail d m l hl)
  have hn := mul_nonneg (Nat.cast_nonneg (l 0))
    (angularCost_nonneg (probability (z^2)) (2*theta)
      (probability_quarter (z^2) (sq_nonneg z) (child_tilt z hz hz1)).1
      (probability_quarter (z^2) (sq_nonneg z) (child_tilt z hz hz1)).2)
  apply (ampList_upper (pathBits (layers (d+1) m z 1 l)) theta).trans
  apply Real.exp_le_exp.mpr
  rw [angular_path_step]
  simp only [one_mul] at *
  push_cast [Nat.cast_sub h0]
  unfold recoveredReserve
  nlinarith only [ht,hn]

def referenceCost (d m : ℕ) (z theta : ℝ) : ℝ :=
  modulusCostList (actualBits d m z (fun _ => 0)) theta

theorem referenceAmp_lower (d m : ℕ) (z theta : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1/3) (ht : 0 ≤ theta) :
    Real.exp (-(refVariance d m z*theta^2/2+referenceCost d m z theta)) ≤
      referenceAmp d m z 1 theta := by
  have h := ampList_lower (actualBits d m z (fun _ => 0)) theta ht
    (small_actual d m z (fun _ => 0) hz hz1)
  rw [actual_variance d m z (fun _ => 0) (by intro i hi; exact Nat.zero_le _)] at h
  have he : varShift d z (fun _ => 0) = 0 := by simp [varShift]
  rw [he,add_zero] at h
  exact h

/-- Preserve the favorable sign of the angular error. Only the adverse
negative part of the centered mean shift enters the mixed term. -/
def phasePayment (delta T : ℝ) : ℝ :=
  delta^2/2+max 0 (-delta)*T+T^2/2

lemma phasePayment_nonneg (delta T : ℝ) (hT : 0 ≤ T) :
    0 ≤ phasePayment delta T := by
  unfold phasePayment
  exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (le_max_left _ _) hT))
    (by positivity)

theorem signed_cos_lower (delta T e : ℝ) (he : -T ≤ e) (he0 : e ≤ 0) :
    1-phasePayment delta T ≤ Real.cos (delta+e) := by
  have hT : 0 ≤ T := by linarith
  have hcross : (-delta)*(-e) ≤ max 0 (-delta)*T := by
    calc
      _ ≤ max 0 (-delta)*(-e) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (le_max_left _ _)
  have hs : e^2 ≤ T^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ T+e by linarith) (show 0 ≤ T-e by linarith)]
  have hc := Real.one_sub_sq_div_two_le_cos (x := delta+e)
  unfold phasePayment
  nlinarith only [hcross,hs,hc]

/-- The literal signed real part, with no independently supplied angle. -/
theorem actual_polar_real (d m : ℕ) (z theta : ℝ) (k : ℕ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1/3) (hl : CapOK d m l) :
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
      calc
        cis (-(k:ℝ)*theta)*((ampList (actualBits d m z l) theta:ℂ)*
          cis ((refMean d m z-meanLoss d z l)*theta+
            errorList (actualBits d m z l) theta))
            = (ampList (actualBits d m z l) theta:ℂ)*
              (cis (-(k:ℝ)*theta)*cis ((refMean d m z-meanLoss d z l)*theta+
                errorList (actualBits d m z l) theta)) := by ring
        _ = (ampList (actualBits d m z l) theta:ℂ)*cis
          (-(k:ℝ)*theta+((refMean d m z-meanLoss d z l)*theta+
            errorList (actualBits d m z l) theta)) := by rw [←cis_add]
        _ = _ := by
          congr 1
          congr 1
          ring]
  simp [pathAmp,actualBits,Complex.mul_re,cis_re]

def literalPayment (d m : ℕ) (z theta : ℝ) (k : ℕ) (l : ℕ → ℕ) : ℝ :=
  phasePayment ((refMean d m z-meanLoss d z l-(k:ℝ))*theta)
    (costList (actualBits d m z l) theta)

/-- Pointwise actual source comparison, with no moment, variance-reserve,
Gaussian approximation, independence, or damping premise. The only
remaining payment is the explicitly defined actual-law phase square. -/
theorem actual_source_polar_lower (d m : ℕ) (z theta : ℝ) (k : ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1/3) (ht : 0 ≤ theta)
    (hm : m < 2^(d+1)) :
    Real.exp (-(refVariance (d+1) m z*theta^2/2+
      referenceCost (d+1) m z theta)) -
      jointExpect (d+1) m m 0 z (fun l =>
        Real.exp (-recoveredReserve d m z theta+
          2*angularCost (probability z) theta*(l 0:ℝ))*
          literalPayment (d+1) m z theta k l)
      ≤ ExactFourier.phase (numB (2*m)) z k theta := by
  let B := Real.exp (-(refVariance (d+1) m z*theta^2/2+
    referenceCost (d+1) m z theta))
  let F := fun l : ℕ → ℕ =>
    Real.exp (-recoveredReserve d m z theta+
      2*angularCost (probability z) theta*(l 0:ℝ))*
      literalPayment (d+1) m z theta k l
  have h := joint_mono_cap (d+1) m m 0 le_rfl z hz (fun l => B-F l)
    (fun l => (centerFactor k theta*charProduct (d+1) m z
      (centeredPoint z theta) l).re) (fun l hl => by
      rw [actual_polar_real (d+1) m z theta k l hz hz1 hl]
      have he := errorList_bounds (actualBits (d+1) m z l) theta ht
        (small_actual (d+1) m z l hz hz1)
      have hc := signed_cos_lower
        ((refMean (d+1) m z-meanLoss (d+1) z l-(k:ℝ))*theta) _ _ he.1 he.2
      have hp := phasePayment_nonneg
        ((refMean (d+1) m z-meanLoss (d+1) z l-(k:ℝ))*theta) _
          (by linarith only [he.1,he.2])
      have ha := ampList_nonneg (actualBits (d+1) m z l) theta
      have href := (referenceAmp_lower (d+1) m z theta hz hz1 ht).trans
        (reference_le_path (d+1) m z 1 theta l hz hz1 hl)
      have hu := pathAmp_recovered_upper d m z theta l hz hz1 hl
      have hneg := mul_le_mul_of_nonneg_right hu hp
      have hcos := mul_le_mul_of_nonneg_left hc ha
      change B-F l ≤ _
      dsimp [F,B,literalPayment]
      change 0 ≤ pathAmp (d+1) m z 1 theta l at ha
      change _ ≤ pathAmp (d+1) m z 1 theta l * _ at hcos
      have hmain : B-Real.exp (-recoveredReserve d m z theta+
          2*angularCost (probability z) theta*(l 0:ℝ))*
          phasePayment ((refMean (d+1) m z-meanLoss (d+1) z l-(k:ℝ))*theta)
            (costList (actualBits (d+1) m z l) theta) ≤
        pathAmp (d+1) m z 1 theta l*(1-phasePayment
          ((refMean (d+1) m z-meanLoss (d+1) z l-(k:ℝ))*theta)
            (costList (actualBits (d+1) m z l) theta)) := by
        nlinarith only [href,hneg]
      exact hmain.trans hcos)
  have he : jointExpect (d+1) m m 0 z (fun l => B-F l) =
      B-jointExpect (d+1) m m 0 z F := by
    have hh := joint_linear (d+1) m m 0 le_rfl z hz (fun _ => B) F 1 (-1) 0
    simpa [joint_const (d+1) m m 0 le_rfl z hz B,sub_eq_add_neg] using hh
  rw [he] at h
  change B-jointExpect (d+1) m m 0 z F ≤ jointPhase (d+1) m z k theta at h
  rw [jointPhase_eq (d+1) m hm z hz] at h
  exact h

end
end Swarm.BBFM7.ExactPolar
#print axioms Swarm.BBFM7.ExactPolar.reference_le_path
#print axioms Swarm.BBFM7.ExactPolar.pathAmp_recovered_upper
#print axioms Swarm.BBFM7.ExactPolar.actual_source_polar_lower
