import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-!
A single-reference hybrid comparison on the literal dependent source.
The centered characteristic function of every path is compared directly
to the *same* zero-lag characteristic product. Centering each group
before the comparison makes a binary merge a second-order perturbation.
The exact shared original root factors are retained. This avoids a
Gaussian mixture with random variances and its lower-reserve premise.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.SingleReferenceHybrid
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section

private lemma norm_sq_components (x : ℂ) : ‖x‖^2 = x.re^2+x.im^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hh
  have hp := mul_pos (sub_pos.mpr hh) (show 0 < x+y by linarith)
  nlinarith only [hp,h]

lemma norm_components (x : ℂ) : ‖x‖ ≤ |x.re|+|x.im| := by
  apply le_of_sq (by positivity)
  rw [norm_sq_components]
  nlinarith only [sq_abs x.re, sq_abs x.im,
    mul_nonneg (abs_nonneg x.re) (abs_nonneg x.im)]

private lemma sin_quadratic (x : ℝ) : |Real.sin x-x| ≤ x^2/2 := by
  by_cases h : |x| ≤ 3
  · have h1 := Real.abs_sub_sin_le x
    rw [abs_sub_comm] at h1
    have hh := mul_le_mul_of_nonneg_left h (sq_nonneg |x|)
    have he : |x|^3 = |x|^2*|x| := by ring
    rw [he] at h1
    nlinarith only [h1,hh,sq_abs x]
  · have h3 : 3 ≤ |x| := by linarith
    have h1 : |Real.sin x-x| ≤ 1+|x| := by
      calc
        _ ≤ |Real.sin x|+|x| := abs_sub _ _
        _ ≤ _ := add_le_add_left (Real.abs_sin_le_one x) |x|
    have hh := mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ |x|+1 by positivity)
    nlinarith only [h1,hh,sq_abs x,h3]

def bit (z t : ℝ) : ℂ := toComplex (bernoulli (probability z) t)
def unitV (z : ℝ) : ℝ := variance (probability z)
def dampBit (z t : ℝ) : ℝ := Real.exp (-(unitV z*(1-Real.cos t)))

lemma unitV_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ unitV z :=
  variance_nonneg' _ (probability_bounds z hz).1 (probability_bounds z hz).2

lemma unitV_formula (z : ℝ) (hz : 0 ≤ z) : unitV z = z/(1+z)^2 := by
  unfold unitV variance probability
  field_simp [show 1+z ≠ 0 by linarith]; ring

lemma dampBit_le_one (z t : ℝ) (hz : 0 ≤ z) : dampBit z t ≤ 1 := by
  unfold dampBit
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (mul_nonneg (unitV_nonneg z hz) (sub_nonneg.mpr (Real.cos_le_one t)))

lemma bit_norm (z t : ℝ) : ‖bit z t‖ ≤ dampBit z t := by
  apply le_of_sq (Real.exp_pos _).le
  rw [norm_sq_components]
  exact bernoulli_damping (probability z) t

lemma bit_norm_one (z t : ℝ) (hz : 0 ≤ z) : ‖bit z t‖ ≤ 1 :=
  (bit_norm z t).trans (dampBit_le_one z t hz)

/-- Center first: a Bernoulli characteristic differs from one by O(t²),
uniformly in t, not merely by O(|t|). -/
theorem bit_sub_one (z t : ℝ) (hz : 0 ≤ z) :
    ‖bit z t-1‖ ≤ unitV z*t^2 := by
  let p := probability z
  have hp := (probability_bounds z hz).1
  have hp1 := (probability_bounds z hz).2
  have hq : 0 ≤ 1-p := by dsimp [p]; linarith
  have hr := (bernoulli_re_interval p t hp hp1).1
  have hru : bernRe p t ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one (-p*t)) hq
    have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one ((1-p)*t)) hp
    unfold bernRe
    linarith only [h1,h2]
  have him : |bernIm p t| ≤ variance p*t^2/2 := by
    calc
      _ = |(1-p)*(Real.sin (-p*t)-(-p*t))+
          p*(Real.sin ((1-p)*t)-((1-p)*t))| := by
        unfold bernIm
        congr 1
        ring
      _ ≤ |(1-p)*(Real.sin (-p*t)-(-p*t))|+
          |p*(Real.sin ((1-p)*t)-((1-p)*t))| := abs_add_le _ _
      _ ≤ (1-p)*((-p*t)^2/2)+p*(((1-p)*t)^2/2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hp]
        exact add_le_add (mul_le_mul_of_nonneg_left (sin_quadratic _) hq)
          (mul_le_mul_of_nonneg_left (sin_quadratic _) hp)
      _ = _ := by unfold variance; ring
  have hre : |bernRe p t-1| ≤ variance p*t^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hru)]
    linarith only [hr]
  calc
    _ ≤ |(bit z t-1).re|+|(bit z t-1).im| := norm_components _
    _ = |bernRe p t-1|+|bernIm p t| := by simp [bit,p,toComplex,bernoulli]
    _ ≤ _ := by dsimp [unitV,p] at *; linarith only [hre,him]

lemma product_difference (a b c d : ℂ) (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a*b-c*d‖ ≤ ‖b-d‖+‖a-c‖ := by
  calc
    _ = ‖a*(b-d)+(a-c)*d‖ := by congr 1; ring
    _ ≤ ‖a*(b-d)‖+‖(a-c)*d‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul,norm_mul]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg (b-d)))
        (by simpa using mul_le_mul_of_nonneg_left hd (norm_nonneg (a-c)))

lemma pow_difference (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ (n:ℝ)*‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    have h := product_difference a (a^n) b (b^n) ha
      (by rw [norm_pow]; simpa using pow_le_pow_left₀ (norm_nonneg b) hb n)
    rw [Nat.cast_succ]
    linarith only [h,ih]

def original (z t : ℝ) : ℂ := bit z t ^ 2
def merged (z t : ℝ) : ℂ := bit (z^2) (2*t)

lemma original_norm (z t : ℝ) (hz : 0 ≤ z) : ‖original z t‖ ≤ 1 := by
  rw [original,norm_pow]
  simpa using pow_le_pow_left₀ (norm_nonneg (bit z t)) (bit_norm_one z t hz) 2

lemma merged_norm (z t : ℝ) : ‖merged z t‖ ≤ 1 :=
  bit_norm_one _ _ (sq_nonneg z)

/-- The variance sign for this tilt range was also found in #445.
Here it is used only to pay a centered merge against a fixed product,
not to compare random Gaussian variances. -/
lemma merge_v (z : ℝ) (hz : 0 ≤ z) (hzu : z ≤ 1/3) :
    4*unitV (z^2) ≤ 2*unitV z := by
  rw [unitV_formula _ (sq_nonneg z),unitV_formula _ hz]
  have hz2 : z^2 ≤ (1/9:ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzu) (show 0 ≤ z+1/3 by linarith)]
  have hz3 : z^3 ≤ (1/27:ℝ) := calc
    z^3 = z^2*z := by ring
    _ ≤ (1/9:ℝ)*(1/3) := mul_le_mul hz2 hzu hz (by norm_num)
    _ = _ := by norm_num
  have h : 2*z*(1+z)^2 ≤ (1+z^2)^2 := by
    nlinarith only [hzu,hz2,hz3,sq_nonneg (z^2)]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*z by positivity)
  calc
    4*(z^2/(1+z^2)^2) = (4*z^2)/(1+z^2)^2 := by ring
    _ ≤ (2*z)/(1+z)^2 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith only [hh])
    _ = _ := by ring

theorem centered_merge (z t : ℝ) (hz : 0 ≤ z) (hzu : z ≤ 1/3) :
    ‖merged z t-original z t‖ ≤ 4*unitV z*t^2 := by
  have ho : ‖original z t-1‖ ≤ 2*unitV z*t^2 := by
    have h := pow_difference (bit z t) 1 (bit_norm_one z t hz) (by simp) 2
    norm_num at h
    have hh := bit_sub_one z t hz
    unfold original
    linarith only [h,hh]
  have hm := bit_sub_one (z^2) (2*t) (sq_nonneg z)
  have hv := mul_le_mul_of_nonneg_right (merge_v z hz hzu) (sq_nonneg t)
  calc
    _ = ‖(merged z t-1)+(1-original z t)‖ := by congr 1; ring
    _ ≤ ‖merged z t-1‖+‖1-original z t‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_sub_rev (1:ℂ) (original z t)]
      unfold merged at *
      nlinarith only [ho,hm,hv]

def pathC : ℕ → ℕ → ℝ → ℝ → (ℕ → ℕ) → ℂ
  | 0,_,_,_,_ => 1
  | d+1,m,z,t,l =>
    original z t^(m-l 0)*merged z t^(l 0)*
      pathC d (m/2) (z^2) (2*t) (fun i => l (i+1))

def hybridCost : ℕ → ℝ → ℝ → (ℕ → ℕ) → ℝ
  | 0,_,_,_ => 0
  | d+1,z,t,l =>
    (l 0:ℝ)*(4*unitV z*t^2)+hybridCost d (z^2) (2*t) (fun i => l (i+1))

lemma hybridCost_nonneg (d : ℕ) (z t : ℝ) (l : ℕ → ℕ) (hz : 0 ≤ z) :
    0 ≤ hybridCost d z t l := by
  induction d generalizing z t l with
  | zero => simp [hybridCost]
  | succ d ih =>
    rw [hybridCost]
    exact add_nonneg (by have := unitV_nonneg z hz; positivity)
      (ih _ _ _ (sq_nonneg z))

lemma pathC_norm (d m : ℕ) (z t : ℝ) (l : ℕ → ℕ) (hz : 0 ≤ z) :
    ‖pathC d m z t l‖ ≤ 1 := by
  induction d generalizing m z t l with
  | zero => simp [pathC]
  | succ d ih =>
    rw [pathC,norm_mul,norm_mul,norm_pow,norm_pow]
    have h1 : ‖original z t‖^(m-l 0) ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg (original z t)) (original_norm z t hz) (m-l 0)
    have h2 : ‖merged z t‖^(l 0) ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg (merged z t)) (merged_norm z t) (l 0)
    have h3 := ih (m/2) (z^2) (2*t) (fun i => l (i+1)) (sq_nonneg z)
    have h4 : ‖original z t‖^(m-l 0)*‖merged z t‖^(l 0) ≤ 1 := by
      simpa using mul_le_mul h1 h2 (by positivity) (by norm_num : (0:ℝ) ≤ 1)
    simpa using mul_le_mul h4 h3 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

lemma square_le_third (z : ℝ) (hz : 0 ≤ z) (hzu : z ≤ 1/3) : z^2 ≤ 1/3 := by
  nlinarith only [mul_nonneg hz (sub_nonneg.mpr hzu),hzu]

/-- Contractive hybrid telescope, without any independence of lags. -/
theorem pathC_difference (d m : ℕ) (z t : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hzu : z ≤ 1/3) (hc : CapOK d m l) :
    ‖pathC d m z t l-pathC d m z t (fun _ => 0)‖ ≤ hybridCost d z t l := by
  induction d generalizing m z t l with
  | zero => simp [pathC,hybridCost]
  | succ d ih =>
    have h0 : l 0 ≤ m := by simpa using hc 0 (by omega)
    let A := original z t
    let B := merged z t
    let T := pathC d (m/2) (z^2) (2*t) (fun i => l (i+1))
    let R := pathC d (m/2) (z^2) (2*t) (fun _ => 0)
    have hT := ih (m/2) (z^2) (2*t) (fun i => l (i+1))
      (sq_nonneg z) (square_le_third z hz hzu) (cap_tail d m l hc)
    have hA := original_norm z t hz
    have hB := merged_norm z t
    have hR := pathC_norm d (m/2) (z^2) (2*t) (fun _ => 0) (sq_nonneg z)
    have hp := pow_difference B A hB hA (l 0)
    have hm := mul_le_mul_of_nonneg_left (centered_merge z t hz hzu) (Nat.cast_nonneg (α:=ℝ) (l 0))
    have he : ‖B^(l 0)*T-A^(l 0)*R‖ ≤ hybridCost (d+1) z t l := by
      have hh := product_difference (B^(l 0)) T (A^(l 0)) R
        (by rw [norm_pow]; simpa using pow_le_pow_left₀ (norm_nonneg B) hB (l 0)) hR
      dsimp [A,B,T,R] at *
      rw [hybridCost]
      linarith only [hh,hT,hp,hm]
    have heq : pathC (d+1) m z t l-pathC (d+1) m z t (fun _ => 0) =
        A^(m-l 0)*(B^(l 0)*T-A^(l 0)*R) := by
      have ha : A^(m-l 0)*A^(l 0) = A^m := by rw [← pow_add,Nat.sub_add_cancel h0]
      simp only [pathC,Nat.sub_zero,pow_zero,mul_one]
      change A^(m-l 0)*B^(l 0)*T-A^m*R = _
      rw [← ha]
      ring
    rw [heq,norm_mul]
    have ha : ‖A^(m-l 0)‖ ≤ 1 := by
      rw [norm_pow]
      simpa using pow_le_pow_left₀ (norm_nonneg A) hA (m-l 0)
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
      (by simpa using mul_le_mul_of_nonneg_right ha (hybridCost_nonneg _ _ _ _ hz))

/-- The stronger root-retained form: the shared original groups are not
lost to the telescope, even when it changes a root merged group. -/
theorem pathC_difference_root (d m : ℕ) (z t : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hzu : z ≤ 1/3) (hc : CapOK (d+1) m l) :
    ‖pathC (d+1) m z t l-pathC (d+1) m z t (fun _ => 0)‖ ≤
      Real.exp (-2*(m-l 0:ℕ)*unitV z*(1-Real.cos t))*hybridCost (d+1) z t l := by
  have h0 : l 0 ≤ m := by simpa using hc 0 (by omega)
  let A := original z t
  let B := merged z t
  let T := pathC d (m/2) (z^2) (2*t) (fun i => l (i+1))
  let R := pathC d (m/2) (z^2) (2*t) (fun _ => 0)
  have hT := pathC_difference d (m/2) (z^2) (2*t) (fun i => l (i+1))
    (sq_nonneg z) (square_le_third z hz hzu) (cap_tail d m l hc)
  have hA := original_norm z t hz
  have hB := merged_norm z t
  have hR := pathC_norm d (m/2) (z^2) (2*t) (fun _ => 0) (sq_nonneg z)
  have hp := pow_difference B A hB hA (l 0)
  have hm := mul_le_mul_of_nonneg_left (centered_merge z t hz hzu) (Nat.cast_nonneg (α:=ℝ) (l 0))
  have he : ‖B^(l 0)*T-A^(l 0)*R‖ ≤ hybridCost (d+1) z t l := by
    have hh := product_difference (B^(l 0)) T (A^(l 0)) R
      (by rw [norm_pow]; simpa using pow_le_pow_left₀ (norm_nonneg B) hB (l 0)) hR
    dsimp [A,B,T,R] at *
    rw [hybridCost]
    linarith only [hh,hT,hp,hm]
  have heq : pathC (d+1) m z t l-pathC (d+1) m z t (fun _ => 0) =
      A^(m-l 0)*(B^(l 0)*T-A^(l 0)*R) := by
    have ha : A^(m-l 0)*A^(l 0) = A^m := by rw [← pow_add,Nat.sub_add_cancel h0]
    simp only [pathC,Nat.sub_zero,pow_zero,mul_one]
    change A^(m-l 0)*B^(l 0)*T-A^m*R = _
    rw [← ha]
    ring
  rw [heq,norm_mul]
  have hroot : ‖A^(m-l 0)‖ ≤ Real.exp (-2*(m-l 0:ℕ)*unitV z*(1-Real.cos t)) := by
    dsimp [A,original]
    rw [norm_pow,norm_pow,← pow_mul]
    calc
      _ ≤ dampBit z t^(2*(m-l 0)) :=
        pow_le_pow_left₀ (norm_nonneg _) (bit_norm z t) _
      _ = _ := by
        rw [dampBit,← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  exact mul_le_mul hroot he (norm_nonneg _) (Real.exp_pos _).le

/-- Identification with the centered factors of the actual bit list,
not an approximation or a distributional substitution. -/
theorem pathC_eq (d m : ℕ) (z w theta : ℝ) (l : ℕ → ℕ) :
    pathC d m z (w*theta) l =
      ((factors (pathBits (layers d m z w l)) theta).map toComplex).prod := by
  induction d generalizing m z w l with
  | zero => simp [pathC,pathBits,layers,factors]
  | succ d ih =>
    rw [pathC,layers,pathBits]
    simp only [factors,layerBits,Nat.sub_zero,List.map_append,List.prod_append,
      List.map_replicate,List.prod_replicate]
    have hh := ih (m/2) (z^2) (2*w) (fun i => l (i+1))
    simp only [factors] at hh
    rw [← hh]
    simp only [original,merged,bit,← pow_mul]
    rw [show 2*(w*theta)=2*w*theta by ring]

def shiftPhase (d m k : ℕ) (z t : ℝ) (l : ℕ → ℕ) : ℝ :=
  (bitsMean (actualBits d m z l)-(k:ℝ))*t

def referenceRotated (d m k : ℕ) (z t : ℝ) (l : ℕ → ℕ) : ℝ :=
  (cis (shiftPhase d m k z t l)*pathC d m z t (fun _ => 0)).re

def rootPayment (d m : ℕ) (z t : ℝ) (l : ℕ → ℕ) : ℝ :=
  min 2 (Real.exp (-2*(m-l 0:ℕ)*unitV z*(1-Real.cos t))*hybridCost d z t l)

lemma norm_cis (x : ℝ) : ‖cis x‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I x

/-- Source-level real Fourier lower bound against a single rotated
reference product, with the exact literal joint expectation of the
merge payment. No assumed Gaussian reserve or conditional phase bound. -/
theorem actual_source_single_reference (d m k : ℕ) (z t : ℝ)
    (hm : m < 2^(d+1)) (hz : 0 ≤ z) (hzu : z ≤ 1/3) :
    jointExpect (d+1) m m 0 z (referenceRotated (d+1) m k z t) -
      jointExpect (d+1) m m 0 z (rootPayment (d+1) m z t) ≤
      ExactFourier.phase (numB (2*m)) z k t := by
  rw [← jointPhase_eq (d+1) m hm z hz k t,jointPhase_rotated (d+1) m z t k hz]
  have h := joint_mono_cap (d+1) m m 0 le_rfl z hz
    (fun l => referenceRotated (d+1) m k z t l-rootPayment (d+1) m z t l)
    (fun l => rotated (actualBits (d+1) m z l) t (k:ℝ)) (by
      intro l hc
      let u := cis (shiftPhase (d+1) m k z t l)
      let P := pathC (d+1) m z t l
      let Q := pathC (d+1) m z t (fun _ => 0)
      have hp := pathC_eq (d+1) m z 1 t l
      simp only [one_mul] at hp
      have he : rotated (actualBits (d+1) m z l) t (k:ℝ) = (u*P).re := by
        dsimp [u,P,shiftPhase]
        rw [hp]
        simp only [rotated,actualBits,Complex.mul_re,cis_re,cis_im]
      have hr : ‖P-Q‖ ≤ rootPayment (d+1) m z t l := by
        apply le_min
        · have hh := norm_sub_le P Q
          have hP := pathC_norm (d+1) m z t l hz
          have hQ := pathC_norm (d+1) m z t (fun _ => 0) hz
          dsimp [P,Q] at *
          linarith only [hh,hP,hQ]
        · exact pathC_difference_root d m z t l hz hzu hc
      have hdiff : |(u*P).re-(u*Q).re| ≤ rootPayment (d+1) m z t l := by
        calc
          _ = |(u*(P-Q)).re| := by rw [mul_sub,Complex.sub_re]
          _ ≤ ‖u*(P-Q)‖ := Complex.abs_re_le_norm _
          _ = ‖P-Q‖ := by rw [norm_mul,norm_cis,one_mul]
          _ ≤ _ := hr
      rw [he]
      change (u*Q).re-rootPayment (d+1) m z t l ≤ (u*P).re
      linarith only [(abs_le.mp hdiff).1])
  rw [OuterDependentMoments.joint_sub (d+1) m m 0 le_rfl z hz] at h
  exact h

end

#print axioms bit_sub_one
#print axioms centered_merge
#print axioms pathC_difference_root
#print axioms pathC_eq
#print axioms actual_source_single_reference

end Swarm.BBFM7.SingleReferenceHybrid
