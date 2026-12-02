import Swarm.Contributions.BBFM7SingleReferenceHybrid

/-!
A fixed Gaussian, rather than a conditional Gaussian mixture.
Only reference Bernoulli factors enter the third/fourth Taylor budget.
The actual conditional law enters through the centered-merge payment
and the literal second moment of the phase. No variance-reserve premise.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.SingleReferenceHybrid
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section

def gaussianBit (z t : ℝ) : ℂ := (Real.exp (-(unitV z*t^2/2)) : ℂ)
def bitError (z t : ℝ) : ℝ := unitV z*(|t|^3/6+t^4/24)

lemma bitError_nonneg (z t : ℝ) (hz : 0 ≤ z) : 0 ≤ bitError z t := by
  unfold bitError
  have := unitV_nonneg z hz
  positivity

lemma gaussianBit_norm (z t : ℝ) (hz : 0 ≤ z) : ‖gaussianBit z t‖ ≤ dampBit z t := by
  unfold gaussianBit dampBit unitV
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact gaussian_damping _ _ (probability_bounds z hz).1 (probability_bounds z hz).2

lemma gaussianBit_norm_one (z t : ℝ) (hz : 0 ≤ z) : ‖gaussianBit z t‖ ≤ 1 :=
  (gaussianBit_norm z t hz).trans (dampBit_le_one z t hz)

/-- Absolute reference Taylor error; no mixed conditional phase term. -/
theorem bit_gaussian_error (z t : ℝ) (hz : 0 ≤ z) :
    ‖bit z t-gaussianBit z t‖ ≤ bitError z t := by
  let p := probability z
  have hp := (probability_bounds z hz).1
  have hp1 := (probability_bounds z hz).2
  have h1 := bernoulli_real_fourth p t hp hp1
  have h2 := bernoulli_imag_cubic p t hp hp1
  have h3 : variance p*(1-2*variance p)*|t|^3/6 ≤ variance p*|t|^3/6 := by
    have hh := mul_nonneg (show 0 ≤ variance p*variance p by nlinarith [sq_nonneg (variance p)])
      (show 0 ≤ |t|^3 by positivity)
    nlinarith only [hh]
  calc
    _ ≤ |(bit z t-gaussianBit z t).re|+|(bit z t-gaussianBit z t).im| := norm_components _
    _ = |bernRe p t-Real.exp (-(variance p*t^2/2))|+|bernIm p t| := by
      simp [bit,gaussianBit,toComplex,bernoulli,unitV,p]
      have hexp : Complex.exp (-(↑(variance (probability z))*↑t^2/2)) =
          (Real.exp (-(variance (probability z)*t^2/2)):ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hexp]
      simp only [Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    _ ≤ _ := by
      unfold bitError unitV
      change _ ≤ variance p*(|t|^3/6+t^4/24)
      linarith only [h1,h2,h3]

/-- Keep every common damping factor except the one being replaced. -/
lemma pow_difference_damped (a b : ℂ) (D : ℝ) (hD : 0 ≤ D)
    (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ D) (n : ℕ) :
    ‖a^(n+1)-b^(n+1)‖ ≤ ((n+1:ℕ):ℝ)*D^n*‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : a^(n+1+1)-b^(n+1+1) =
        a*(a^(n+1)-b^(n+1))+(a-b)*b^(n+1) := by
      rw [pow_succ' a (n+1),pow_succ' b (n+1)]
      ring
    change ‖a^(n+1+1)-b^(n+1+1)‖ ≤ _
    rw [he]
    calc
      _ ≤ ‖a*(a^(n+1)-b^(n+1))‖+‖(a-b)*b^(n+1)‖ := norm_add_le _ _
      _ ≤ D*(((n+1:ℕ):ℝ)*D^n*‖a-b‖)+‖a-b‖*D^(n+1) := by
        rw [norm_mul,norm_mul,norm_pow]
        exact add_le_add (mul_le_mul ha ih (norm_nonneg _) hD)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg b) hb _) (norm_nonneg _))
      _ = _ := by push_cast; rw [pow_succ]; ring

def refGaussian : ℕ → ℕ → ℝ → ℝ → ℂ
  | 0,_,_,_ => 1
  | d+1,m,z,t =>
    gaussianBit z t^(2*m)*refGaussian d (m/2) (z^2) (2*t)

def refError : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0,_,_,_ => 0
  | d+1,m,z,t =>
    (2*(m:ℝ))*bitError z t+refError d (m/2) (z^2) (2*t)

lemma refError_nonneg (d m : ℕ) (z t : ℝ) (hz : 0 ≤ z) : 0 ≤ refError d m z t := by
  induction d generalizing m z t with
  | zero => simp [refError]
  | succ d ih =>
    rw [refError]
    exact add_nonneg (by have := bitError_nonneg z t hz; positivity)
      (ih _ _ _ (sq_nonneg z))

lemma refGaussian_norm (d m : ℕ) (z t : ℝ) (hz : 0 ≤ z) :
    ‖refGaussian d m z t‖ ≤ 1 := by
  induction d generalizing m z t with
  | zero => simp [refGaussian]
  | succ d ih =>
    rw [refGaussian,norm_mul,norm_pow]
    have hh : ‖gaussianBit z t‖^(2*m) ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (gaussianBit_norm_one z t hz) (2*m)
    simpa using mul_le_mul hh (ih _ _ _ (sq_nonneg z)) (norm_nonneg _)
      (by norm_num : (0:ℝ) ≤ 1)

lemma pathC_zero_step (d m : ℕ) (z t : ℝ) :
    pathC (d+1) m z t (fun _ => 0) =
      bit z t^(2*m)*pathC d (m/2) (z^2) (2*t) (fun _ => 0) := by
  simp [pathC,original,pow_mul]

lemma reference_error (d m : ℕ) (z t : ℝ) (hz : 0 ≤ z) :
    ‖pathC d m z t (fun _ => 0)-refGaussian d m z t‖ ≤ refError d m z t := by
  induction d generalizing m z t with
  | zero => simp [pathC,refGaussian,refError]
  | succ d ih =>
    rw [pathC_zero_step,refGaussian,refError]
    have hA : ‖bit z t^(2*m)‖ ≤ 1 := by
      rw [norm_pow]
      simpa using pow_le_pow_left₀ (norm_nonneg _) (bit_norm_one z t hz) (2*m)
    have hB := refGaussian_norm d (m/2) (z^2) (2*t) (sq_nonneg z)
    have hh := product_difference _ (pathC d (m/2) (z^2) (2*t) (fun _ => 0))
      (gaussianBit z t^(2*m)) _ hA hB
    have hp := pow_difference (bit z t) (gaussianBit z t)
      (bit_norm_one _ _ hz) (gaussianBit_norm_one _ _ hz) (2*m)
    have hb := mul_le_mul_of_nonneg_left (bit_gaussian_error z t hz)
      (Nat.cast_nonneg (α:=ℝ) (2*m))
    push_cast at hp hb
    linarith only [hh,ih (m/2) (z^2) (2*t) (sq_nonneg z),hp,hb]

/-- A single original root bit may be lost; all other reference root
bits (including their Gaussian substitutes) still damp the comparison. -/
theorem reference_error_root (d m : ℕ) (z t : ℝ) (hz : 0 ≤ z) (hm : 0 < m) :
    ‖pathC (d+1) m z t (fun _ => 0)-refGaussian (d+1) m z t‖ ≤
      Real.exp (-((2*m-1:ℕ):ℝ)*unitV z*(1-Real.cos t))*refError (d+1) m z t := by
  let D := dampBit z t
  let A := bit z t
  let B := gaussianBit z t
  let T := pathC d (m/2) (z^2) (2*t) (fun _ => 0)
  let R := refGaussian d (m/2) (z^2) (2*t)
  let n := 2*m-1
  have hn : n+1=2*m := by dsimp [n]; omega
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hD1 : D ≤ 1 := dampBit_le_one z t hz
  have hA : ‖A‖ ≤ D := bit_norm z t
  have hB : ‖B‖ ≤ D := gaussianBit_norm z t hz
  have hR : ‖R‖ ≤ 1 := refGaussian_norm _ _ _ _ (sq_nonneg z)
  have hT : ‖T-R‖ ≤ refError d (m/2) (z^2) (2*t) := reference_error _ _ _ _ (sq_nonneg z)
  have hpow := pow_difference_damped A B D hD hA hB n
  have hAb : ‖A-B‖ ≤ bitError z t := bit_gaussian_error z t hz
  have hAn : ‖A^(n+1)‖ ≤ D^n := by
    rw [norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) hA _).trans
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_left hD1 (pow_nonneg hD n)
  have hP : ‖A^(n+1)*T-B^(n+1)*R‖ ≤
      D^n*(refError d (m/2) (z^2) (2*t)+((n+1:ℕ):ℝ)*bitError z t) := by
    calc
      _ = ‖A^(n+1)*(T-R)+(A^(n+1)-B^(n+1))*R‖ := by congr 1; ring
      _ ≤ ‖A^(n+1)*(T-R)‖+‖(A^(n+1)-B^(n+1))*R‖ := norm_add_le _ _
      _ ≤ D^n*refError d (m/2) (z^2) (2*t)+
          ((n+1:ℕ):ℝ)*D^n*bitError z t := by
        rw [norm_mul,norm_mul]
        apply add_le_add (mul_le_mul hAn hT (norm_nonneg _) (pow_nonneg hD _))
        calc
          _ ≤ ‖A^(n+1)-B^(n+1)‖*1 :=
            mul_le_mul_of_nonneg_left hR (norm_nonneg _)
          _ ≤ _ := by
            rw [mul_one]
            exact hpow.trans (mul_le_mul_of_nonneg_left hAb (by positivity))
      _ = _ := by ring
  have hd : D^n = Real.exp (-(n:ℝ)*unitV z*(1-Real.cos t)) := by
    dsimp [D,dampBit]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hd,hn] at hP
  rw [pathC_zero_step,refGaussian,refError]
  change ‖A^(2*m)*T-B^(2*m)*R‖ ≤ _
  push_cast at hP
  convert hP using 1
  ring

/-- Exact fixed reference Gaussian: all original bits, zero lags. -/
theorem refGaussian_eq_bits (d m : ℕ) (z w theta : ℝ) :
    refGaussian d m z (w*theta) =
      (((factors (pathBits (layers d m z w (fun _ => 0))) theta).map Factor.gauss).prod : ℂ) := by
  induction d generalizing m z w with
  | zero => simp [refGaussian,factors,pathBits,layers]
  | succ d ih =>
    rw [refGaussian,layers,pathBits]
    simp only [factors,layerBits,Nat.sub_zero,List.replicate_zero,List.append_nil,
      List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,
      Complex.ofReal_mul,Complex.ofReal_pow]
    have h := ih (m/2) (z^2) (2*w)
    simp only [factors] at h
    rw [← h]
    have hg : gaussianBit z (w*theta) =
        ((bernoulli (probability z) (w*theta)).gauss : ℂ) := rfl
    rw [hg]
    ring

theorem referenceGaussian_eq (d m : ℕ) (z t : ℝ) :
    refGaussian d m z t = (Real.exp (-(refVariance d m z*t^2/2)):ℂ) := by
  have h := refGaussian_eq_bits d m z 1 t
  simp only [one_mul] at h
  rw [h]
  change (((factors (actualBits d m z (fun _ => 0)) t).map Factor.gauss).prod:ℂ) = _
  rw [gaussian_product,actual_variance d m z _ (by intro i hi; simp)]
  simp [varShift]

def referencePayment (d m : ℕ) (z t : ℝ) : ℝ :=
  Real.exp (-((2*m-1:ℕ):ℝ)*unitV z*(1-Real.cos t))*refError d m z t

def referenceValue (d m : ℕ) (z t : ℝ) : ℝ :=
  Real.exp (-(refVariance d m z*t^2/2))

/-- Crucial unconditional pointwise comparison for the original source.
The only stochastic terms are the literal second moment of the actual
phase and the literal merge payment. There is no random Gaussian,
no lower bound on the conditional variance, and no assumed interval
certificate. This is valid for all theta, including negative theta. -/
theorem actual_source_single_gaussian (d m k : ℕ) (z t : ℝ)
    (hm : 0 < m) (hd : m < 2^(d+1)) (hz : 0 ≤ z) (hzu : z ≤ 1/3) :
    referenceValue (d+1) m z t *
      (1-jointExpect (d+1) m m 0 z (fun l => (shiftPhase (d+1) m k z t l)^2)/2) -
      jointExpect (d+1) m m 0 z (rootPayment (d+1) m z t) -
      referencePayment (d+1) m z t ≤
      ExactFourier.phase (numB (2*m)) z k t := by
  let G := referenceValue (d+1) m z t
  let P := referencePayment (d+1) m z t
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have h := joint_mono (d+1) m m 0 le_rfl z hz
    (fun l => G*(1-(shiftPhase (d+1) m k z t l)^2/2)-P)
    (referenceRotated (d+1) m k z t) (by
      intro l
      let x := shiftPhase (d+1) m k z t l
      let u := cis x
      let Q := pathC (d+1) m z t (fun _ => 0)
      let R := refGaussian (d+1) m z t
      have hQR : ‖Q-R‖ ≤ P := reference_error_root d m z t hz hm
      have he : |(u*Q).re-(u*R).re| ≤ P := by
        calc
          _ = |(u*(Q-R)).re| := by rw [mul_sub,Complex.sub_re]
          _ ≤ ‖u*(Q-R)‖ := Complex.abs_re_le_norm _
          _ = ‖Q-R‖ := by rw [norm_mul,norm_cis,one_mul]
          _ ≤ _ := hQR
      have hRG : (u*R).re = Real.cos x*G := by
        dsimp [u,R,G,referenceValue]
        rw [referenceGaussian_eq,Complex.mul_re,cis_re,cis_im,
          Complex.ofReal_re,Complex.ofReal_im]
        ring
      have hcos := mul_le_mul_of_nonneg_right
        (Real.one_sub_sq_div_two_le_cos (x:=x)) hG
      change G*(1-x^2/2)-P ≤ (u*Q).re
      rw [hRG] at he
      linarith only [(abs_le.mp he).1,hcos])
  have hlin : (fun l => G*(1-(shiftPhase (d+1) m k z t l)^2/2)-P) =
      (fun l => (-G/2)*(shiftPhase (d+1) m k z t l)^2+0*(0:ℝ)+(G-P)) := by
    funext l
    ring
  rw [hlin,joint_linear (d+1) m m 0 le_rfl z hz] at h
  have hsrc := actual_source_single_reference d m k z t hd hz hzu
  dsimp [G,P] at *
  linarith only [h,hsrc]

end

/-- Closed scalar checks for the cell-free paper bound. These are
rational guards, not an assertion that the real integral has replayed. -/
theorem far_large_scalar_checks :
    (2*(1+11/48+4/27+16/3^7):ℚ)<3 ∧
    (2*(1+4/3+16/27+128/3^7):ℚ)<6 ∧
    (2*(1+8/3+64/27+1024/3^7):ℚ)<14 ∧
    (4*(1/2+4*(9/10)+16*(5/8))/8192+32/3^7+128/3^15:ℚ)<11/500 ∧
    (39/2/90+13/100+3/500:ℚ)<9/25 ∧
    (8/35*(1-4/3*(9/25)^2)-
      (11/500*(43/10)+(32/5)/90+(14/24)*15/8192+1/200):ℚ)>1/100 := by
  norm_num

#print axioms bit_gaussian_error
#print axioms reference_error_root
#print axioms referenceGaussian_eq
#print axioms actual_source_single_gaussian
#print axioms far_large_scalar_checks

end Swarm.BBFM7.SingleReferenceHybrid
