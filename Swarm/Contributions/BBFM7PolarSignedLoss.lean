import Swarm.Contributions.BBFM7PolarStopLoss

/-! Transport the finite stop-loss estimate onto the actual source,
then keep the signed root/tail cross term instead of charging the
whole centered root norm. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.PolarStopLoss

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open OuterDependentMoments

noncomputable section
set_option maxHeartbeats 2000000

def polarQ (z : ℝ) : ℝ := 1/(1-prob z*(1-prob z)/16)

def rootCoeff (z : ℝ) : ℝ := 2*(probability z-probability (z^2))

def rootLaw (m : ℕ) (z q : ℝ) (i : ℕ) : ℝ :=
  excessWeight m m 0 z i*q^i

def rootNorm (m : ℕ) (z : ℝ) : ℝ :=
  weighted (excessWeight m m 0 z) (fun _ => 1) (m+1)

def W (_z q : ℝ) (l : ℕ → ℕ) : ℝ := q^(l 0)

def S (d m : ℕ) (z q : ℝ) : ℝ :=
  jointExpect (d+1) m m 0 z (W z q)

lemma rootLaw_step (m : ℕ) (z q : ℝ) (hz : 0 < z) (hq : 0 ≤ q) :
    ∀ i, rootLaw m z q (i+1) ≤ (rho z*q)*rootLaw m z q i := by
  intro i
  unfold rootLaw
  rw [pow_succ]
  calc
    _ ≤ (rho z*excessWeight m m 0 z i)*(q^i*q) :=
      mul_le_mul_of_nonneg_right (excessWeight_step m m 0 le_rfl z hz i)
        (mul_nonneg (pow_nonneg hq _) hq)
    _ = _ := by ring

lemma literal_root (d m : ℕ) (z q : ℝ) (_hz : 0 ≤ z) (f : ℕ → ℝ) :
    jointExpect (d+1) m m 0 z (fun l => W z q l*f (l 0)) =
      weighted (rootLaw m z q) f (m+1)/rootNorm m z := by
  simp only [jointExpect,W,consLag]
  have he : (fun l => jointExpect d (m/2) ((m-l)/2) 0 (z^2)
      (fun _ => q^l*f l)) = (fun l => q^l*f l) := by
    funext l
    exact joint_const d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) _
  rw [he]
  simp only [conditional,Nat.sub_self,Nat.zero_add,Nat.sub_zero,rootNorm]
  congr 1
  unfold weighted rootLaw
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma literal_root_mass (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) :
    S d m z q = weighted (rootLaw m z q) (fun _ => 1) (m+1)/rootNorm m z := by
  simpa only [mul_one,S] using literal_root d m z q hz (fun _ => 1)

lemma polar_params (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/3) :
    0 < rootCoeff z ∧ rootCoeff z ≤ 1 ∧
      0 ≤ polarQ z ∧ rho z*polarQ z < 1 := by
  let p := prob z
  have hp : 0 < p := prob_pos z hz
  have hp4 : p ≤ 1/4 := by
    dsimp [p,prob]
    apply (div_le_iff₀ (show 0 < 1+z by positivity)).2
    linarith
  have hv : 0 < p*(1-p) := mul_pos hp (by linarith)
  have hv4 : p*(1-p) ≤ 1/4 := by nlinarith only [sq_nonneg (p-1/2)]
  have hd : 0 < 1-p*(1-p)/16 := by linarith
  have hr : rho z=1-2*p*(1-p) := rho_prob z hz
  have hzsq : z^2 < z := by
    nlinarith only [mul_pos hz (show 0<1-z by linarith)]
  have hpp : prob (z^2) < p := by
    dsimp [p,prob]
    apply (div_lt_div_iff₀ (by positivity : 0<1+z^2)
      (by positivity : 0<1+z)).2
    linarith only [hzsq]
  have hpp0 := prob_pos (z^2) (sq_pos_of_pos hz)
  change 0 < 2*(p-prob (z^2)) ∧ 2*(p-prob (z^2)) ≤ 1 ∧
    0 ≤ 1/(1-p*(1-p)/16) ∧ rho z*(1/(1-p*(1-p)/16)) < 1
  refine ⟨by linarith,by linarith,div_nonneg (by norm_num) hd.le,?_⟩
  rw [mul_one_div]
  apply (div_lt_iff₀ hd).2
  linarith only [hr,hv]

/-- No assumed centered or adverse root moment on the literal source. -/
theorem actual_polar_root_caps (d m : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/3) :
    let a := rootCoeff z
    let q := polarQ z
    let R := rho z*q
    jointExpect (d+1) m m 0 z (fun l => W z q l*(a*(l 0:ℝ)-1)^2) ≤
        centeredCap a R*S d m z q ∧
    jointExpect (d+1) m m 0 z (fun l => W z q l*hinge a (l 0)) ≤
        hingeFirstCap a R*S d m z q ∧
    jointExpect (d+1) m m 0 z (fun l => W z q l*(hinge a (l 0))^2) ≤
        hingeSecondCap a R*S d m z q := by
  dsimp only
  let a := rootCoeff z
  let q := polarQ z
  let R := rho z*q
  have h := polar_params z hz hz1
  have ha : 0 < a := h.1
  have ha1 : a ≤ 1 := h.2.1
  have hq : 0 ≤ q := h.2.2.1
  have hR : R < 1 := h.2.2.2
  have hR0 : 0 ≤ R := mul_nonneg (rho_nonneg z) hq
  have hw : ∀ i, 0 ≤ rootLaw m z q i := fun i =>
    mul_nonneg (excessWeight_nonneg m m 0 z hz.le i) (pow_nonneg hq _)
  have hzero : ∀ i, m+1 ≤ i → rootLaw m z q i=0 := by
    intro i hi
    simp [rootLaw,excessWeight,show ¬ i ≤ m by omega]
  have hn : 0 < rootNorm m z := by
    simpa only [rootNorm,Nat.sub_zero] using normalizer_pos m m 0 le_rfl z hz.le
  have hc := centered_square (rootLaw m z q) m a R ha.le hR0 hR hw
    (rootLaw_step m z q hz hq)
  have hh := hinge_caps (rootLaw m z q) m a R ha ha1 hR0 hR hw hzero
    (rootLaw_step m z q hz hq)
  change _ ≤ centeredCap a R*S d m z q ∧ _ ≤ hingeFirstCap a R*S d m z q ∧
    _ ≤ hingeSecondCap a R*S d m z q
  rw [literal_root d m z q hz.le (fun i => (a*(i:ℝ)-1)^2),
      literal_root d m z q hz.le (hinge a),
      literal_root d m z q hz.le (fun i => (hinge a i)^2),
      literal_root_mass d m z q hz.le]
  simp only [←mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hc hn.le,
    div_le_div_of_nonneg_right hh.1 hn.le,div_le_div_of_nonneg_right hh.2 hn.le⟩

def tailLoss (d : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range d, 2*(2:ℝ)^(i+1)*
    (probability (levelTilt (i+1) z)-probability ((levelTilt (i+1) z)^2))*(l (i+1):ℝ)

lemma loss_split (d : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    meanLoss (d+1) z l = rootCoeff z*(l 0:ℝ)+tailLoss d z l := by
  unfold meanLoss tailLoss rootCoeff
  rw [Finset.sum_range_succ']
  simp only [levelTilt,pow_zero,mul_one]
  ring

lemma tail_nonneg (d : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (l : ℕ → ℕ) : 0 ≤ tailLoss d z l := by
  unfold tailLoss
  apply Finset.sum_nonneg
  intro i _
  have h := levelTilt_range (i+1) z hz hz1
  have hsq : (levelTilt (i+1) z)^2 ≤ levelTilt (i+1) z := by
    nlinarith only [mul_nonneg h.1.le (sub_nonneg.mpr h.2)]
  exact mul_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (ActualSignedArc128.prob_mono' _ _ (sq_nonneg _) hsq)))
    (Nat.cast_nonneg _)

def tailFirst (d m : ℕ) (z q : ℝ) : ℝ :=
  jointExpect (d+1) m m 0 z (fun l => W z q l*tailLoss d z l)

def tailSecond (d m : ℕ) (z q : ℝ) : ℝ :=
  jointExpect (d+1) m m 0 z (fun l => W z q l*(tailLoss d z l)^2)

/-- The full shift-one mean loss, with separate signed first and second
moment payments. These bounds are on the actual joint source law.
The tail moments here are exact functions of the actual finite law. -/
theorem actual_signed_loss (d m : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/3) :
    let q := polarQ z
    let a := rootCoeff z
    let R := rho z*q
    let M := S d m z q
    jointExpect (d+1) m m 0 z
      (fun l => W z q l*(meanLoss (d+1) z l-1)^2) ≤
        centeredCap a R*M +
          2*Real.sqrt (min (hingeSecondCap a R) (centeredCap a R)*M)*Real.sqrt (tailSecond d m z q) +
          tailSecond d m z q ∧
    jointExpect (d+1) m m 0 z
      (fun l => W z q l*max 0 (meanLoss (d+1) z l-1)) ≤
        hingeFirstCap a R*M+tailFirst d m z q := by
  dsimp only
  let q := polarQ z
  let a := rootCoeff z
  let R := rho z*q
  let M := S d m z q
  let E := jointExpect (d+1) m m 0 z
  let X : (ℕ → ℕ) → ℝ := fun l => a*(l 0:ℝ)-1
  let H : (ℕ → ℕ) → ℝ := fun l => max 0 (X l)
  let Y := tailLoss d z
  let w := W z q
  have hq : 0 ≤ q := (polar_params z hz hz1).2.2.1
  have hw (l : ℕ → ℕ) : 0 ≤ w l := pow_nonneg hq _
  have hy (l : ℕ → ℕ) : 0 ≤ Y l := tail_nonneg d z hz (by linarith) l
  have hc := actual_polar_root_caps d m z hz hz1
  change E (fun l => w l*(X l)^2) ≤ centeredCap a R*M ∧
    E (fun l => w l*H l) ≤ hingeFirstCap a R*M ∧
    E (fun l => w l*(H l)^2) ≤ hingeSecondCap a R*M at hc
  have hsum (l : ℕ → ℕ) : meanLoss (d+1) z l-1 = X l+Y l := by
    rw [loss_split]
    dsimp [X,Y,a]
    ring
  have he1 : E (fun l => w l*(meanLoss (d+1) z l-1)^2) ≤
      E (fun l => w l*(X l)^2)+2*E (fun l => w l*H l*Y l)+
        E (fun l => w l*(Y l)^2) := by
    have h := joint_mono (d+1) m m 0 le_rfl z hz.le
      (fun l => w l*(meanLoss (d+1) z l-1)^2)
      (fun l => w l*(X l)^2+2*(w l*H l*Y l)+w l*(Y l)^2) (by
        intro l
        rw [hsum]
        have hh : X l ≤ H l := le_max_right _ _
        nlinarith only [mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh (hy l)) (hw l)])
    simpa only [E,AggregateLoss.joint_add (d+1) m m 0 le_rfl z hz.le,
      joint_scale (d+1) m m 0 le_rfl z hz.le] using h
  let f : (ℕ → ℕ) → ℝ := fun l => Real.sqrt (w l)*H l
  let g : (ℕ → ℕ) → ℝ := fun l => Real.sqrt (w l)*Y l
  have ef : (fun l => (f l)^2) = fun l => w l*(H l)^2 := by
    funext l
    dsimp [f]
    rw [mul_pow,Real.sq_sqrt (hw l)]
  have eg : (fun l => (g l)^2) = fun l => w l*(Y l)^2 := by
    funext l
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (hw l)]
  have efg : (fun l => f l*g l) = fun l => w l*H l*Y l := by
    funext l
    dsimp [f,g]
    rw [show Real.sqrt (w l)*H l*(Real.sqrt (w l)*Y l) =
      (Real.sqrt (w l))^2*H l*Y l by ring,Real.sq_sqrt (hw l)]
  have hcs := joint_cauchy_schwarz (d+1) m m 0 le_rfl z hz.le f g
  rw [ef,eg,efg] at hcs
  have hY : 0 ≤ tailSecond d m z q :=
    joint_nonneg_all (d+1) m m 0 le_rfl z hz.le _ (fun l => mul_nonneg (hw l) (sq_nonneg _))
  have hH : 0 ≤ E (fun l => w l*(H l)^2) :=
    joint_nonneg_all (d+1) m m 0 le_rfl z hz.le _ (fun l => mul_nonneg (hw l) (sq_nonneg _))
  have hHle : E (fun l => w l*(H l)^2) ≤ E (fun l => w l*(X l)^2) := by
    apply joint_mono (d+1) m m 0 le_rfl z hz.le
    intro l
    apply mul_le_mul_of_nonneg_left _ (hw l)
    by_cases hx : 0 ≤ X l
    · simp [H,max_eq_right hx]
    · simp [H,max_eq_left (le_of_not_ge hx),sq_nonneg (X l)]
  have hmin : E (fun l => w l*(H l)^2) ≤ min (hingeSecondCap a R) (centeredCap a R)*M := by
    by_cases hh : hingeSecondCap a R ≤ centeredCap a R
    · rw [min_eq_left hh]
      exact hc.2.2
    · rw [min_eq_right (le_of_not_ge hh)]
      exact hHle.trans hc.1
  have hcap : 0 ≤ min (hingeSecondCap a R) (centeredCap a R)*M := hH.trans hmin
  have hmix : E (fun l => w l*H l*Y l) ≤
      Real.sqrt (min (hingeSecondCap a R) (centeredCap a R)*M)*Real.sqrt (tailSecond d m z q) := by
    have hsq : (E (fun l => w l*H l*Y l))^2 ≤
        min (hingeSecondCap a R) (centeredCap a R)*M*tailSecond d m z q := by
      exact hcs.trans (mul_le_mul_of_nonneg_right hmin hY)
    have hprod : (Real.sqrt (min (hingeSecondCap a R) (centeredCap a R)*M)*Real.sqrt (tailSecond d m z q))^2 =
        min (hingeSecondCap a R) (centeredCap a R)*M*tailSecond d m z q := by
      rw [mul_pow,Real.sq_sqrt hcap,Real.sq_sqrt hY]
    have hnon : 0 ≤ Real.sqrt (min (hingeSecondCap a R) (centeredCap a R)*M)*Real.sqrt (tailSecond d m z q) := by positivity
    nlinarith only [hsq,hprod,hnon]
  constructor
  · change E (fun l => w l*(meanLoss (d+1) z l-1)^2) ≤
      centeredCap a R*M+2*Real.sqrt (min (hingeSecondCap a R) (centeredCap a R)*M)*
        Real.sqrt (tailSecond d m z q)+tailSecond d m z q
    change _ ≤ _+2*E (fun l => w l*H l*Y l)+tailSecond d m z q at he1
    linarith only [he1,hc.1,hmix]
  · have h := joint_mono (d+1) m m 0 le_rfl z hz.le
      (fun l => w l*max 0 (meanLoss (d+1) z l-1))
      (fun l => w l*H l+w l*Y l) (by
        intro l
        rw [hsum,←mul_add]
        apply mul_le_mul_of_nonneg_left _ (hw l)
        exact max_le (add_nonneg (le_max_left 0 (X l)) (hy l))
          (add_le_add_left (le_max_right 0 (X l)) (Y l)))
    rw [AggregateLoss.joint_add (d+1) m m 0 le_rfl z hz.le] at h
    change _ ≤ E (fun l => w l*H l)+tailFirst d m z q at h
    linarith only [h,hc.2.1]

#print axioms actual_polar_root_caps
#print axioms actual_signed_loss

end
end Swarm.BBFM7.PolarStopLoss
