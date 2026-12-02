import Swarm.Contributions.BBFM7RootConditionedTail
import Swarm.Contributions.BBFM7PolarSignedLoss

/-! Root-conditioned signed loss. In contrast to a marginal Cauchy-Schwarz
payment, the mixed term uses the exact hinge identity a*l*H=H^2+H
and the affine descendant mean conditional on l. -/

open Finset
namespace Swarm.BBFM7.RootConditionedTail
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open PolarStopLoss

noncomputable section
set_option maxHeartbeats 2000000

def rootAvg (d m : ℕ) (z q : ℝ) (f : ℕ → ℝ) : ℝ :=
  jointExpect (d+1) m m 0 z (fun l => W z q l*f (l 0))

lemma rootAvg_add (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (f g : ℕ → ℝ) :
    rootAvg d m z q (fun l => f l+g l) =
      rootAvg d m z q f+rootAvg d m z q g := by
  unfold rootAvg
  have e : (fun l : ℕ → ℕ => W z q l*(f (l 0)+g (l 0))) =
      (fun l => W z q l*f (l 0)+W z q l*g (l 0)) := by funext l; ring
  rw [e,AggregateLoss.joint_add (d+1) m m 0 le_rfl z hz]

lemma rootAvg_scale (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (c : ℝ) (f : ℕ → ℝ) :
    rootAvg d m z q (fun l => c*f l) = c*rootAvg d m z q f := by
  unfold rootAvg
  have e : (fun l : ℕ → ℕ => W z q l*(c*f (l 0))) =
      (fun l => c*(W z q l*f (l 0))) := by funext l; ring
  rw [e,joint_scale (d+1) m m 0 le_rfl z hz]

lemma rootAvg_const (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (c : ℝ) :
    rootAvg d m z q (fun _ => c) = c*S d m z q := by
  have e : (fun _ : ℕ => c) = fun _ => c*(1:ℝ) := by funext i; ring
  rw [e,rootAvg_scale d m z q hz]
  simp [rootAvg,S]

/-- Condition on the literal root before paying the nonnegative weight.
Every child retains the exact conditional cap (m-l)/2. -/
lemma root_bound (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 0 ≤ q)
    (f : (ℕ → ℕ) → ℝ) (g : ℕ → ℝ)
    (h : ∀ l ≤ m, jointExpect d (m/2) ((m-l)/2) 0 (z^2)
      (fun t => f (consLag l t)) ≤ g l) :
    jointExpect (d+1) m m 0 z (fun l => W z q l*f l) ≤ rootAvg d m z q g := by
  unfold rootAvg
  simp only [jointExpect,W,consLag]
  apply conditional_mono m m 0 le_rfl z hz
  intro l hl
  rw [joint_scale d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z),
    joint_const d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z)]
  exact mul_le_mul_of_nonneg_left (h l hl) (pow_nonneg hq _)

lemma root_raw_caps (d m : ℕ) (z q : ℝ) (hz : 0 < z) (hq : 0 ≤ q)
    (hR : rho z*q < 1) :
    rootAvg d m z q (fun l => (l:ℝ)) ≤ g1 (rho z*q)*S d m z q ∧
    rootAvg d m z q (fun l => (l:ℝ)^2) ≤ g2 (rho z*q)*S d m z q := by
  have hw : ∀ i, 0 ≤ rootLaw m z q i := fun i =>
    mul_nonneg (excessWeight_nonneg m m 0 z hz.le i) (pow_nonneg hq _)
  have hm := raw_moments (rootLaw m z q) m (rho z*q)
    (mul_nonneg (rho_nonneg z) hq) hR hw (rootLaw_step m z q hz hq)
  have hn : 0 < rootNorm m z := by
    simpa only [rootNorm,Nat.sub_zero] using normalizer_pos m m 0 le_rfl z hz.le
  unfold rootAvg
  rw [literal_root d m z q hz.le (fun i => (i:ℝ)),
    literal_root d m z q hz.le (fun i => (i:ℝ)^2),
    literal_root_mass d m z q hz.le]
  simp only [←mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hm.1 hn.le,div_le_div_of_nonneg_right hm.2.1 hn.le⟩

lemma hinge_mul (a : ℝ) (ha : 0 < a) (l : ℕ) :
    (l:ℝ)*hinge a l = ((hinge a l)^2+hinge a l)/a := by
  apply (eq_div_iff ha.ne').2
  unfold hinge
  by_cases h : 0 ≤ a*(l:ℝ)-1
  · rw [max_eq_right h]
    ring
  · rw [max_eq_left (le_of_not_ge h)]
    ring

/-- The two moments of the child are explicitly paid by the scalar
recurrences, with no exact tail expectation left in the conclusion. -/
lemma child_tail_caps (d m l : ℕ) (hl : l ≤ m) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    let g := gain d (z^2)
    let h := g+2*intercept d (m/2) (z^2)
    let D := slack d (m/2) (z^2)
    jointExpect d (m/2) ((m-l)/2) 0 (z^2) (fun t => 2*meanLoss d (z^2) t) ≤ g*(l:ℝ)+h ∧
    jointExpect d (m/2) ((m-l)/2) 0 (z^2) (fun t => (2*meanLoss d (z^2) t)^2) ≤
      (g*(l:ℝ)+h)^2+4*D := by
  dsimp only
  have hz2 : 0 < z^2 := sq_pos_of_pos hz
  have hz21 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
  let g := gain d (z^2)
  let B := intercept d (m/2) (z^2)
  let s : ℝ := (m/2-(m-l)/2:ℕ)
  let U := g*(l:ℝ)+g+2*B
  have hg : 0 ≤ g := gain_nonneg _ _ hz2 hz21
  have hB : 0 ≤ B := intercept_nonneg _ _ _ hz2 hz21
  have hn : 2*(m/2-(m-l)/2) ≤ l+1 := by omega
  have hc0 : (2:ℝ)*((m/2-(m-l)/2:ℕ):ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hn
  have hc : 2*s ≤ (l:ℝ)+1 := by dsimp [s]; exact hc0
  have hv : 0 ≤ g*s+B := add_nonneg (mul_nonneg hg (Nat.cast_nonneg _)) hB
  have hu : 2*(g*s+B) ≤ U := by
    dsimp [U]
    nlinarith only [mul_le_mul_of_nonneg_left hc hg]
  have hsq : (2*(g*s+B))^2 ≤ U^2 := pow_le_pow_left₀ (by positivity) hu 2
  have hm := actual_conditional_moments d (m/2) ((m-l)/2) 0 (by omega) (z^2) hz2 hz21
  change _ ≤ g*s+B ∧ _ ≤ (g*s+B)^2+slack d (m/2) (z^2) at hm
  have e : (fun t : ℕ → ℕ => (2*meanLoss d (z^2) t)^2) =
      (fun t => 4*(meanLoss d (z^2) t)^2) := by funext t; ring
  rw [e,joint_scale d (m/2) ((m-l)/2) 0 (by omega) (z^2) hz2.le,
    joint_scale d (m/2) ((m-l)/2) 0 (by omega) (z^2) hz2.le]
  constructor <;> nlinarith only [hm.1,hm.2,hu,hsq]

/-- Direct signed second moment and adverse first moment for the whole
actual source path. The conclusion has no moment or independence premise. -/
theorem actual_full_signed_loss (d m : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/3) :
    let q := polarQ z
    let a := rootCoeff z
    let R := rho z*q
    let M := S d m z q
    let g := gain d (z^2)
    let h := g+2*intercept d (m/2) (z^2)
    let D := slack d (m/2) (z^2)
    let C := centeredCap a R
    let F := hingeFirstCap a R
    let G := hingeSecondCap a R
    jointExpect (d+1) m m 0 z (fun l => W z q l*(meanLoss (d+1) z l-1)^2) ≤
      M*(C+2*(g/a*(G+F)+h*F)+g^2*g2 R+2*g*h*g1 R+h^2+4*D) ∧
    jointExpect (d+1) m m 0 z (fun l => W z q l*max 0 (meanLoss (d+1) z l-1)) ≤
      M*(F+g*g1 R+h) := by
  dsimp only
  let q := polarQ z
  let a := rootCoeff z
  let R := rho z*q
  let M := S d m z q
  let g := gain d (z^2)
  let h := g+2*intercept d (m/2) (z^2)
  let D := slack d (m/2) (z^2)
  let C := centeredCap a R
  let F := hingeFirstCap a R
  let G := hingeSecondCap a R
  let H := hinge a
  let X : ℕ → ℝ := fun l => a*(l:ℝ)-1
  let U : ℕ → ℝ := fun l => g*(l:ℝ)+h
  let Q := rootAvg d m z q
  have hz2 : 0 < z^2 := sq_pos_of_pos hz
  have hz21 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (show 0 ≤ 1-z by linarith),hz1]
  have hg : 0 ≤ g := gain_nonneg _ _ hz2 hz21
  have hh : 0 ≤ h := add_nonneg hg (mul_nonneg (by norm_num) (intercept_nonneg _ _ _ hz2 hz21))
  have hp := polar_params z hz hz1
  have ha : 0 < a := hp.1
  have hq : 0 ≤ q := hp.2.2.1
  have hR : R < 1 := hp.2.2.2
  have hH (l : ℕ) : 0 ≤ H l := le_max_left _ _
  have hc := actual_polar_root_caps d m z hz hz1
  change Q (fun l => (X l)^2) ≤ C*M ∧ Q H ≤ F*M ∧
    Q (fun l => (H l)^2) ≤ G*M at hc
  have hr := root_raw_caps d m z q hz hq hR
  change Q (fun l => (l:ℝ)) ≤ g1 R*M ∧ Q (fun l => (l:ℝ)^2) ≤ g2 R*M at hr
  have hchild (l : ℕ) (hl : l ≤ m) :
      jointExpect d (m/2) ((m-l)/2) 0 (z^2)
        (fun t => (meanLoss (d+1) z (consLag l t)-1)^2) ≤
        (X l)^2+2*H l*U l+(U l)^2+4*D ∧
      jointExpect d (m/2) ((m-l)/2) 0 (z^2)
        (fun t => max 0 (meanLoss (d+1) z (consLag l t)-1)) ≤ H l+U l := by
    let E := jointExpect d (m/2) ((m-l)/2) 0 (z^2)
    let Y : (ℕ → ℕ) → ℝ := fun t => 2*meanLoss d (z^2) t
    have hy (t : ℕ → ℕ) : 0 ≤ Y t :=
      mul_nonneg (by norm_num) (ActualSignedArc128.meanLoss_nonneg d (z^2) hz2 hz21 t)
    have hxy (t : ℕ → ℕ) : meanLoss (d+1) z (consLag l t)-1 = X l+Y t := by
      rw [loss_cons]
      dsimp [X,Y,a,rootCoeff,coeff]
      ring
    have h0 := child_tail_caps d m l hl z hz (by linarith)
    change E Y ≤ U l ∧ E (fun t => (Y t)^2) ≤ (U l)^2+4*D at h0
    have h1 := joint_mono d (m/2) ((m-l)/2) 0 (by omega) (z^2) hz2.le
      (fun t => (meanLoss (d+1) z (consLag l t)-1)^2)
      (fun t => 1*(Y t)^2+(2*H l)*Y t+(X l)^2) (by
        intro t
        rw [hxy]
        have hx : X l ≤ H l := le_max_right _ _
        nlinarith only [mul_le_mul_of_nonneg_right hx (hy t)])
    have h2 := joint_mono d (m/2) ((m-l)/2) 0 (by omega) (z^2) hz2.le
      (fun t => max 0 (meanLoss (d+1) z (consLag l t)-1))
      (fun t => 1*Y t+0*Y t+H l) (by
        intro t
        rw [hxy]
        simp only [one_mul,zero_mul,add_zero]
        apply max_le
        · exact add_nonneg (hy t) (hH l)
        · have hx : X l ≤ H l := le_max_right _ _
          linarith only [hx])
    rw [joint_linear d (m/2) ((m-l)/2) 0 (by omega) (z^2) hz2.le] at h1 h2
    have hm := mul_le_mul_of_nonneg_left h0.1 (show 0 ≤ 2*H l from mul_nonneg (by norm_num) (hH l))
    change E _ ≤ _ ∧ E _ ≤ _
    constructor <;> nlinarith only [h1,h2,h0.1,h0.2,hm]
  have h1 := root_bound d m z q hz.le hq
    (fun l => (meanLoss (d+1) z l-1)^2)
    (fun l => (X l)^2+2*H l*U l+(U l)^2+4*D)
    (fun l hl => (hchild l hl).1)
  have h2 := root_bound d m z q hz.le hq
    (fun l => max 0 (meanLoss (d+1) z l-1))
    (fun l => H l+U l)
    (fun l hl => (hchild l hl).2)
  change _ ≤ Q (fun l => (X l)^2+2*H l*U l+(U l)^2+4*D) at h1
  change _ ≤ Q (fun l => H l+U l) at h2
  have ep : (fun l : ℕ => (X l)^2+2*H l*U l+(U l)^2+4*D) =
      (fun l => (X l)^2+(2*(g/a))*(H l)^2+(2*(g/a)+2*h)*H l+
        g^2*(l:ℝ)^2+(2*g*h)*(l:ℝ)+(h^2+4*D)) := by
    funext l
    have he := hinge_mul a ha l
    change (l:ℝ)*H l = ((H l)^2+H l)/a at he
    dsimp [U]
    calc
      _ = (X l)^2+2*g*((l:ℝ)*H l)+2*h*H l+(g*(l:ℝ)+h)^2+4*D := by ring
      _ = _ := by rw [he]; ring
  have ef : (fun l : ℕ => H l+U l) =
      (fun l => H l+g*(l:ℝ)+h) := by funext l; dsimp [U]; ring
  rw [ep] at h1
  rw [ef] at h2
  dsimp [Q] at h1 h2 hc hr
  -- All coefficients of the expanded root payment are nonnegative.
  simp only [rootAvg_add d m z q hz.le,rootAvg_scale d m z q hz.le,
    rootAvg_const d m z q hz.le] at h1 h2
  have hc2 := mul_le_mul_of_nonneg_left hc.2.2 (show 0 ≤ 2*(g/a) by positivity)
  have hc1 := mul_le_mul_of_nonneg_left hc.2.1 (show 0 ≤ 2*(g/a)+2*h by positivity)
  have hr2 := mul_le_mul_of_nonneg_left hr.2 (sq_nonneg g)
  have hr1 := mul_le_mul_of_nonneg_left hr.1 (show 0 ≤ 2*g*h by positivity)
  have hr0 := mul_le_mul_of_nonneg_left hr.1 hg
  change _ ≤ M*(C+2*(g/a*(G+F)+h*F)+g^2*g2 R+2*g*h*g1 R+h^2+4*D) ∧
    _ ≤ M*(F+g*g1 R+h)
  change _ ≤ _ at h1
  change _ ≤ _ at h2
  constructor
  · nlinarith only [h1,hc.1,hc1,hc2,hr1,hr2]
  · nlinarith only [h2,hc.2.1,hr0]

#print axioms actual_full_signed_loss
end
end Swarm.BBFM7.RootConditionedTail
