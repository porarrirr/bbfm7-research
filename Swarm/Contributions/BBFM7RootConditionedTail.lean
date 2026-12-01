import Swarm.Contributions.BBFM7OuterDependentMoments

/-! A conditional affine/quadratic envelope for the literal dyadic mean loss.
The conditional cap, rather than independence or a marginal L2 sum, controls
the entire descendant loss. The two scalar recurrences are finite at every
positive tilt and every row/depth. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.RootConditionedTail
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.SmallTilt
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section
set_option maxHeartbeats 2000000

def geom1 (r : ℝ) : ℝ := r/(1-r)
def geom2 (r : ℝ) : ℝ := r*(1+r)/(1-r)^2
def mu (m : ℕ) (z : ℝ) : ℝ := min (m:ℝ) (geom1 (rho z))
def nu (m : ℕ) (z : ℝ) : ℝ := min (m:ℝ)^2 (geom2 (rho z))

lemma geom_nonneg (z : ℝ) (hz : 0 < z) :
    0 ≤ geom1 (rho z) ∧ (geom1 (rho z))^2 ≤ geom2 (rho z) := by
  have hr := rho_nonneg z
  have hd : 0 < 1-rho z := sub_pos.mpr (rho_lt_one z hz)
  refine ⟨div_nonneg hr hd.le,?_⟩
  unfold geom1 geom2
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [hr]

lemma cap_nonneg (m : ℕ) (z : ℝ) (hz : 0 < z) :
    0 ≤ mu m z ∧ (mu m z)^2 ≤ nu m z := by
  have h := geom_nonneg z hz
  have hm : 0 ≤ mu m z := le_min (Nat.cast_nonneg _) h.1
  refine ⟨hm,le_min ?_ ?_⟩
  · exact pow_le_pow_left₀ hm (min_le_left _ _) 2
  · exact (pow_le_pow_left₀ hm (min_le_right _ _) 2).trans h.2

/-- Capacity clipping and the geometric bounds hold simultaneously for the
same finite excess law. -/
lemma excess_caps (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 < z) :
    excessAvg m a b z (fun i => (i:ℝ)) ≤ mu m z ∧
    excessAvg m a b z (fun i => (i:ℝ)^2) ≤ nu m z := by
  have h := normalized_excess m a b ha z hz
  dsimp only at h
  have hd : 0 < 1-rho z := sub_pos.mpr (rho_lt_one z hz)
  have h1 : excessAvg m a b z (fun i => (i:ℝ)) ≤ geom1 (rho z) := by
    apply (le_div_iff₀ hd).2
    nlinarith only [h.1]
  have h2 : excessAvg m a b z (fun i => (i:ℝ)^2) ≤ geom2 (rho z) := by
    apply (le_div_iff₀ (sq_pos_of_pos hd)).2
    nlinarith only [h.2.1]
  have hcap (f : ℕ → ℝ) (C : ℝ) (hf : ∀ i ≤ m, f i ≤ C) :
      excessAvg m a b z f ≤ C := by
    unfold excessAvg
    apply (div_le_iff₀ (normalizer_pos m a b ha z hz.le)).2
    unfold weighted
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
    have hh := mul_le_mul_of_nonneg_left (hf i him)
      (excessWeight_nonneg m a b z hz.le i)
    nlinarith only [hh]
  refine ⟨le_min (hcap _ _ (fun i hi => by exact_mod_cast hi)) h1,
    le_min (hcap _ _ (fun i hi => ?_)) h2⟩
  exact pow_le_pow_left₀ (Nat.cast_nonneg i) (by exact_mod_cast hi) 2

lemma conditional_caps (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 < z) :
    let s : ℝ := (m-a:ℕ)
    conditional m a b z (fun l => (l:ℝ)) ≤ s+mu m z ∧
    conditional m a b z (fun l => (l:ℝ)^2) ≤
      s^2+2*s*mu m z+nu m z := by
  dsimp only
  let s : ℝ := (m-a:ℕ)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have h := excess_caps m a b ha z hz
  have h1 : conditional m a b z (fun l => (l:ℝ)) =
      excessAvg m a b z (fun i => (i:ℝ))+s := by
    change excessAvg m a b z (fun i => ((m-a+i:ℕ):ℝ)) = _
    have he : (fun i : ℕ => ((m-a+i:ℕ):ℝ)) =
        (fun i : ℕ => 1*(i:ℝ)+0*(i:ℝ)^2+s) := by
      funext i; rw [Nat.cast_add]; dsimp [s]; ring
    rw [he,excessAvg_affine m a b ha z hz.le]
    ring
  have h2 : conditional m a b z (fun l => (l:ℝ)^2) =
      excessAvg m a b z (fun i => (i:ℝ)^2)+
        2*s*excessAvg m a b z (fun i => (i:ℝ))+s^2 := by
    change excessAvg m a b z (fun i => ((m-a+i:ℕ):ℝ)^2) = _
    have he : (fun i : ℕ => ((m-a+i:ℕ):ℝ)^2) =
        (fun i : ℕ => 1*(i:ℝ)^2+(2*s)*(i:ℝ)+s^2) := by
      funext i; rw [Nat.cast_add]; dsimp [s]; ring
    rw [he,excessAvg_affine m a b ha z hz.le]
    ring
  change _ ≤ s+mu m z ∧ _ ≤ s^2+2*s*mu m z+nu m z
  rw [h1,h2]
  exact ⟨by linarith only [h.1],
    by linarith only [h.2,mul_le_mul_of_nonneg_left h.1 (show 0 ≤ 2*s by positivity)]⟩

def coeff (z : ℝ) : ℝ := 2*(probability z-probability (z^2))
def gain : ℕ → ℝ → ℝ
  | 0, _ => 0
  | d+1,z => coeff z+gain d (z^2)

def intercept : ℕ → ℕ → ℝ → ℝ
  | 0,_,_ => 0
  | d+1,m,z => gain (d+1) z*mu m z+gain d (z^2)+2*intercept d (m/2) (z^2)

def slack : ℕ → ℕ → ℝ → ℝ
  | 0,_,_ => 0
  | d+1,m,z => (gain (d+1) z)^2*(nu m z-(mu m z)^2)+4*slack d (m/2) (z^2)

lemma coeff_nonneg (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) : 0 ≤ coeff z := by
  have h : z^2 ≤ z := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1)]
  unfold coeff
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (ActualSignedArc128.prob_mono' _ _ (sq_nonneg _) h))

lemma gain_closed (d : ℕ) (z : ℝ) :
    gain d z = 2*(probability z-probability (levelTilt d z)) := by
  induction d generalizing z with
  | zero => simp [gain,levelTilt]
  | succ d ih => rw [gain,ih,levelTilt]; unfold coeff; ring

lemma gain_nonneg (d : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ gain d z := by
  induction d generalizing z with
  | zero => simp [gain]
  | succ d ih =>
    rw [gain]
    exact add_nonneg (coeff_nonneg z hz hz1)
      (ih (z^2) (sq_pos_of_pos hz) (by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]))

lemma intercept_nonneg (d m : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ intercept d m z := by
  induction d generalizing m z with
  | zero => simp [intercept]
  | succ d ih =>
    have hz2 : 0 < z^2 := sq_pos_of_pos hz
    have hz21 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
    rw [intercept]
    exact add_nonneg
      (add_nonneg (mul_nonneg (gain_nonneg _ _ hz hz1) (cap_nonneg m z hz).1)
        (gain_nonneg _ _ hz2 hz21))
      (mul_nonneg (by norm_num) (ih (m/2) (z^2) hz2 hz21))

lemma slack_nonneg (d m : ℕ) (z : ℝ) (hz : 0 < z) : 0 ≤ slack d m z := by
  induction d generalizing m z with
  | zero => simp [slack]
  | succ d ih =>
    rw [slack]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (cap_nonneg m z hz).2))
      (mul_nonneg (by norm_num) (ih (m/2) (z^2) (sq_pos_of_pos hz)))

/-- Exact loss decomposition: this is the source's existing meanLoss,
not a new surrogate probability model. -/
lemma loss_cons (d : ℕ) (z : ℝ) (l : ℕ) (t : ℕ → ℕ) :
    meanLoss (d+1) z (consLag l t) = coeff z*(l:ℝ)+2*meanLoss d (z^2) t := by
  unfold meanLoss coeff
  rw [Finset.sum_range_succ']
  simp only [levelTilt,consLag,pow_zero,mul_one]
  rw [Finset.mul_sum]
  have he : (∑ i ∈ range d, 2*(2:ℝ)^(i+1)*
      (probability (levelTilt i (z^2))-probability ((levelTilt i (z^2))^2))*(t i:ℝ)) =
      ∑ i ∈ range d, 2*(2*(2:ℝ)^i*
      (probability (levelTilt i (z^2))-probability ((levelTilt i (z^2))^2))*(t i:ℝ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  rw [he]
  ring

/-- One conditional child after observing the literal parent lag.
The mean and square remain coupled through the inherited cap. -/
lemma child_envelope (d m l : ℕ) (hl : l ≤ m) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (h : let s : ℝ := (m/2-(m-l)/2:ℕ)
      jointExpect d (m/2) ((m-l)/2) 0 (z^2) (meanLoss d (z^2)) ≤
        gain d (z^2)*s+intercept d (m/2) (z^2) ∧
      jointExpect d (m/2) ((m-l)/2) 0 (z^2) (fun t => (meanLoss d (z^2) t)^2) ≤
        (gain d (z^2)*s+intercept d (m/2) (z^2))^2+slack d (m/2) (z^2)) :
    let g := gain d (z^2)
    let B := intercept d (m/2) (z^2)
    let D := slack d (m/2) (z^2)
    let A := coeff z*(l:ℝ)
    let U := g*(l:ℝ)+g+2*B
    jointExpect d (m/2) ((m-l)/2) 0 (z^2)
      (fun t => A+2*meanLoss d (z^2) t) ≤ A+U ∧
    jointExpect d (m/2) ((m-l)/2) 0 (z^2)
      (fun t => (A+2*meanLoss d (z^2) t)^2) ≤ (A+U)^2+4*D := by
  dsimp only at h ⊢
  let g := gain d (z^2)
  let B := intercept d (m/2) (z^2)
  let D := slack d (m/2) (z^2)
  let A := coeff z*(l:ℝ)
  let s : ℝ := (m/2-(m-l)/2:ℕ)
  let V := g*s+B
  let U := g*(l:ℝ)+g+2*B
  have hz2 : 0 < z^2 := sq_pos_of_pos hz
  have hz21 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
  have hg : 0 ≤ g := gain_nonneg _ _ hz2 hz21
  have hB : 0 ≤ B := intercept_nonneg _ _ _ hz2 hz21
  have hA : 0 ≤ A := mul_nonneg (coeff_nonneg z hz hz1) (Nat.cast_nonneg _)
  have hv : 0 ≤ V := add_nonneg (mul_nonneg hg (Nat.cast_nonneg _)) hB
  have hn : 2*(m/2-(m-l)/2) ≤ l+1 := by omega
  have hc : 2*s ≤ (l:ℝ)+1 := by exact_mod_cast hn
  have hVU : 2*V ≤ U := by
    dsimp [V,U]
    nlinarith only [mul_le_mul_of_nonneg_left hc hg]
  have hsq : (A+2*V)^2 ≤ (A+U)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hVU]) 2
  have h1 := joint_linear d (m/2) ((m-l)/2) 0 (by omega) (z^2) hz2.le
    (meanLoss d (z^2)) (meanLoss d (z^2)) 2 0 A
  have h2 := joint_linear d (m/2) ((m-l)/2) 0 (by omega) (z^2) hz2.le
    (fun t => (meanLoss d (z^2) t)^2) (meanLoss d (z^2)) 4 (4*A) (A^2)
  have e1 : (fun t : ℕ → ℕ => A+2*meanLoss d (z^2) t) =
      (fun t => 2*meanLoss d (z^2) t+0*meanLoss d (z^2) t+A) := by funext t; ring
  have e2 : (fun t : ℕ → ℕ => (A+2*meanLoss d (z^2) t)^2) =
      (fun t => 4*(meanLoss d (z^2) t)^2+(4*A)*meanLoss d (z^2) t+A^2) := by
    funext t; ring
  change _ ≤ V ∧ _ ≤ V^2+D at h
  change jointExpect d _ _ 0 _ (fun t => A+2*meanLoss d (z^2) t) ≤ A+U ∧
    jointExpect d _ _ 0 _ (fun t => (A+2*meanLoss d (z^2) t)^2) ≤ (A+U)^2+4*D
  rw [e1,e2,h1,h2]
  constructor
  · nlinarith only [h.1,hVU]
  · have hm := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ 4*A by positivity)
    nlinarith only [h.2,hm,hsq]

/-- The all-depth joint moment envelope, without any stochastic hypothesis
on the descendants. The induction follows the actual conditional source. -/
theorem actual_conditional_moments (d m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    let U := gain d z*((m-a:ℕ):ℝ)+intercept d m z
    jointExpect d m a b z (meanLoss d z) ≤ U ∧
    jointExpect d m a b z (fun t => (meanLoss d z t)^2) ≤ U^2+slack d m z := by
  induction d generalizing m a b z with
  | zero => simp [gain,intercept,slack,jointExpect,meanLoss]
  | succ d ih =>
    dsimp only
    let g := gain (d+1) z
    let h := gain d (z^2)+2*intercept d (m/2) (z^2)
    let D := slack d (m/2) (z^2)
    let s : ℝ := (m-a:ℕ)
    have hz2 : 0 < z^2 := sq_pos_of_pos hz
    have hz21 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
    have hg : 0 ≤ g := gain_nonneg _ _ hz hz1
    have hh : 0 ≤ h := add_nonneg (gain_nonneg _ _ hz2 hz21)
      (mul_nonneg (by norm_num) (intercept_nonneg _ _ _ hz2 hz21))
    have hs : 0 ≤ s := Nat.cast_nonneg _
    have hm := conditional_caps m a b ha z hz
    change _ ≤ s+mu m z ∧ _ ≤ s^2+2*s*mu m z+nu m z at hm
    have child (l : ℕ) (hl : l ≤ m) :
        jointExpect d (m/2) ((m-l)/2) 0 (z^2)
          (fun t => meanLoss (d+1) z (consLag l t)) ≤ g*(l:ℝ)+h ∧
        jointExpect d (m/2) ((m-l)/2) 0 (z^2)
          (fun t => (meanLoss (d+1) z (consLag l t))^2) ≤ (g*(l:ℝ)+h)^2+4*D := by
      have hc := child_envelope d m l hl z hz hz1
        (ih (m/2) ((m-l)/2) 0 (by omega) (z^2) hz2 hz21)
      have he : coeff z*(l:ℝ)+(gain d (z^2)*(l:ℝ)+gain d (z^2)+
          2*intercept d (m/2) (z^2)) = g*(l:ℝ)+h := by dsimp [g,h,gain]; ring
      simpa only [loss_cons,he,D] using hc
    have h1 := conditional_mono m a b ha z hz.le _ _ (fun l hl => (child l hl).1)
    have h2 := conditional_mono m a b ha z hz.le _ _ (fun l hl => (child l hl).2)
    have e1 : conditional m a b z (fun l => g*(l:ℝ)+h) =
        g*conditional m a b z (fun l => (l:ℝ))+h := by
      simpa only [zero_mul,add_zero] using
        conditional_linear m a b ha z hz.le (fun l => (l:ℝ)) (fun l => (l:ℝ)) g 0 h
    have e2 : conditional m a b z (fun l => (g*(l:ℝ)+h)^2+4*D) =
        g^2*conditional m a b z (fun l => (l:ℝ)^2)+
          2*g*h*conditional m a b z (fun l => (l:ℝ))+(h^2+4*D) := by
      have he : (fun l : ℕ => (g*(l:ℝ)+h)^2+4*D) =
          (fun l => g^2*(l:ℝ)^2+(2*g*h)*(l:ℝ)+(h^2+4*D)) := by funext l; ring
      rw [he,conditional_linear m a b ha z hz.le]
    rw [e1] at h1
    rw [e2] at h2
    have hm1 := mul_le_mul_of_nonneg_left hm.1 hg
    have hm2 := mul_le_mul_of_nonneg_left hm.2 (sq_nonneg g)
    have hm3 := mul_le_mul_of_nonneg_left hm.1 (show 0 ≤ 2*g*h by positivity)
    change jointExpect (d+1) m a b z (meanLoss (d+1) z) ≤
        g*s+(g*mu m z+h) ∧
      jointExpect (d+1) m a b z (fun t => (meanLoss (d+1) z t)^2) ≤
        (g*s+(g*mu m z+h))^2+slack (d+1) m z
    rw [slack]
    change _ ≤ _ ∧ _ ≤ (g*s+(g*mu m z+h))^2+
      (g^2*(nu m z-(mu m z)^2)+4*D)
    constructor
    · rw [jointExpect]
      nlinarith only [h1,hm1]
    · rw [jointExpect]
      nlinarith only [h2,hm2,hm3]

#print axioms actual_conditional_moments
end
end Swarm.BBFM7.RootConditionedTail
