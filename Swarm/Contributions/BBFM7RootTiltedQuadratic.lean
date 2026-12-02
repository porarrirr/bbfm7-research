import Swarm.Contributions.BBFM7RootWeightedTaylor

/-!
Root-only change of measure on the literal dependent source law.
The tilted root weights are finite, exact and geometric-ratio dominated.
Every child still has precisely the original conditional transition.
This supplies the quadratic (not merely linear) weighted phase payment.
-/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.RootTiltedQuadratic
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open OuterDependentMoments (joint_minkowski_finset joint_cauchy_schwarz joint_nonneg_all)
open RootWeightedTaylor

noncomputable section
set_option maxHeartbeats 2000000

def tiltedWeight (m : ℕ) (z q : ℝ) (i : ℕ) : ℝ :=
  excessWeight m m 0 z i * q^i

def tiltedRatio (z q : ℝ) : ℝ := rho z*q

def tiltedAverage (m : ℕ) (z q : ℝ) (f : ℕ → ℝ) : ℝ :=
  weighted (tiltedWeight m z q) f (m+1) /
    weighted (tiltedWeight m z q) (fun _ => 1) (m+1)

def rootMass (m : ℕ) (z q : ℝ) : ℝ :=
  weighted (tiltedWeight m z q) (fun _ => 1) (m+1) /
    weighted (excessWeight m m 0 z) (fun _ => 1) (m+1)

lemma tiltedWeight_nonneg (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (i : ℕ) : 0 ≤ tiltedWeight m z q i :=
  mul_nonneg (excessWeight_nonneg m m 0 z hz i) (pow_nonneg (by linarith) _)

lemma tiltedWeight_step (m : ℕ) (z q : ℝ) (hz : 0 < z) (hq : 1 ≤ q)
    (i : ℕ) : tiltedWeight m z q (i+1) ≤ tiltedRatio z q * tiltedWeight m z q i := by
  unfold tiltedWeight tiltedRatio
  rw [pow_succ]
  calc
    _ ≤ (rho z * excessWeight m m 0 z i) * (q^i*q) :=
      mul_le_mul_of_nonneg_right (excessWeight_step m m 0 le_rfl z hz i) (by positivity)
    _ = _ := by ring

lemma tiltedNormalizer_pos (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q) :
    0 < weighted (tiltedWeight m z q) (fun _ => 1) (m+1) := by
  have h0 := normalizer_pos m m 0 le_rfl z hz
  apply h0.trans_le
  unfold weighted
  apply Finset.sum_le_sum
  intro i _
  simp only [mul_one, tiltedWeight]
  have hp : 1 ≤ q^i := one_le_pow₀ hq
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hp (excessWeight_nonneg m m 0 z hz i)

lemma rootMass_pos (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q) :
    0 < rootMass m z q :=
  div_pos (tiltedNormalizer_pos m z q hz hq) (normalizer_pos m m 0 le_rfl z hz)

lemma tiltedAverage_mono (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (f g : ℕ → ℝ) (h : ∀ i ≤ m, f i ≤ g i) :
    tiltedAverage m z q f ≤ tiltedAverage m z q g := by
  unfold tiltedAverage
  apply div_le_div_of_nonneg_right _ (tiltedNormalizer_pos m z q hz hq).le
  unfold weighted
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (h i (by have := Finset.mem_range.mp hi; omega))
    (tiltedWeight_nonneg m z q hz hq i)

lemma tiltedAverage_linear (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (f g : ℕ → ℝ) (A B C : ℝ) :
    tiltedAverage m z q (fun i => A*f i+B*g i+C) =
      A*tiltedAverage m z q f+B*tiltedAverage m z q g+C := by
  unfold tiltedAverage
  simp only [weighted_add, weighted_scale]
  rw [weighted_const (tiltedWeight m z q) (m+1) C]
  simp only [add_div, mul_div_assoc,
    div_self (ne_of_gt (tiltedNormalizer_pos m z q hz hq)), mul_one]

lemma tiltedAverage_const (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (C : ℝ) : tiltedAverage m z q (fun _ => C) = C := by
  simpa only [zero_mul, zero_add] using
    tiltedAverage_linear m z q hz hq (fun _ => 0) (fun _ => 0) 0 0 C

lemma tiltedAverage_nonneg (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ tiltedAverage m z q f := by
  unfold tiltedAverage weighted
  exact div_nonneg (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (tiltedWeight_nonneg m z q hz hq i) (hf i)))
    (tiltedNormalizer_pos m z q hz hq).le

/-- Root tilting changes only the root finite geometric ratio. In particular
the *relative* second moment, not just its absolute upper bound, survives. -/
theorem tilted_root_moments (m : ℕ) (z q : ℝ) (hz : 0 < z) (hq : 1 ≤ q)
    (hr : tiltedRatio z q < 1) :
    let r := tiltedRatio z q
    let E1 := tiltedAverage m z q (fun i => (i:ℝ))
    let E2 := tiltedAverage m z q (fun i => (i:ℝ)^2)
    (1-r)*E1 ≤ r ∧ (1-r)^2*E2 ≤ r*(1+r) ∧
      (1-r)*E2 ≤ (1+r)*E1 := by
  dsimp
  let w := tiltedWeight m z q
  let r := tiltedRatio z q
  have hr0 : 0 ≤ r := mul_nonneg (rho_nonneg z) (by linarith)
  have hW := tiltedNormalizer_pos m z q hz.le hq
  have h1 := first_moment_payment w r m hr0
    (tiltedWeight_nonneg m z q hz.le hq) (tiltedWeight_step m z q hz hq)
  have h2 := second_moment_payment w r m hr0 hr.le
    (tiltedWeight_nonneg m z q hz.le hq) (tiltedWeight_step m z q hz hq)
  have hrel := SmallTilt.relative_second w r m hr0
    (tiltedWeight_nonneg m z q hz.le hq) (tiltedWeight_step m z q hz hq)
  unfold tiltedAverage
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hW).2 h1
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hW).2 h2
  · rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hrel hW.le

/-- Exact rational centered second-moment cap. Retaining the signed linear
term is essential: bounding the raw second moment loses the shift-one gain. -/
def centerCap (r a : ℝ) : ℝ :=
  1 + max 0 (a^2*((1+r)/(1-r))-2*a) * (r/(1-r))

theorem tilted_center_square (m : ℕ) (z q a : ℝ) (hz : 0 < z) (hq : 1 ≤ q)
    (hr : tiltedRatio z q < 1) :
    tiltedAverage m z q (fun i => (a*(i:ℝ)-1)^2) ≤
      centerCap (tiltedRatio z q) a := by
  let r := tiltedRatio z q
  let E1 := tiltedAverage m z q (fun i => (i:ℝ))
  let E2 := tiltedAverage m z q (fun i => (i:ℝ)^2)
  have hd : 0 < 1-r := sub_pos.mpr hr
  have h := tilted_root_moments m z q hz hq hr
  change (1-r)*E1 ≤ r ∧ (1-r)^2*E2 ≤ r*(1+r) ∧
    (1-r)*E2 ≤ (1+r)*E1 at h
  have h1 : E1 ≤ r/(1-r) := (le_div_iff₀ hd).2 (by linarith only [h.1])
  have h2 : E2 ≤ ((1+r)/(1-r))*E1 := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hd).2 (by linarith only [h.2.2])
  have hE1 : 0 ≤ E1 :=
    tiltedAverage_nonneg m z q hz.le hq _ (fun _ => by positivity)
  have he : (fun i : ℕ => (a*(i:ℝ)-1)^2) =
      (fun i : ℕ => a^2*(i:ℝ)^2+(-2*a)*(i:ℝ)+1) := by
    funext i
    ring
  rw [he, tiltedAverage_linear m z q hz.le hq]
  change a^2*E2+(-2*a)*E1+1 ≤ centerCap r a
  unfold centerCap
  calc
    _ ≤ 1+(a^2*((1+r)/(1-r))-2*a)*E1 := by
      nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg a)]
    _ ≤ 1+max 0 (a^2*((1+r)/(1-r))-2*a)*E1 :=
      add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hE1) _
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_left h1 (le_max_left _ _)) _

/-- Cancellation of the changed root normalizer against the literal one.
No later conditional transition is modified. -/
theorem conditional_weighted_eq (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (f : ℕ → ℝ) :
    conditional m m 0 z (fun i => q^i*f i) =
      rootMass m z q * tiltedAverage m z q f := by
  have h0 := normalizer_pos m m 0 le_rfl z hz
  have h1 := tiltedNormalizer_pos m z q hz hq
  have he : weighted (excessWeight m m 0 z) (fun i => q^i*f i) (m+1) =
      weighted (tiltedWeight m z q) f (m+1) := by
    unfold weighted
    apply Finset.sum_congr rfl
    intro i _
    unfold tiltedWeight
    ring
  unfold conditional rootMass tiltedAverage
  simp only [Nat.sub_self, Nat.zero_add, Nat.sub_zero]
  rw [he]
  field_simp [h0.ne', h1.ne']

/-- This is an actual marginal under the root-only reweighting, not an
independent process or a changed tilt at all the deeper levels. -/
def tiltedMarginal : ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → ℝ
  | 0, m, z, q, f => tiltedAverage m z q f
  | i+1, m, z, q, f => tiltedAverage m z q (fun l =>
      pathExpect i (m/2) ((m-l)/2) 0 (z^2) f)

lemma tiltedMarginal_mono (i m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (f g : ℕ → ℝ) (h : ∀ l ≤ levelRow i m, f l ≤ g l) :
    tiltedMarginal i m z q f ≤ tiltedMarginal i m z q g := by
  cases i with
  | zero => exact tiltedAverage_mono m z q hz hq f g h
  | succ i =>
    simp only [tiltedMarginal]
    apply tiltedAverage_mono m z q hz hq
    intro l _
    exact path_mono i (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) f g h

lemma tiltedMarginal_linear (i m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (f g : ℕ → ℝ) (A B C : ℝ) :
    tiltedMarginal i m z q (fun l => A*f l+B*g l+C) =
      A*tiltedMarginal i m z q f+B*tiltedMarginal i m z q g+C := by
  cases i with
  | zero => exact tiltedAverage_linear m z q hz hq f g A B C
  | succ i =>
    simp only [tiltedMarginal]
    have he : (fun l => pathExpect i (m/2) ((m-l)/2) 0 (z^2)
        (fun t => A*f t+B*g t+C)) =
        (fun l => A*pathExpect i (m/2) ((m-l)/2) 0 (z^2) f+
          B*pathExpect i (m/2) ((m-l)/2) 0 (z^2) g+C) := by
      funext l
      exact path_linear i (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) f g A B C
    rw [he, tiltedAverage_linear m z q hz hq]

lemma tiltedMarginal_const (i m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (C : ℝ) : tiltedMarginal i m z q (fun _ => C) = C := by
  simpa only [zero_mul, zero_add] using
    tiltedMarginal_linear i m z q hz hq (fun _ => 0) (fun _ => 0) 0 0 C

lemma tiltedMarginal_scale (i m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q)
    (C : ℝ) (f : ℕ → ℝ) :
    tiltedMarginal i m z q (fun l => C*f l) = C*tiltedMarginal i m z q f := by
  simpa only [zero_mul, add_zero] using
    tiltedMarginal_linear i m z q hz hq f f C 0 0

lemma tiltedMarginal_append (i m : ℕ) (z q : ℝ) (f : ℕ → ℝ) :
    tiltedMarginal (i+1) m z q f = tiltedMarginal i m z q
      (fun l => conditional (levelRow i m/2) ((levelRow i m-l)/2) 0
        ((levelTilt i z)^2) f) := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [tiltedMarginal]
    apply congrArg (tiltedAverage m z q)
    funext l
    exact path_append i (m/2) ((m-l)/2) 0 (z^2) f

/-- Transport any marginal test to the actual weighted joint law. -/
theorem actual_weighted_marginal (d i m : ℕ) (hi : i < d+1) (z q : ℝ)
    (hz : 0 ≤ z) (hq : 1 ≤ q) (f : ℕ → ℝ) :
    jointExpect (d+1) m m 0 z (fun l => q^(l 0)*f (l i)) =
      rootMass m z q * tiltedMarginal i m z q f := by
  cases i with
  | zero =>
    simp only [jointExpect, consLag, tiltedMarginal]
    have he : (fun l => jointExpect d (m/2) ((m-l)/2) 0 (z^2)
        (fun _ => q^l*f l)) = (fun l => q^l*f l) := by
      funext l
      exact joint_const d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) _
    rw [he, conditional_weighted_eq m z q hz hq]
  | succ i =>
    simp only [jointExpect, consLag, tiltedMarginal]
    have he : (fun l => jointExpect d (m/2) ((m-l)/2) 0 (z^2)
        (fun t => q^l*f (t i))) =
        (fun l => q^l*pathExpect i (m/2) ((m-l)/2) 0 (z^2) f) := by
      funext l
      rw [joint_scale d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z),
        joint_marginal d i (m/2) ((m-l)/2) 0 (by omega) (by omega) (z^2)
          (sq_nonneg z) f]
    rw [he, conditional_weighted_eq m z q hz hq]

theorem actual_root_mass (d m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 1 ≤ q) :
    jointExpect (d+1) m m 0 z (fun l => q^(l 0)) = rootMass m z q := by
  simpa only [mul_one, tiltedMarginal_const 0 m z q hz hq 1] using
    actual_weighted_marginal d 0 m (by omega) z q hz hq (fun _ => 1)

/-- The original child moment theorem applies unchanged after the
root-only change of measure, because the transition given its parent
has not changed. -/
theorem tilted_child_payment (i m : ℕ) (z q A B : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hq : 1 ≤ q)
    (hr : SmallTilt.prob ((levelTilt i z)^2) ≤ 2*A*SmallTilt.prob (levelTilt i z))
    (hb : SmallTilt.prob ((levelTilt i z)^2) ≤ 2*B) :
    tiltedMarginal (i+1) m z q (fun l => SmallTilt.prob (levelTilt (i+1) z)*(l:ℝ)) ≤
      A*tiltedMarginal i m z q (fun l => SmallTilt.prob (levelTilt i z)*(l:ℝ))+B+1/2 ∧
    tiltedMarginal (i+1) m z q (fun l => (SmallTilt.prob (levelTilt (i+1) z)*(l:ℝ))^2) ≤
      A^2*tiltedMarginal i m z q (fun l => (SmallTilt.prob (levelTilt i z)*(l:ℝ))^2)+
      (2*A*B+A)*tiltedMarginal i m z q (fun l => SmallTilt.prob (levelTilt i z)*(l:ℝ))+
      B^2+B+3/4 := by
  have ht := AllTiltDisplacement.tilt_all i z hz hz1
  simp only [SmallTilt.tilt_succ]
  constructor
  · rw [tiltedMarginal_append]
    have h := tiltedMarginal_mono i m z q hz.le hq
      (fun l => conditional (levelRow i m/2) ((levelRow i m-l)/2) 0
        ((levelTilt i z)^2) (fun j => SmallTilt.prob ((levelTilt i z)^2)*(j:ℝ)))
      (fun l => 0*(SmallTilt.prob (levelTilt i z)*(l:ℝ))^2+
        A*(SmallTilt.prob (levelTilt i z)*(l:ℝ))+(B+1/2)) (by
        intro l hl
        have hh := (AllTiltDisplacement.child_payment (levelRow i m) l hl _ A B
          ht.1 ht.2 hr hb).1
        linarith only [hh])
    rw [tiltedMarginal_linear i m z q hz.le hq] at h
    linarith only [h]
  · rw [tiltedMarginal_append]
    have h := tiltedMarginal_mono i m z q hz.le hq
      (fun l => conditional (levelRow i m/2) ((levelRow i m-l)/2) 0
        ((levelTilt i z)^2) (fun j => (SmallTilt.prob ((levelTilt i z)^2)*(j:ℝ))^2))
      (fun l => A^2*(SmallTilt.prob (levelTilt i z)*(l:ℝ))^2+
        (2*A*B+A)*(SmallTilt.prob (levelTilt i z)*(l:ℝ))+(B^2+B+3/4)) (by
        intro l hl
        have hh := (AllTiltDisplacement.child_payment (levelRow i m) l hl _ A B
          ht.1 ht.2 hr hb).2
        linarith only [hh])
    rw [tiltedMarginal_linear i m z q hz.le hq] at h
    linarith only [h]

def contraction (z : ℝ) (i : ℕ) : ℝ :=
  SmallTilt.prob ((levelTilt i z)^2)/(2*SmallTilt.prob (levelTilt i z))

def offset (z : ℝ) (i : ℕ) : ℝ :=
  SmallTilt.prob ((levelTilt i z)^2)/2

def firstCap (z q : ℝ) : ℕ → ℝ
  | 0 => SmallTilt.prob z*tiltedRatio z q/(1-tiltedRatio z q)
  | i+1 => contraction z i*firstCap z q i+offset z i+1/2

def secondCap (z q : ℝ) : ℕ → ℝ
  | 0 => (SmallTilt.prob z)^2*tiltedRatio z q*(1+tiltedRatio z q)/(1-tiltedRatio z q)^2
  | i+1 => (contraction z i)^2*secondCap z q i+
      (2*contraction z i*offset z i+contraction z i)*firstCap z q i+
      (offset z i)^2+offset z i+3/4

/-- Explicit finite recurrences for the root-weighted first and second
moments, with no supplied marginal moment premise and no upper depth. -/
theorem tilted_all_depth_moments (i m : ℕ) (z q : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hq : 1 ≤ q) (hr : tiltedRatio z q < 1) :
    tiltedMarginal i m z q (fun l => SmallTilt.prob (levelTilt i z)*(l:ℝ)) ≤ firstCap z q i ∧
    tiltedMarginal i m z q (fun l => (SmallTilt.prob (levelTilt i z)*(l:ℝ))^2) ≤
      secondCap z q i := by
  induction i with
  | zero =>
    let p := SmallTilt.prob z
    let r := tiltedRatio z q
    have hd : 0 < 1-r := sub_pos.mpr hr
    have hp : 0 ≤ p := SmallTilt.prob_nonneg z hz.le
    have h := tilted_root_moments m z q hz hq hr
    dsimp only [levelTilt, firstCap, secondCap]
    constructor
    · rw [tiltedMarginal_scale 0 m z q hz.le hq]
      have h1 : tiltedAverage m z q (fun l => (l:ℝ)) ≤ r/(1-r) := by
        apply (le_div_iff₀ hd).2
        linarith only [h.1]
      change p*tiltedAverage m z q (fun l => (l:ℝ)) ≤ p*r/(1-r)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1 hp
    · simp only [mul_pow]
      rw [tiltedMarginal_scale 0 m z q hz.le hq]
      have h2 : tiltedAverage m z q (fun l => (l:ℝ)^2) ≤ r*(1+r)/(1-r)^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hd)).2
        linarith only [h.2.1]
      change p^2*tiltedAverage m z q (fun l => (l:ℝ)^2) ≤ p^2*r*(1+r)/(1-r)^2
      calc
        _ ≤ p^2*(r*(1+r)/(1-r)^2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg p)
        _ = _ := by ring
  | succ i ih =>
    let A := contraction z i
    let B := offset z i
    have hp := SmallTilt.prob_pos (levelTilt i z) (AllTiltDisplacement.tilt_all i z hz hz1).1
    have hpc := SmallTilt.prob_nonneg ((levelTilt i z)^2) (sq_nonneg _)
    have hA : 0 ≤ A := div_nonneg hpc (by positivity)
    have hB : 0 ≤ B := div_nonneg hpc (by norm_num)
    have hAe : SmallTilt.prob ((levelTilt i z)^2) = 2*A*SmallTilt.prob (levelTilt i z) := by
      dsimp [A, contraction]
      field_simp [hp.ne']
    have hBe : SmallTilt.prob ((levelTilt i z)^2) ≤ 2*B := by dsimp [B, offset]; linarith
    have h := tilted_child_payment i m z q A B hz hz1 hq hAe.le hBe
    have h1 := mul_le_mul_of_nonneg_left ih.1 hA
    have h2 := mul_le_mul_of_nonneg_left ih.2 (sq_nonneg A)
    have h3 := mul_le_mul_of_nonneg_left ih.1
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hA) hB) hA)
    change _ ≤ A*firstCap z q i+B+1/2 ∧
      _ ≤ A^2*secondCap z q i+(2*A*B+A)*firstCap z q i+B^2+B+3/4
    constructor <;> linarith only [h.1, h.2, h1, h2, h3]

/-- For the literal angular tilt q=exp(2c), the shifted geometric ratio
remains separated from one by a fixed multiple of the actual variance. -/
theorem angular_ratio (z theta : ℝ) (hz : 0 < z) (ht0 : 0 ≤ theta)
    (ht1 : theta ≤ 1/2) :
    1 ≤ Real.exp (2*rootCost z theta) ∧
      tiltedRatio z (Real.exp (2*rootCost z theta)) ≤
        1-(7/4)*variance (probability z) := by
  let c := rootCost z theta
  let v := variance (probability z)
  have hv : 0 < v := by
    dsimp [v]
    unfold variance probability
    have h : 0 < 1+z := by positivity
    have he : 1-z/(1+z) = 1/(1+z) := by field_simp [h.ne']; ring
    rw [he]
    positivity
  have hv4 : v ≤ 1/4 := variance_quarter' _
  have hc : 0 ≤ c := rootCost_nonneg z theta hz.le
  have hth : theta^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht1)
      (show 0 ≤ (1/2:ℝ)+theta by linarith)]
  have hcos : 1-Real.cos theta ≤ 1/8 := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := theta), hth]
  have hce : c = v*(1-Real.cos theta) := by
    simp [c,v,rootCost,RetainedFourier.AllPathReserve.angular]
  have hsmall : 2*c ≤ v/4 := by
    rw [hce]
    linarith only [mul_le_mul_of_nonneg_left hcos hv.le]
  have hr : rho z = 1-2*v := by
    rw [AggregateLoss.rho_prob z hz]
    change 1-2*probability z*(1-probability z) = 1-2*(probability z*(1-probability z))
    ring
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2*c)))
    (Real.exp_pos (2*c)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hp
  have he : (1-2*c)*Real.exp (2*c) ≤ 1 := by linarith only [hp]
  have hcoef : rho z ≤ (1-(7/4)*v)*(1-2*c) := by
    rw [hr]
    nlinarith only [hsmall, mul_nonneg hc hv.le]
  constructor
  · simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (show 0 ≤ 2*c by linarith)
  · change rho z*Real.exp (2*c) ≤ 1-(7/4)*v
    calc
      _ ≤ ((1-(7/4)*v)*(1-2*c))*Real.exp (2*c) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      _ = (1-(7/4)*v)*((1-2*c)*Real.exp (2*c)) := by ring
      _ ≤ (1-(7/4)*v)*1 := mul_le_mul_of_nonneg_left he (by linarith)
      _ = _ := mul_one _

#print axioms tilted_center_square
#print axioms actual_weighted_marginal
#print axioms tilted_all_depth_moments
#print axioms angular_ratio

end
end Swarm.BBFM7.RootTiltedQuadratic
