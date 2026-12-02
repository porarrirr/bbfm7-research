import Swarm.Contributions.BBFM7ReferenceVariance128
import Swarm.Contributions.BBFM7ActualSignedArc128

/-! Sharpened small-tilt reference variance lower bound, deterministic
three-fifths variance reserve, supporting plane on a >= 3/5, and
tightened normalized Taylor moment bounds on the literal q=0 path list. -/

open Finset MeasureTheory Set
open scoped BigOperators

namespace Swarm.BBFM7.OuterReferenceMoments

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.SourceTaylor
open ReferenceVariance ExactShiftedGaussian ActualGaussianIntegral
open ActualSignedArc128

noncomputable section
set_option maxHeartbeats 2000000

private lemma D_eq_two_pow (i : ℕ) : D i = (2 : ℝ) ^ i := by
  unfold D stride; push_cast; rfl

private lemma hasDerivAt_sinh' (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun y => (Real.exp y - Real.exp (-y)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  convert h1 using 1
  · funext y; exact Real.sinh_eq y
  · rw [Real.cosh_eq]; ring

private lemma hasDerivAt_cosh' (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun y => (Real.exp y + Real.exp (-y)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  convert h1 using 1
  · funext y; exact Real.cosh_eq y
  · rw [Real.sinh_eq]; ring

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith only [h]

private lemma one_le_cosh' (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  have h1 : 2 * Real.exp x ≤ Real.exp x ^ 2 + 1 := by nlinarith only [hsq]
  have h2 : 2 ≤ Real.exp x + (Real.exp x)⁻¹ := by
    apply le_of_mul_le_mul_right _ hpos
    have hR : (Real.exp x + (Real.exp x)⁻¹) * Real.exp x = Real.exp x ^ 2 + 1 := by
      field_simp [hpos.ne']
    rw [hR]; exact h1
  linarith only [h2]

lemma probability_exp_neg (t : ℝ) : probability (Real.exp (-t)) = p t := by
  unfold probability p
  have h1 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hpos1 : 0 < 1 + Real.exp (-t) := by positivity
  have hpos2 : 0 < 1 + Real.exp t := by positivity
  rw [div_eq_div_iff hpos1.ne' hpos2.ne']
  nlinarith only [h1]

lemma variance_probability_exp_neg (t : ℝ) :
    variance (probability (Real.exp (-t))) = v t := by
  rw [probability_exp_neg]
  rfl

lemma levelTilt_exp_neg (i : ℕ) (lam : ℝ) :
    levelTilt i (Real.exp (-lam)) = Real.exp (-(lam * D i)) := by
  induction i generalizing lam with
  | zero =>
    simp [levelTilt, D_eq_two_pow]
  | succ i ih =>
    change levelTilt i ((Real.exp (-lam)) ^ 2) = Real.exp (-(lam * D (i + 1)))
    have hsq : (Real.exp (-lam)) ^ 2 = Real.exp (-(2 * lam)) := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    rw [hsq, ih (2 * lam)]
    congr 1
    rw [D_eq_two_pow, D_eq_two_pow, pow_succ]
    ring

lemma refVariance_eq_Vsum (d m : ℕ) (lam : ℝ) :
    refVariance d m (Real.exp (-lam)) = Vsum m lam d := by
  unfold refVariance Vsum term
  apply Finset.sum_congr rfl
  intro i _
  rw [levelRow_div, levelTilt_exp_neg, variance_probability_exp_neg, D_eq_two_pow]
  unfold stride
  ring

theorem refVariance_eq_V (m : ℕ) (lam : ℝ) :
    refVariance (Nat.log 2 m + 1) m (Real.exp (-lam)) = V m lam :=
  refVariance_eq_Vsum (Nat.log 2 m + 1) m lam

/-- Algebraic cosh/sinh helper for the sharpened logistic telescope. -/
private lemma telescope_cosh_ineq (t : ℝ) (ht : 0 ≤ t) :
    10 * Real.sinh (2 * t) ≤
      t * (6 * Real.cosh (2 * t) + 4 * Real.cosh t + 10) := by
  let f : ℝ → ℝ := fun x =>
    x * (6 * Real.cosh (2 * x) + 4 * Real.cosh x + 10) - 10 * Real.sinh (2 * x)
  let f1 : ℝ → ℝ := fun x =>
    10 + 4 * Real.cosh x - 14 * Real.cosh (2 * x) +
      x * (12 * Real.sinh (2 * x) + 4 * Real.sinh x)
  let f2 : ℝ → ℝ := fun x =>
    8 * Real.sinh x - 16 * Real.sinh (2 * x) +
      x * (24 * Real.cosh (2 * x) + 4 * Real.cosh x)
  let f3 : ℝ → ℝ := fun x =>
    12 * Real.cosh x - 8 * Real.cosh (2 * x) +
      x * (48 * Real.sinh (2 * x) + 4 * Real.sinh x)
  let f4 : ℝ → ℝ := fun x =>
    16 * Real.sinh x + 32 * Real.sinh (2 * x) +
      x * (96 * Real.cosh (2 * x) + 4 * Real.cosh x)
  have hf3_deriv : ∀ x, HasDerivAt f3 (f4 x) x := by
    intro x
    have hc1 := hasDerivAt_cosh' x
    have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    have hs1 := hasDerivAt_sinh' x
    have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    have hA : HasDerivAt (fun y => 12 * Real.cosh y - 8 * Real.cosh (2 * y))
        (12 * Real.sinh x - 8 * (Real.sinh (2 * x) * (2 * 1))) x :=
      (hc1.const_mul 12).sub (hc2.const_mul 8)
    have hB : HasDerivAt (fun y => y * (48 * Real.sinh (2 * y) + 4 * Real.sinh y))
        (1 * (48 * Real.sinh (2 * x) + 4 * Real.sinh x) +
          x * (48 * (Real.cosh (2 * x) * (2 * 1)) + 4 * Real.cosh x)) x :=
      (hasDerivAt_id x).mul ((hs2.const_mul 48).add (hs1.const_mul 4))
    exact (hA.add hB).congr_deriv (by dsimp [f4]; ring)
  have hf2_deriv : ∀ x, HasDerivAt f2 (f3 x) x := by
    intro x
    have hc1 := hasDerivAt_cosh' x
    have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    have hs1 := hasDerivAt_sinh' x
    have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    have hA : HasDerivAt (fun y => 8 * Real.sinh y - 16 * Real.sinh (2 * y))
        (8 * Real.cosh x - 16 * (Real.cosh (2 * x) * (2 * 1))) x :=
      (hs1.const_mul 8).sub (hs2.const_mul 16)
    have hB : HasDerivAt (fun y => y * (24 * Real.cosh (2 * y) + 4 * Real.cosh y))
        (1 * (24 * Real.cosh (2 * x) + 4 * Real.cosh x) +
          x * (24 * (Real.sinh (2 * x) * (2 * 1)) + 4 * Real.sinh x)) x :=
      (hasDerivAt_id x).mul ((hc2.const_mul 24).add (hc1.const_mul 4))
    exact (hA.add hB).congr_deriv (by dsimp [f3]; ring)
  have hf1_deriv : ∀ x, HasDerivAt f1 (f2 x) x := by
    intro x
    have hc1 := hasDerivAt_cosh' x
    have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    have hs1 := hasDerivAt_sinh' x
    have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    have hA : HasDerivAt (fun y => 10 + 4 * Real.cosh y - 14 * Real.cosh (2 * y))
        (0 + 4 * Real.sinh x - 14 * (Real.sinh (2 * x) * (2 * 1))) x :=
      ((hasDerivAt_const x (10 : ℝ)).add (hc1.const_mul 4)).sub (hc2.const_mul 14)
    have hB : HasDerivAt (fun y => y * (12 * Real.sinh (2 * y) + 4 * Real.sinh y))
        (1 * (12 * Real.sinh (2 * x) + 4 * Real.sinh x) +
          x * (12 * (Real.cosh (2 * x) * (2 * 1)) + 4 * Real.cosh x)) x :=
      (hasDerivAt_id x).mul ((hs2.const_mul 12).add (hs1.const_mul 4))
    exact (hA.add hB).congr_deriv (by dsimp [f2]; ring)
  have hf_deriv : ∀ x, HasDerivAt f (f1 x) x := by
    intro x
    have hc1 := hasDerivAt_cosh' x
    have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    have hA : HasDerivAt (fun y => y * (6 * Real.cosh (2 * y) + 4 * Real.cosh y + 10))
        (1 * (6 * Real.cosh (2 * x) + 4 * Real.cosh x + 10) +
          x * (6 * (Real.sinh (2 * x) * (2 * 1)) + 4 * Real.sinh x + 0)) x :=
      (hasDerivAt_id x).mul (((hc2.const_mul 6).add (hc1.const_mul 4)).add (hasDerivAt_const x 10))
    exact (hA.sub (hs2.const_mul 10)).congr_deriv (by dsimp [f1]; ring)
  have hf4_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f4 x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hs1 : 0 ≤ Real.sinh x := sinh_nonneg_of_nonneg hx0
    have hs2 : 0 ≤ Real.sinh (2 * x) := sinh_nonneg_of_nonneg (by linarith)
    have hc1 : 0 < Real.cosh x := Real.cosh_pos x
    have hc2 : 0 < Real.cosh (2 * x) := Real.cosh_pos (2 * x)
    dsimp [f4]
    positivity
  have hf3_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f3 x := by
    have hm : MonotoneOn f3 (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf3_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf3_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hf3_deriv x).deriv]; exact hf4_nn x (interior_subset hx))
    intro x hx
    have h0 : 0 ≤ f3 0 := by simp [f3]; norm_num
    exact h0.trans (hm (Set.mem_Ici.mpr (le_refl 0)) hx hx)
  have hf2_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f2 x := by
    have hm : MonotoneOn f2 (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf2_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf2_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hf2_deriv x).deriv]; exact hf3_nn x (interior_subset hx))
    intro x hx
    have h0 : 0 ≤ f2 0 := by simp [f2]
    exact h0.trans (hm (Set.mem_Ici.mpr (le_refl 0)) hx hx)
  have hf1_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f1 x := by
    have hm : MonotoneOn f1 (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf1_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf1_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hf1_deriv x).deriv]; exact hf2_nn x (interior_subset hx))
    intro x hx
    have h0 : 0 ≤ f1 0 := by simp [f1]; norm_num
    exact h0.trans (hm (Set.mem_Ici.mpr (le_refl 0)) hx hx)
  have hf_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f x := by
    have hm : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hf_deriv x).deriv]; exact hf1_nn x (interior_subset hx))
    intro x hx
    have h0 : 0 ≤ f 0 := by simp [f]
    exact h0.trans (hm (Set.mem_Ici.mpr (le_refl 0)) hx hx)
  have hft := hf_nn t ht
  dsimp [f] at hft
  linarith only [hft]

/-- Sharpened doubling telescope H(t) = (5/2) p(t) + (1/2) t v(t):
H(t) - H(2t) <= 2 t v(t) for all t >= 0. -/
def Hpot (t : ℝ) : ℝ := (5 / 2 : ℝ) * p t + (1 / 2 : ℝ) * t * v t

theorem Hpot_drop (t : ℝ) (ht : 0 ≤ t) :
    Hpot t - Hpot (2 * t) ≤ 2 * t * v t := by
  let E := Real.exp t
  have hE : 0 < E := Real.exp_pos t
  have hE2 : Real.exp (2 * t) = E ^ 2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hEn : Real.exp (-t) = E⁻¹ := Real.exp_neg t
  have hEn2 : Real.exp (-(2 * t)) = (E ^ 2)⁻¹ := by
    rw [Real.exp_neg, hE2]
  have hcs := telescope_cosh_ineq t ht
  rw [Real.sinh_eq, Real.cosh_eq, Real.cosh_eq, hE2, hEn2, hEn] at hcs
  have hmul : 5 * (E ^ 4 - 1) ≤ t * (3 * (1 + E ^ 2) ^ 2 + 2 * E * (1 + E) ^ 2) := by
    have hpos : 0 < 2 * E ^ 2 := by positivity
    have hcs' := mul_le_mul_of_nonneg_right hcs hpos.le
    have hL : 10 * ((E ^ 2 - (E ^ 2)⁻¹) / 2) * (2 * E ^ 2) = 10 * (E ^ 4 - 1) := by
      field_simp [hE.ne']
    have hR : t * (6 * ((E ^ 2 + (E ^ 2)⁻¹) / 2) + 4 * ((E + E⁻¹) / 2) + 10) * (2 * E ^ 2) =
        2 * (t * (3 * (1 + E ^ 2) ^ 2 + 2 * E * (1 + E) ^ 2)) := by
      field_simp [hE.ne']; ring
    rw [hL, hR] at hcs'
    linarith only [hcs']
  have h1 : 0 < 1 + E := by positivity
  have h2 : 0 < 1 + E ^ 2 := by positivity
  have hden : 0 < 2 * (1 + E) ^ 2 * (1 + E ^ 2) ^ 2 := by positivity
  have hdiff : (2 * t * v t - (Hpot t - Hpot (2 * t))) * (2 * (1 + E) ^ 2 * (1 + E ^ 2) ^ 2) =
      E * (t * (3 * (1 + E ^ 2) ^ 2 + 2 * E * (1 + E) ^ 2) - 5 * (E ^ 4 - 1)) := by
    unfold Hpot v p
    rw [hE2]
    change (2 * t * (1 / (1 + E) * (1 - 1 / (1 + E))) -
      ((5 / 2) * (1 / (1 + E)) + (1 / 2) * t * (1 / (1 + E) * (1 - 1 / (1 + E))) -
        ((5 / 2) * (1 / (1 + E ^ 2)) + (1 / 2) * (2 * t) * (1 / (1 + E ^ 2) * (1 - 1 / (1 + E ^ 2)))))) *
      (2 * (1 + E) ^ 2 * (1 + E ^ 2) ^ 2) = _
    field_simp [h1.ne', h2.ne']
    ring
  have hnn : 0 ≤ (2 * t * v t - (Hpot t - Hpot (2 * t))) * (2 * (1 + E) ^ 2 * (1 + E ^ 2) ^ 2) := by
    rw [hdiff]
    exact mul_nonneg hE.le (sub_nonneg.mpr hmul)
  have hres : 0 ≤ 2 * t * v t - (Hpot t - Hpot (2 * t)) :=
    nonneg_of_mul_nonneg_left hnn hden
  linarith only [hres]

private lemma Hpot_antitone : AntitoneOn Hpot (Ici 0) := by
  have hp_deriv : ∀ x, HasDerivAt p (-v x) x := by
    intro x
    have h1 : HasDerivAt (fun y => 1 + Real.exp y) (0 + Real.exp x) x :=
      (hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)
    have hne : 1 + Real.exp x ≠ 0 := by positivity
    have h2 : HasDerivAt (fun y => (1 + Real.exp y)⁻¹) (-(0 + Real.exp x) / (1 + Real.exp x) ^ 2) x :=
      h1.inv hne
    convert h2 using 1
    · funext y; unfold p; rw [one_div]
    · unfold v p; field_simp [hne]; ring
  have hv_deriv : ∀ x, HasDerivAt v (-(v x) * (1 - 2 * p x)) x := by
    intro x
    have h1 := hp_deriv x
    have h2 : HasDerivAt (fun y => 1 - p y) (0 - (-v x)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub h1
    have h3 : HasDerivAt (fun y => p y * (1 - p y))
        ((-v x) * (1 - p x) + p x * (0 - (-v x))) x := h1.mul h2
    have h4 : HasDerivAt (fun y => p y * (1 - p y)) (-(v x) * (1 - 2 * p x)) x := by
      convert h3 using 1; ring
    exact h4
  have hH_deriv : ∀ x, HasDerivAt Hpot
      (-2 * v x - (1 / 2) * x * v x * (1 - 2 * p x)) x := by
    intro x
    have hA : HasDerivAt (fun y => (5 / 2 : ℝ) * p y) ((5 / 2 : ℝ) * (-v x)) x :=
      (hp_deriv x).const_mul (5 / 2 : ℝ)
    have hB : HasDerivAt (fun y => (1 / 2 : ℝ) * y * v y)
        (((1 / 2 : ℝ) * 1) * v x + ((1 / 2 : ℝ) * x) * (-(v x) * (1 - 2 * p x))) x :=
      ((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).mul (hv_deriv x)
    have hAB := hA.add hB
    change HasDerivAt (fun y => (5 / 2 : ℝ) * p y + (1 / 2 : ℝ) * y * v y) _ x
    exact hAB.congr_deriv (by ring)
  exact antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ => (hH_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (hH_deriv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hH_deriv x).deriv]
      have hx0 : 0 ≤ x := interior_subset hx
      have hv0 : 0 ≤ v x := v_nonneg x hx0
      have hp12 : p x ≤ 1 / 2 := by
        unfold p
        have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
        linarith only [h1]
      have hterm : 0 ≤ (1 / 2 : ℝ) * x * v x * (1 - 2 * p x) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0) hv0) (by linarith only [hp12])
      linarith only [hv0, hterm])

private lemma capacity_lower_outer (m i : ℕ) :
    (m : ℝ) - D i ≤ ((m / stride i : ℕ) : ℝ) * D i := by
  have hw : 0 < stride i := by unfold stride; positivity
  have he : (m / stride i) * stride i + m % stride i = m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m (stride i)
  have hmod := Nat.mod_lt m hw
  have he' : ((m / stride i : ℕ) : ℝ) * D i + ((m % stride i : ℕ) : ℝ) = (m : ℝ) := by
    unfold D; exact_mod_cast he
  have hmod' : ((m % stride i : ℕ) : ℝ) < D i := by
    unfold D; exact_mod_cast hmod
  linarith only [he', hmod']

theorem floor_Hpot_reference (m d : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    (m : ℝ) * l * (Hpot l - Hpot (l * D d)) -
      2 * ∑ i ∈ range d, scaled 2 l i ≤ l ^ 2 * Vsum m l d := by
  have hterm : ∀ i ∈ range d,
      (m : ℝ) * l * (Hpot (l * D i) - Hpot (l * D (i + 1))) -
        2 * scaled 2 l i ≤ l ^ 2 * term m l i := by
    intro i _
    let t := l * D i
    have ht : 0 ≤ t := mul_nonneg hl (D_pos i).le
    have hD : l * D (i + 1) = 2 * t := by
      dsimp [t]; rw [D_eq_two_pow, D_eq_two_pow, pow_succ]; ring
    rw [hD]
    have hdrop := mul_le_mul_of_nonneg_left (Hpot_drop t ht)
      (show 0 ≤ (m : ℝ) * l by positivity)
    have hcap := mul_le_mul_of_nonneg_right (capacity_lower_outer m i)
      (show 0 ≤ 2 * l * t * v t by exact mul_nonneg (by positivity) (v_nonneg t ht))
    have he := mul_le_mul_of_nonneg_left (v_le_decay t)
      (show 0 ≤ 2 * t ^ 2 by positivity)
    have hscale : scaled 2 l i = t ^ 2 * Real.exp (-t) := by
      unfold scaled; dsimp [t]; rw [D_eq_two_pow]
    have hterm_eq : l ^ 2 * term m l i =
        (((m / stride i : ℕ) : ℝ) * D i) * (2 * l * t * v t) := by
      unfold term; dsimp [t]; ring
    have h1 : ((m : ℝ) - D i) * (2 * l * t * v t) =
        (m : ℝ) * l * (2 * t * v t) - 2 * t ^ 2 * v t := by
      dsimp [t]; ring
    rw [hterm_eq, hscale]
    linarith only [hdrop, hcap, he, h1]
  have hsum := Finset.sum_le_sum hterm
  have htele : ∀ n, ∑ i ∈ range n, (Hpot (l * D i) - Hpot (l * D (i + 1))) =
      Hpot l - Hpot (l * D n) := by
    intro n
    induction n with
    | zero => simp [D_eq_two_pow]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htele d,
    ← Finset.mul_sum] at hsum
  exact hsum

/-- For 0 < lam <= 1/8 and N = m*lam >= 128, the literal reference variance
satisfies V m lam >= (23/20) * m / lam. -/
theorem variance_small_lower_eighth (m : ℕ) (l : ℝ)
    (hl : 0 < l) (hl8 : l ≤ 1 / 8) (hn : 128 ≤ (m : ℝ) * l) :
    (23 / 20 : ℝ) * (m : ℝ) / l ≤ V m l := by
  let d := Nat.log 2 m + 1
  have hmlt : m < 2 ^ d := Nat.lt_pow_succ_log_self (by norm_num) m
  have hmd : (m : ℝ) ≤ D d := by rw [D_eq_two_pow]; exact_mod_cast hmlt.le
  have hld : (128 : ℝ) ≤ l * D d := by
    have h1 := mul_le_mul_of_nonneg_left hmd hl.le
    linarith only [hn, h1]
  have hexp8 : Real.exp (1 / 8 : ℝ) ≤ 17 / 15 := by
    have h := (Real.exp_lt_two_add_div_two_sub (x := (1 / 8 : ℝ))
      (by norm_num) (by norm_num)).le
    linarith only [h]
  have hp8 : (15 / 32 : ℝ) ≤ p (1 / 8) := by
    unfold p
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    linarith only [hexp8]
  have hp8_hi : p (1 / 8) ≤ 1 / 2 := by
    unfold p
    have h1 : (1 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := Real.one_le_exp (by norm_num)
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    linarith only [h1]
  have hv8 : (15 / 64 : ℝ) ≤ v (1 / 8) := by
    unfold v
    nlinarith only [hp8, hp8_hi]
  have hH8 : (1215 / 1024 : ℝ) ≤ Hpot (1 / 8) := by
    unfold Hpot
    linarith only [hp8, hv8]
  have hHl : (1215 / 1024 : ℝ) ≤ Hpot l :=
    hH8.trans (Hpot_antitone hl.le (by norm_num) hl8)
  have hexpd : (1024 : ℝ) ≤ Real.exp (l * D d) := by
    have h1 := Real.add_one_le_exp ((l * D d) / 4)
    have h2 : (33 : ℝ) ≤ Real.exp ((l * D d) / 4) := by linarith only [h1, hld]
    have hpow : Real.exp (l * D d) = (Real.exp ((l * D d) / 4)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    have h3 : (33 : ℝ) ^ 4 ≤ (Real.exp ((l * D d) / 4)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h2 4
    linarith only [h3]
  have hpd : p (l * D d) ≤ 1 / 1024 := by
    unfold p
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    linarith only [hexpd]
  have htvd : (l * D d) * v (l * D d) ≤ 1 / 1024 := by
    have hdecay := v_le_decay (l * D d)
    have ht0 : 0 ≤ l * D d := by linarith only [hld]
    have hmul := mul_le_mul_of_nonneg_left hdecay ht0
    have hq := Real.add_one_le_exp ((l * D d) / 4)
    have hq4 : ((l * D d) / 4) ^ 4 ≤ (Real.exp ((l * D d) / 4)) ^ 4 :=
      pow_le_pow_left₀ (by linarith only [ht0]) (by linarith only [hq]) 4
    have heq : (Real.exp ((l * D d) / 4)) ^ 4 = Real.exp (l * D d) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq] at hq4
    have h3 : 1024 * (l * D d) ≤ Real.exp (l * D d) := by
      have hpow : (128 : ℝ) ^ 3 ≤ (l * D d) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hld 3
      have h' := mul_le_mul_of_nonneg_right hpow ht0
      have hdiv4 : ((l * D d) / 4) ^ 4 = (l * D d) ^ 3 * (l * D d) / 256 := by ring
      have hpoly : 1024 * (l * D d) ≤ ((l * D d) / 4) ^ 4 := by
        rw [hdiv4]
        have hc : (1024 : ℝ) * 256 ≤ 128 ^ 3 := by norm_num
        nlinarith only [h', hc, ht0]
      linarith only [hpoly, hq4]
    rw [Real.exp_neg] at hmul
    have hexp_pos : 0 < Real.exp (l * D d) := Real.exp_pos _
    have hdiv : l * D d * (Real.exp (l * D d))⁻¹ ≤ 1 / 1024 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hexp_pos (by norm_num)]
      linarith only [h3]
    linarith only [hmul, hdiv]
  have hHd : Hpot (l * D d) ≤ 3 / 1024 := by
    unfold Hpot
    linarith only [hpd, htvd]
  have hgap : (1212 / 1024 : ℝ) ≤ Hpot l - Hpot (l * D d) := by
    linarith only [hHl, hHd]
  have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (m : ℝ) * l by positivity)
  have hs := floor_Hpot_reference m d l hl.le
  have hsum := sum_scaled_two l hl.le d
  have hb : (m : ℝ) * l * (1212 / 1024 : ℝ) - 2 * (50 / 27 : ℝ) ≤ l ^ 2 * V m l := by
    change _ ≤ l ^ 2 * Vsum m l d
    linarith only [hs, hgap', hsum]
  have hpay := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ (1212 / 1024 : ℝ) - 23 / 20 by norm_num)
  have hnum : (100 / 27 : ℝ) ≤ 128 * ((1212 / 1024 : ℝ) - 23 / 20) := by norm_num
  have hfinal : (23 / 20 : ℝ) * ((m : ℝ) * l) ≤ l ^ 2 * V m l := by
    nlinarith only [hb, hpay, hnum]
  rw [div_le_iff₀ hl]
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [hfinal]

/-- Elementary lower bound cosh t >= 1 + t^2/2 + t^4/24 for all t >= 0. -/
private lemma cosh_ge_quartic (t : ℝ) (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 + t ^ 4 / 24 ≤ Real.cosh t := by
  let g0 : ℝ → ℝ := fun x => Real.cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 24
  let g1 : ℝ → ℝ := fun x => Real.sinh x - x - x ^ 3 / 6
  let g2 : ℝ → ℝ := fun x => Real.cosh x - 1 - x ^ 2 / 2
  let g3 : ℝ → ℝ := fun x => Real.sinh x - x
  let g4 : ℝ → ℝ := fun x => Real.cosh x - 1
  have hd3 : ∀ x, HasDerivAt g3 (g4 x) x := fun x =>
    (hasDerivAt_sinh' x).sub (hasDerivAt_id x)
  have hd2 : ∀ x, HasDerivAt g2 (g3 x) x := fun x => by
    have h1 := (hasDerivAt_cosh' x).sub (hasDerivAt_const x (1 : ℝ))
    have h2 : HasDerivAt (fun y => y ^ 2 / 2) (2 * x / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    exact (h1.sub h2).congr_deriv (by dsimp [g3]; ring)
  have hd1 : ∀ x, HasDerivAt g1 (g2 x) x := fun x => by
    have h1 := (hasDerivAt_sinh' x).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun y => y ^ 3 / 6) (3 * x ^ 2 / 6) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 6
    exact (h1.sub h2).congr_deriv (by dsimp [g2]; ring)
  have hd0 : ∀ x, HasDerivAt g0 (g1 x) x := fun x => by
    have h1 := ((hasDerivAt_cosh' x).sub (hasDerivAt_const x (1 : ℝ))).sub
      (by simpa using (hasDerivAt_pow 2 x).div_const 2 : HasDerivAt (fun y => y ^ 2 / 2) (2 * x / 2) x)
    have h2 : HasDerivAt (fun y => y ^ 4 / 24) (4 * x ^ 3 / 24) x := by
      simpa using (hasDerivAt_pow 4 x).div_const 24
    exact (h1.sub h2).congr_deriv (by dsimp [g1]; ring)
  have hg4 : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g4 x := fun x _ => by
    dsimp [g4]; linarith [one_le_cosh' x]
  have hg3 : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g3 x := by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd3 x).continuousAt.continuousWithinAt)
      (fun x _ => (hd3 x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd3 x).deriv]; exact hg4 x (interior_subset hx))
    intro x hx; exact (show 0 ≤ g3 0 by simp [g3]).trans (hm (Set.mem_Ici.mpr (le_refl 0)) hx hx)
  have hg2 : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g2 x := by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd2 x).continuousAt.continuousWithinAt)
      (fun x _ => (hd2 x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd2 x).deriv]; exact hg3 x (interior_subset hx))
    intro x hx; exact (show 0 ≤ g2 0 by simp [g2]).trans (hm (Set.mem_Ici.mpr (le_refl 0)) hx hx)
  have hg1 : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g1 x := by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
      (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd1 x).deriv]; exact hg2 x (interior_subset hx))
    intro x hx; exact (show 0 ≤ g1 0 by simp [g1]).trans (hm (Set.mem_Ici.mpr (le_refl 0)) hx hx)
  have hg0 : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g0 x := by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd0 x).continuousAt.continuousWithinAt)
      (fun x _ => (hd0 x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd0 x).deriv]; exact hg1 x (interior_subset hx))
    intro x hx; exact (show 0 ≤ g0 0 by simp [g0]).trans (hm (Set.mem_Ici.mpr (le_refl 0)) hx hx)
  have h := hg0 t ht
  dsimp [g0] at h
  linarith only [h]

theorem two_mul_t_v_le (t : ℝ) (ht : 0 ≤ t) : 2 * t * v t ≤ 23 / 50 := by
  let E := Real.exp t
  have hE : 0 < E := Real.exp_pos t
  have hcosh := cosh_ge_quartic t ht
  rw [Real.cosh_eq, Real.exp_neg] at hcosh
  have hEsum : 2 + t ^ 2 + t ^ 4 / 12 ≤ E + E⁻¹ := by linarith only [hcosh]
  have hsos : 100 * t ≤ 23 * (4 + t ^ 2 + t ^ 4 / 12) := by
    nlinarith only [sq_nonneg (t ^ 2 - 12 / 5), sq_nonneg (161 * t - 250)]
  have hineq : 100 * t ≤ 23 * (E + 2 + E⁻¹) := by linarith only [hEsum, hsos]
  have hmul : 100 * t * E ≤ 23 * (1 + E) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hineq hE.le
    have hR : 23 * (E + 2 + E⁻¹) * E = 23 * (1 + E) ^ 2 := by
      field_simp [hE.ne']; ring
    rw [hR] at h1
    exact h1
  have hveq : v t = E / (1 + E) ^ 2 := by
    unfold v p
    have h1 : 1 + E ≠ 0 := by positivity
    field_simp [h1]
    ring
  rw [hveq]
  have hden : 0 < (1 + E) ^ 2 := by positivity
  rw [mul_div_assoc', div_le_iff₀ hden]
  linarith only [hmul]

/-- Monotonicity of v(t) / v(2t): if 2*v(t) >= 4*v(2t) and t <= u,
then 2*v(u) >= 4*v(2u). -/
private lemma v_ratio_mono {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (h : 4 * v (2 * t) ≤ 2 * v t) : 4 * v (2 * u) ≤ 2 * v u := by
  have ratio_eq : ∀ x : ℝ, v x / v (2 * x) =
      (2 * Real.cosh (x / 2) - (Real.cosh (x / 2))⁻¹) ^ 2 := by
    intro x
    have hE : 0 < Real.exp (x / 2) := Real.exp_pos _
    have hEx : Real.exp x = (Real.exp (x / 2)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have hE2x : Real.exp (2 * x) = (Real.exp (x / 2)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hc : Real.cosh (x / 2) = (Real.exp (x / 2) + (Real.exp (x / 2))⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    have hv1 : v x = Real.exp x / (1 + Real.exp x) ^ 2 := by
      unfold v p; have : 1 + Real.exp x ≠ 0 := by positivity
      field_simp [this]; ring
    have hv2 : v (2 * x) = Real.exp (2 * x) / (1 + Real.exp (2 * x)) ^ 2 := by
      unfold v p; have : 1 + Real.exp (2 * x) ≠ 0 := by positivity
      field_simp [this]; ring
    rw [hv1, hv2, hEx, hE2x, hc]
    have h1 : 1 + (Real.exp (x / 2)) ^ 2 ≠ 0 := by positivity
    have h2 : 1 + (Real.exp (x / 2)) ^ 4 ≠ 0 := by positivity
    have h3 : Real.exp (x / 2) + (Real.exp (x / 2))⁻¹ ≠ 0 := by positivity
    field_simp [hE.ne', h1, h2, h3]
    ring
  have hv_pos : ∀ x : ℝ, 0 < v x := fun x => by
    unfold v p
    have h1 : 0 < 1 + Real.exp x := by positivity
    have h2 : 0 < Real.exp x := Real.exp_pos x
    have h3 : 1 - 1 / (1 + Real.exp x) = Real.exp x / (1 + Real.exp x) := by
      field_simp [h1.ne']; ring
    rw [h3]; positivity
  have hrt : 2 ≤ v t / v (2 * t) := by
    rw [le_div_iff₀ (hv_pos (2 * t))]
    linarith only [h]
  have hc_le : Real.cosh (t / 2) ≤ Real.cosh (u / 2) := by
    have hm : MonotoneOn Real.cosh (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hasDerivAt_cosh' x).continuousAt.continuousWithinAt)
        (fun x _ => (hasDerivAt_cosh' x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hasDerivAt_cosh' x).deriv]
          exact sinh_nonneg_of_nonneg (interior_subset hx))
    have ht2 : (0 : ℝ) ≤ t / 2 := by linarith only [ht]
    have hu2 : (0 : ℝ) ≤ u / 2 := by linarith only [ht, htu]
    exact hm ht2 hu2 (by linarith only [htu])
  have hc_pos_t : 0 < Real.cosh (t / 2) := Real.cosh_pos _
  have h1_le_ct : 1 ≤ Real.cosh (t / 2) := one_le_cosh' _
  have hA : 0 ≤ 2 * Real.cosh (t / 2) - (Real.cosh (t / 2))⁻¹ := by
    have : (Real.cosh (t / 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le_ct
    linarith only [h1_le_ct, this]
  have hB : 2 * Real.cosh (t / 2) - (Real.cosh (t / 2))⁻¹ ≤
      2 * Real.cosh (u / 2) - (Real.cosh (u / 2))⁻¹ := by
    have hinv : (Real.cosh (u / 2))⁻¹ ≤ (Real.cosh (t / 2))⁻¹ :=
      inv_anti₀ hc_pos_t hc_le
    linarith only [hc_le, hinv]
  have hsq : v t / v (2 * t) ≤ v u / v (2 * u) := by
    rw [ratio_eq t, ratio_eq u]
    exact pow_le_pow_left₀ hA hB 2
  have hru : 2 ≤ v u / v (2 * u) := hrt.trans hsq
  rw [le_div_iff₀ (hv_pos (2 * u))] at hru
  linarith only [hru]

/-- Total drop of a nonnegative "once-decreasing, always-decreasing" sequence
is bounded by its uniform upper bound B. -/
private lemma unimodal_drop_sum (g : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hnn : ∀ i, 0 ≤ g i) (hle : ∀ i, g i ≤ B)
    (honce : ∀ i j, i ≤ j → g (i + 1) ≤ g i → g (j + 1) ≤ g j) (d : ℕ) :
    ∑ i ∈ range d, max 0 (g i - g (i + 1)) ≤ B := by
  classical
  by_cases hex : ∃ i < d, g (i + 1) < g i
  · let i0 := Nat.find hex
    have hi0_spec : i0 < d ∧ g (i0 + 1) < g i0 := Nat.find_spec hex
    have hi0_min : ∀ j < i0, g j ≤ g (j + 1) := by
      intro j hj
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hex hj ⟨lt_trans hj hi0_spec.1, hlt⟩
    have hsplit : ∑ i ∈ range d, max 0 (g i - g (i + 1)) =
        ∑ i ∈ Ico i0 d, (g i - g (i + 1)) := by
      rw [← Finset.sum_range_add_sum_Ico _ hi0_spec.1.le]
      have hleft : ∑ i ∈ range i0, max 0 (g i - g (i + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact max_eq_left (sub_nonpos.mpr (hi0_min i (mem_range.mp hi)))
      have hright : ∑ i ∈ Ico i0 d, max 0 (g i - g (i + 1)) =
          ∑ i ∈ Ico i0 d, (g i - g (i + 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hdec := honce i0 i (mem_Ico.mp hi).1 hi0_spec.2.le
        exact max_eq_right (sub_nonneg.mpr hdec)
      rw [hleft, zero_add, hright]
    have htele : ∑ i ∈ Ico i0 d, (g i - g (i + 1)) = g i0 - g d := by
      have hsub : ∀ n, i0 ≤ n → ∑ i ∈ Ico i0 n, (g i - g (i + 1)) = g i0 - g n := by
        intro n hn
        induction n with
        | zero =>
          have h0 : i0 = 0 := Nat.eq_zero_of_le_zero hn
          rw [h0]; simp
        | succ n ih =>
          by_cases hle' : i0 ≤ n
          · rw [Finset.sum_Ico_succ_top hle', ih hle']; ring
          · have h1 : i0 = n + 1 := by omega
            rw [h1]; simp
      exact hsub d hi0_spec.1.le
    rw [hsplit, htele]
    linarith only [hle i0, hnn d]
  · push Not at hex
    have h0 : ∑ i ∈ range d, max 0 (g i - g (i + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact max_eq_left (sub_nonpos.mpr (hex i (mem_range.mp hi)))
    linarith only [h0, hB]

/-- Deterministic all-path variance reserve >= (3/5) * refVariance
for all 0 < lam <= 1/8 and m*lam >= 128. -/
theorem varianceReserve_ge_three_fifths (m : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hn : 128 ≤ (m : ℝ) * lam) :
    (3 / 5 : ℝ) * refVariance (Nat.log 2 m + 1) m (Real.exp (-lam)) ≤
      varianceReserve (Nat.log 2 m + 1) m (Real.exp (-lam)) := by
  let d := Nat.log 2 m + 1
  let z := Real.exp (-lam)
  let g : ℕ → ℝ := fun i => 2 * (lam * D i) * v (lam * D i)
  have hdiff : refVariance d m z - varianceReserve d m z ≤
      ((m : ℝ) / lam) * ∑ i ∈ range d, max 0 (g i - g (i + 1)) := by
    rw [Finset.mul_sum]
    unfold refVariance varianceReserve
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hsq : (levelTilt i z) ^ 2 = Real.exp (-(lam * D (i + 1))) := by
      dsimp [z]
      rw [levelTilt_exp_neg, pow_two, ← Real.exp_add]
      congr 1; rw [D_eq_two_pow, D_eq_two_pow, pow_succ]; ring
    rw [levelRow_div, hsq, levelTilt_exp_neg, variance_probability_exp_neg,
      variance_probability_exp_neg]
    have hcap : ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 ≤ ((m : ℝ) / lam) * (lam * D i) := by
      have hdiv : ((m / 2 ^ i : ℕ) : ℝ) * (2 : ℝ) ^ i ≤ (m : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self m (2 ^ i)
      rw [D_eq_two_pow]
      have h1 : ((m : ℝ) / lam) * (lam * (2 : ℝ) ^ i) = (m : ℝ) * (2 : ℝ) ^ i := by
        field_simp [hl.ne']
      rw [h1]
      nlinarith only [hdiv, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i]
    have hmax_eq : 2 * v (lam * D i) -
        min (2 * v (lam * D i)) (4 * v (lam * D (i + 1))) =
        max 0 (2 * v (lam * D i) - 4 * v (lam * D (i + 1))) := by
      by_cases h : 2 * v (lam * D i) ≤ 4 * v (lam * D (i + 1))
      · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
      · push Not at h
        rw [min_eq_right h.le, max_eq_right (sub_nonneg.mpr h.le)]
    have hsub_eq : 2 * ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 * v (lam * D i) -
        ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
          min (2 * v (lam * D i)) (4 * v (lam * D (i + 1))) =
        ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
          max 0 (2 * v (lam * D i) - 4 * v (lam * D (i + 1))) := by
      rw [← hmax_eq]; ring
    rw [hsub_eq]
    have hg_eq : (lam * D i) * max 0 (2 * v (lam * D i) - 4 * v (lam * D (i + 1))) =
        max 0 (g i - g (i + 1)) := by
      have hpos : 0 ≤ lam * D i := mul_nonneg hl.le (D_pos i).le
      rw [mul_max_of_nonneg _ _ hpos, mul_zero]
      congr 1
      dsimp [g]; rw [D_eq_two_pow, D_eq_two_pow, pow_succ]; ring
    calc
      ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
          max 0 (2 * v (lam * D i) - 4 * v (lam * D (i + 1)))
        ≤ ((m : ℝ) / lam) * (lam * D i) *
          max 0 (2 * v (lam * D i) - 4 * v (lam * D (i + 1))) :=
        mul_le_mul_of_nonneg_right hcap (le_max_left _ _)
      _ = ((m : ℝ) / lam) * max 0 (g i - g (i + 1)) := by
        rw [mul_assoc, hg_eq]
  have hsum : ∑ i ∈ range d, max 0 (g i - g (i + 1)) ≤ 23 / 50 := by
    apply unimodal_drop_sum g (23 / 50) (by norm_num)
    · intro i
      dsimp [g]
      exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hl.le (D_pos i).le))
        (v_nonneg _ (mul_nonneg hl.le (D_pos i).le))
    · intro i
      exact two_mul_t_v_le (lam * D i) (mul_nonneg hl.le (D_pos i).le)
    · intro i j hij hdec
      have hti : 0 < lam * D i := mul_pos hl (D_pos i)
      have htj : 0 < lam * D j := mul_pos hl (D_pos j)
      have hD_le : lam * D i ≤ lam * D j := by
        apply mul_le_mul_of_nonneg_left _ hl.le
        rw [D_eq_two_pow, D_eq_two_pow]
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij
      have hDi : lam * D (i + 1) = 2 * (lam * D i) := by
        rw [D_eq_two_pow, D_eq_two_pow, pow_succ]; ring
      have hDj : lam * D (j + 1) = 2 * (lam * D j) := by
        rw [D_eq_two_pow, D_eq_two_pow, pow_succ]; ring
      have hv_i : 4 * v (2 * (lam * D i)) ≤ 2 * v (lam * D i) := by
        dsimp [g] at hdec
        rw [hDi] at hdec
        have : (lam * D i) * (4 * v (2 * (lam * D i))) ≤ (lam * D i) * (2 * v (lam * D i)) := by
          linarith only [hdec]
        exact le_of_mul_le_mul_left this hti
      have hv_j := v_ratio_mono hti.le hD_le hv_i
      dsimp [g]
      rw [hDj]
      have := mul_le_mul_of_nonneg_left hv_j htj.le
      linarith only [this]
  have hV := variance_small_lower_eighth m lam hl hl8 hn
  rw [← refVariance_eq_V m lam] at hV
  have hml_nn : 0 ≤ (m : ℝ) / lam := div_nonneg (Nat.cast_nonneg m) hl.le
  have hbound : refVariance d m z - varianceReserve d m z ≤ (23 / 50 : ℝ) * ((m : ℝ) / lam) := by
    have := mul_le_mul_of_nonneg_left hsum hml_nn
    linarith only [hdiff, this]
  have h25 : (23 / 50 : ℝ) * ((m : ℝ) / lam) ≤ (2 / 5 : ℝ) * refVariance d m z := by
    have : (23 / 20 : ℝ) * (m : ℝ) / lam = (23 / 20 : ℝ) * ((m : ℝ) / lam) := by ring
    rw [this] at hV
    linarith only [hV]
  linarith only [hbound, h25]

/-- Supporting plane for the shifted Gaussian curvature integral on a >= 3/5
(r <= 13/10), replacing the #344/#354 constant 13/5 by 3. -/
private lemma joint_gaussian_polynomial_lower_three (r x : ℝ)
    (hr0 : 0 ≤ r) (hr : r ≤ 13 / 10) (hx : 0 ≤ x) :
    (5 / 2 : ℝ) * r ^ 2 - 3 / 2 - 3 * x ≤ r ^ 5 * (1 - x) * Real.exp (-x / 2) := by
  by_cases hx1 : x ≤ 1
  · have hexp : 1 - x / 2 ≤ Real.exp (-x / 2) := by
      have := Real.add_one_le_exp (-x / 2)
      linarith only [this]
    have hmul := mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (pow_nonneg hr0 5) (sub_nonneg.mpr hx1))
    have h_at_0 : 0 ≤ r ^ 5 - (5 / 2 : ℝ) * r ^ 2 + 3 / 2 := by
      have hfac : r ^ 5 - (5 / 2 : ℝ) * r ^ 2 + 3 / 2 =
          (r - 1) ^ 2 * (r ^ 3 + 2 * r ^ 2 + 3 * r + 3 / 2) := by ring
      rw [hfac]
      exact mul_nonneg (sq_nonneg _) (by positivity)
    by_cases hr1 : r ≤ 1
    · have hr5_le1 : r ^ 5 ≤ 1 := pow_le_one₀ hr0 hr1
      nlinarith only [hmul, h_at_0, hr5_le1, hx, hx1, pow_nonneg hr0 5, sq_nonneg x]
    · push Not at hr1
      let u := r - 1
      have hu : 0 ≤ u := by dsimp [u]; linarith only [hr1]
      have hu3 : u ≤ 3 / 10 := by dsimp [u]; linarith only [hr]
      have hr5_lo : 1 + 5 * u + 10 * u ^ 2 ≤ r ^ 5 := by
        have hid : r ^ 5 = 1 + 5 * u + 10 * u ^ 2 + 10 * u ^ 3 + 5 * u ^ 4 + u ^ 5 := by
          dsimp [u]; ring
        rw [hid]
        have h3 : 0 ≤ 10 * u ^ 3 := by positivity
        have h4 : 0 ≤ 5 * u ^ 4 := by positivity
        have h5 : 0 ≤ u ^ 5 := by positivity
        linarith only [h3, h4, h5]
      have hquad : 0 ≤ (1 - x) * (1 - x / 2) := by nlinarith only [hx, hx1]
      have hP_le : (1 + 5 * u + 10 * u ^ 2) * ((1 - x) * (1 - x / 2)) ≤
          r ^ 5 * (1 - x) * (1 - x / 2) := by
        have h2 := mul_le_mul_of_nonneg_right hr5_lo hquad
        linarith only [h2]
      have hLHS_eq : (5 / 2 : ℝ) * r ^ 2 - 3 / 2 - 3 * x =
          1 + 5 * u + 5 * u ^ 2 / 2 - 3 * x := by dsimp [u]; ring
      let A := (1 + 5 * u + 10 * u ^ 2) / 2
      let B := (3 / 2 : ℝ) - 15 * u / 2 - 15 * u ^ 2
      let C := (15 / 2 : ℝ) * u ^ 2
      have hP_eq : (1 + 5 * u + 10 * u ^ 2) * ((1 - x) * (1 - x / 2)) -
          (1 + 5 * u + 5 * u ^ 2 / 2 - 3 * x) = A * x ^ 2 + B * x + C := by
        dsimp [A, B, C]; ring
      have hA_pos : 0 < A := by dsimp [A]; positivity
      have hP_nn : 0 ≤ A * x ^ 2 + B * x + C := by
        by_cases hB : 0 ≤ B
        · have : 0 ≤ C := by dsimp [C]; positivity
          nlinarith only [hA_pos, hB, this, hx, sq_nonneg x]
        · push Not at hB
          have hu_lo : 3 / 20 ≤ u := by
            by_contra hlt
            push Not at hlt
            have : 0 ≤ B := by dsimp [B]; nlinarith only [hu, hlt]
            linarith only [hB, this]
          have hdisc : 0 ≤ 4 * A * C - B ^ 2 := by
            have hu3_le : u ^ 3 ≤ (3 / 10 : ℝ) * u ^ 2 := by nlinarith only [hu, hu3, sq_nonneg u]
            have hu4_le : u ^ 4 ≤ (9 / 100 : ℝ) * u ^ 2 := by nlinarith only [hu, hu3, hu3_le]
            have hquad_u : 0 ≤ -(9 / 4 : ℝ) + (45 / 2) * u - 48 * u ^ 2 := by
              nlinarith only [mul_nonneg (sub_nonneg.mpr hu_lo) (sub_nonneg.mpr hu3)]
            have h4ac : 4 * A * C - B ^ 2 =
                -(9 / 4 : ℝ) + (45 / 2) * u + (15 / 4) * u ^ 2 - 150 * u ^ 3 - 75 * u ^ 4 := by
              dsimp [A, B, C]; ring
            linarith only [h4ac, hu3_le, hu4_le, hquad_u]
          have hcomp : 4 * A * (A * x ^ 2 + B * x + C) =
              (2 * A * x + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
          have h4nn : 0 ≤ 4 * A * (A * x ^ 2 + B * x + C) := by
            rw [hcomp]; linarith only [sq_nonneg (2 * A * x + B), hdisc]
          exact nonneg_of_mul_nonneg_right h4nn (by positivity)
      linarith only [hmul, hP_le, hLHS_eq, hP_eq, hP_nn]
  · push Not at hx1
    have hexp_ge : 1 + x / 2 ≤ Real.exp (x / 2) := by
      have := Real.add_one_le_exp (x / 2)
      linarith only [this]
    have hexp_le : Real.exp (-x / 2) ≤ 1 / (1 + x / 2) := by
      rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith only [hx]) hexp_ge
    have hmul : r ^ 5 * (1 - x) * (1 / (1 + x / 2)) ≤ r ^ 5 * (1 - x) * Real.exp (-x / 2) := by
      have hneg : r ^ 5 * (1 - x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0 5) (by linarith only [hx1])
      exact mul_le_mul_of_nonpos_left hexp_le hneg
    have hden : 0 < 1 + x / 2 := by linarith only [hx]
    have hr5_le : r ^ 5 ≤ 4 := by
      have h1 : r ^ 5 ≤ (13 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ hr0 hr 5
      linarith only [h1]
    have hr2_le : r ^ 2 ≤ 169 / 100 := by
      have h1 : r ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      linarith only [h1]
    have hpoly : ((5 / 2 : ℝ) * r ^ 2 - 3 / 2 - 3 * x) * (1 + x / 2) ≤ r ^ 5 * (1 - x) := by
      have h1 : (5 / 2 : ℝ) * r ^ 2 - 3 / 2 - 3 * x ≤ 2725 / 1000 - 3 * x := by
        linarith only [hr2_le]
      have h2 := mul_le_mul_of_nonneg_right h1 hden.le
      have h3 : 4 * (1 - x) ≤ r ^ 5 * (1 - x) := by nlinarith only [hr5_le, hx1]
      have h4 : (2725 / 1000 - 3 * x) * (1 + x / 2) ≤ 4 * (1 - x) := by
        nlinarith only [sq_nonneg (x - 4 / 5)]
      linarith only [h2, h3, h4]
    have hdiv : (5 / 2 : ℝ) * r ^ 2 - 3 / 2 - 3 * x ≤ r ^ 5 * (1 - x) * (1 / (1 + x / 2)) := by
      rw [mul_one_div, le_div_iff₀ hden]
      exact hpoly
    linarith only [hdiv, hmul]

theorem integral_supporting_plane_three_fifths (a b : ℝ) (ha : 3 / 5 ≤ a) :
    Real.sqrt (Real.pi / 2) * (1 - (3 / 2 : ℝ) * (a - 1) - 3 * b ^ 2) ≤
      ∫ s : ℝ in Ioi 0, s ^ 2 * Real.exp (-(a / 2) * s ^ 2) * Real.cos (b * s) := by
  have ha0 : 0 < a := by linarith
  let r := 1 / Real.sqrt a
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r ^ 2 = 1 / a := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt ha0.le, one_pow]
  have hrbound : r ≤ 13 / 10 := by
    have hs : (10 / 13 : ℝ) ≤ Real.sqrt a := by
      have hsq := Real.sq_sqrt ha0.le
      have h0 := Real.sqrt_nonneg a
      nlinarith only [ha, hsq, h0]
    dsimp [r]
    exact (div_le_iff₀ (Real.sqrt_pos.2 ha0)).2 (by linarith only [hs])
  have h := joint_gaussian_polynomial_lower_three r (b ^ 2 * r ^ 2) hr.le hrbound
    (by positivity)
  have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 / r ^ 2 by positivity)
  have haeq : a = 1 / r ^ 2 := by rw [hr2]; simp
  have hl : ((5 / 2 : ℝ) * r ^ 2 - 3 / 2 - 3 * (b ^ 2 * r ^ 2)) * (1 / r ^ 2) =
      1 - (3 / 2 : ℝ) * (a - 1) - 3 * b ^ 2 := by
    rw [haeq]
    field_simp [hr.ne']
    ring
  have hh : r ^ 5 * (1 - b ^ 2 * r ^ 2) * Real.exp (-(b ^ 2 * r ^ 2) / 2) * (1 / r ^ 2) =
      r ^ 3 * (1 - b ^ 2 * r ^ 2) * Real.exp (-(b ^ 2 * r ^ 2) / 2) := by
    field_simp [hr.ne']
  rw [hl, hh] at hmul
  have hfinal := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg (Real.pi / 2))
  rw [haeq, half_curvature_r r b hr, ← haeq]
  linarith only [hfinal]

/-- Gaussian score with coefficient 3 (valid under the 3/5 variance reserve). -/
def gaussianScore3 (d m : ℕ) (z V : ℝ) (k : ℕ) : ℝ :=
  jointExpect d m m 0 z (fun l =>
    1 - (3 / 2 : ℝ) * (varShift d z l / V) -
      3 * ((refMean d m z - (k : ℝ) - meanLoss d z l) / Real.sqrt V) ^ 2)

theorem actual_gaussian_integral_lower_three_fifths (d m : ℕ) (z V : ℝ) (k : ℕ)
    (hz : 0 ≤ z) (hV : 0 < V) (hVref : V = refVariance d m z)
    (hreserve : (3 / 5 : ℝ) * V ≤ varianceReserve d m z) :
    Real.sqrt (Real.pi / 2) * gaussianScore3 d m z V k ≤
      ∫ s : ℝ in Ioi 0, normalizedCurve d m z V k s := by
  let E := jointExpect d m m 0 z
  let A := fun l => max (3 / 5 : ℝ) (normalizedA d m z V l)
  let B := normalizedB d m z V k
  let f := fun s l => gc (A l / 2) (B l) 2 s
  have ha (l : ℕ → ℕ) : (3 / 5 : ℝ) ≤ A l := le_max_left _ _
  have hcap (l : ℕ → ℕ) (hl : CapOK d m l) :
      A l = normalizedA d m z V l := by
    apply max_eq_right
    apply (le_div_iff₀ hV).2
    exact hreserve.trans (actual_variance_ge_reserve d m z l hl)
  have hfin (l : ℕ → ℕ) : Integrable (fun s => f s l)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hp : 0 < A l / 2 := by linarith only [ha l]
    exact (gc_integrable hp (B l) 2).integrableOn
  have hj := joint_integral d m m 0 z (volume.restrict (Ioi (0 : ℝ))) f hfin
  have he (s : ℝ) : E (f s) = normalizedCurve d m z V k s := by
    unfold normalizedCurve
    apply le_antisymm
    · apply joint_mono_cap d m m 0 le_rfl z hz
      intro l hl
      change gc (A l / 2) (B l) 2 s ≤ _
      rw [hcap l hl]
    · apply joint_mono_cap d m m 0 le_rfl z hz
      intro l hl
      change _ ≤ gc (A l / 2) (B l) 2 s
      rw [hcap l hl]
  have hpoint (l : ℕ → ℕ) (hl : CapOK d m l) :
      Real.sqrt (Real.pi / 2) *
        (1 - (3 / 2 : ℝ) * (varShift d z l / V) -
          3 * ((refMean d m z - (k : ℝ) - meanLoss d z l) / Real.sqrt V) ^ 2) ≤
      ∫ s : ℝ in Ioi 0, f s l := by
    have h := integral_supporting_plane_three_fifths (A l) (B l) (ha l)
    change _ ≤ ∫ s : ℝ in Ioi 0, f s l at h
    have hA : A l - 1 = varShift d z l / V := by
      rw [hcap l hl, normalizedA, actual_variance d m z l hl, ← hVref]
      field_simp [hV.ne']
      ring
    have hB : B l = (refMean d m z - (k : ℝ) - meanLoss d z l) / Real.sqrt V := by
      unfold B normalizedB
      rw [actual_mean d m z l hl]
      ring
    rw [hA, hB] at h
    exact h
  have h := joint_mono_cap d m m 0 le_rfl z hz _ _ hpoint
  rw [joint_scale d m m 0 le_rfl z hz, ← hj.2] at h
  change Real.sqrt (Real.pi / 2) * gaussianScore3 d m z V k ≤
    ∫ s : ℝ in Ioi 0, E (f s) at h
  simpa only [he] using h

private lemma payoff_nonneg (f : ℝ × ℝ → ℝ) (bs : List (ℝ × ℝ))
    (h : ∀ b ∈ bs, 0 ≤ f b) : 0 ≤ payoff f bs := by
  induction bs with
  | nil => simp [payoff]
  | cons a bs ih =>
    change 0 ≤ f a + payoff f bs
    exact add_nonneg (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- Sharpened normalized Taylor moments for 0 < lam <= 1/8 and m*lam >= 128:
N * B3^2 <= 16 * V^3 and N * B4 <= 9 * V^2 (improving #352's 188 and 43). -/
theorem normalized_actual_moments_eighth (m d : ℕ) (lam : ℝ) (lag : ℕ → ℕ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 128 ≤ (m : ℝ) * lam)
    (hcap : CapOK (d + 1) m lag) :
    let bs := actualBits (d + 1) m (Real.exp (-lam)) lag
    let B3 := payoff (fun b => b.1 * |b.2| ^ 3) bs
    let B4 := payoff (fun b => b.1 * |b.2| ^ 4) bs
    (m : ℝ) * lam * B3 ^ 2 ≤ 16 * (V m lam) ^ 3 ∧
    (m : ℝ) * lam * B4 ≤ 9 * (V m lam) ^ 2 := by
  dsimp only
  rw [actualBits_dyadic]
  let bs := pathBits (dyadicLayers m d 0 (Real.exp (-lam)) lag)
  let B3 := payoff (fun b => b.1 * |b.2| ^ 3) bs
  let B4 := payoff (fun b => b.1 * |b.2| ^ 4) bs
  have hlag : ∀ i ≤ d, lag i ≤ m / 2 ^ i := fun i hi => hcap i (Nat.lt_succ_of_le hi)
  obtain ⟨h3, h4⟩ := small_tilt_moments m d 0 lam lag hl hlag (Nat.zero_le _)
  change lam ^ 2 * B3 ≤ (916 / 189 : ℝ) * (m : ℝ) at h3
  change lam ^ 3 * B4 ≤ (3382 / 315 : ℝ) * (m : ℝ) at h4
  have hz : Real.exp (-lam) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hp := path_probs _ (dyadic_layers_ok m d 0 (Real.exp (-lam)) lag
    (Real.exp_nonneg _) hz hlag (Nat.zero_le _))
  have hB3 : 0 ≤ B3 := payoff_nonneg _ bs (fun b hb =>
    mul_nonneg (hp b hb).1 (pow_nonneg (abs_nonneg _) _))
  have hv := variance_small_lower_eighth m lam hl hl8 hN
  have hV0 : 0 ≤ V m lam := (div_nonneg (by positivity) hl.le).trans hv
  have hmV : (23 / 20 : ℝ) * (m : ℝ) ≤ lam * V m lam := by
    have h := (div_le_iff₀ hl).mp hv
    linarith only [h]
  constructor
  · have hs := pow_le_pow_left₀ (mul_nonneg (sq_nonneg lam) hB3) h3 2
    have hm := pow_le_pow_left₀ (by positivity : 0 ≤ (23 / 20 : ℝ) * (m : ℝ)) hmV 3
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)
    have hc := mul_le_mul_of_nonneg_right
      (show (916 / 189 : ℝ) ^ 2 / (23 / 20 : ℝ) ^ 3 ≤ 16 by norm_num)
      (show 0 ≤ lam ^ 3 * (V m lam) ^ 3 by positivity)
    have hfinal : lam ^ 3 * ((m : ℝ) * lam * B3 ^ 2) ≤ lam ^ 3 * (16 * (V m lam) ^ 3) := by
      have hm' : (m : ℝ) ^ 3 ≤ (20 / 23 : ℝ) ^ 3 * (lam ^ 3 * (V m lam) ^ 3) := by
        nlinarith only [hm]
      have hstep : (916 / 189 : ℝ) ^ 2 * (m : ℝ) ^ 3 ≤
          ((916 / 189 : ℝ) ^ 2 / (23 / 20 : ℝ) ^ 3) * (lam ^ 3 * (V m lam) ^ 3) := by
        have := mul_le_mul_of_nonneg_left hm' (show 0 ≤ (916 / 189 : ℝ) ^ 2 by positivity)
        nlinarith only [this]
      nlinarith only [hh, hstep, hc]
    exact le_of_mul_le_mul_left hfinal (by positivity)
  · have hm := pow_le_pow_left₀ (by positivity : 0 ≤ (23 / 20 : ℝ) * (m : ℝ)) hmV 2
    have hh := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg m)
    have hc := mul_le_mul_of_nonneg_right
      (show (3382 / 315 : ℝ) / (23 / 20 : ℝ) ^ 2 ≤ 9 by norm_num)
      (show 0 ≤ lam ^ 2 * (V m lam) ^ 2 by positivity)
    have hfinal : lam ^ 2 * ((m : ℝ) * lam * B4) ≤ lam ^ 2 * (9 * (V m lam) ^ 2) := by
      have hm' : (m : ℝ) ^ 2 ≤ (20 / 23 : ℝ) ^ 2 * (lam ^ 2 * (V m lam) ^ 2) := by
        nlinarith only [hm]
      have hstep : (3382 / 315 : ℝ) * (m : ℝ) ^ 2 ≤
          ((3382 / 315 : ℝ) / (23 / 20 : ℝ) ^ 2) * (lam ^ 2 * (V m lam) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hm' (show 0 ≤ (3382 / 315 : ℝ) by positivity)
        nlinarith only [this]
      nlinarith only [hh, hstep, hc]
    exact le_of_mul_le_mul_left hfinal (by positivity)

/-- Connect SignedError.sumI and sumE on signedFactors to payoff B3 and B4. -/
theorem sumI_signedFactors_le (bs : List (ℝ × ℝ)) (theta : ℝ)
    (hp : ∀ b ∈ bs, 0 ≤ b.1 ∧ b.1 ≤ 1) (ht : 0 ≤ theta) :
    sumI (signedFactors bs theta) ≤
      (theta ^ 3 / 6) * payoff (fun b => b.1 * |b.2| ^ 3) bs := by
  induction bs with
  | nil => simp [sumI, signedFactors, payoff]
  | cons a as ih =>
    have ha := hp a (by simp)
    have has : ∀ b ∈ as, 0 ≤ b.1 ∧ b.1 ≤ 1 := fun b hb => hp b (by simp [hb])
    have ih' := ih has
    change variance a.1 * |1 - 2 * a.1| * |a.2 * theta| ^ 3 / 6 +
        sumI (signedFactors as theta) ≤
      (theta ^ 3 / 6) * (a.1 * |a.2| ^ 3 + payoff (fun b => b.1 * |b.2| ^ 3) as)
    have h1 : variance a.1 * |1 - 2 * a.1| ≤ a.1 := by
      unfold variance
      have h12 : |1 - 2 * a.1| ≤ 1 := abs_le.mpr ⟨by linarith only [ha.2], by linarith only [ha.1]⟩
      have h1m : 1 - a.1 ≤ 1 := by linarith only [ha.1]
      have hprod : (1 - a.1) * |1 - 2 * a.1| ≤ 1 := by
        nlinarith only [ha.1, ha.2, h12, h1m, abs_nonneg (1 - 2 * a.1)]
      nlinarith only [ha.1, hprod]
    have h2 : |a.2 * theta| ^ 3 = |a.2| ^ 3 * theta ^ 3 := by
      rw [abs_mul, abs_of_nonneg ht, mul_pow]
    have h3 : variance a.1 * |1 - 2 * a.1| * |a.2 * theta| ^ 3 / 6 ≤
        (theta ^ 3 / 6) * (a.1 * |a.2| ^ 3) := by
      rw [h2]
      have := mul_le_mul_of_nonneg_right h1
        (show 0 ≤ |a.2| ^ 3 * theta ^ 3 / 6 by positivity)
      linarith only [this]
    linarith only [h3, ih']

theorem sumE_signedFactors_le (bs : List (ℝ × ℝ)) (theta : ℝ)
    (hp : ∀ b ∈ bs, 0 ≤ b.1 ∧ b.1 ≤ 1) :
    sumE (signedFactors bs theta) ≤
      (theta ^ 4 / 24) * payoff (fun b => b.1 * |b.2| ^ 4) bs := by
  induction bs with
  | nil => simp [sumE, signedFactors, payoff]
  | cons a as ih =>
    have ha := hp a (by simp)
    have has : ∀ b ∈ as, 0 ≤ b.1 ∧ b.1 ≤ 1 := fun b hb => hp b (by simp [hb])
    have ih' := ih has
    change fourthCost (variance a.1) * (a.2 * theta) ^ 4 / 24 +
        sumE (signedFactors as theta) ≤
      (theta ^ 4 / 24) * (a.1 * |a.2| ^ 4 + payoff (fun b => b.1 * |b.2| ^ 4) as)
    have hv_le_p : variance a.1 ≤ a.1 := by
      unfold variance; nlinarith only [ha.1, ha.2]
    have hv_le_q : variance a.1 ≤ 1 / 4 := by
      unfold variance; nlinarith only [sq_nonneg (a.1 - 1 / 2)]
    have hv_nn : 0 ≤ variance a.1 := by
      unfold variance; nlinarith only [ha.1, ha.2]
    have hfc : fourthCost (variance a.1) ≤ a.1 := by
      unfold fourthCost
      apply max_le
      · nlinarith only [hv_le_p, hv_nn]
      · nlinarith only [hv_le_p, hv_le_q, hv_nn]
    have hpow : (a.2 * theta) ^ 4 = |a.2| ^ 4 * theta ^ 4 := by
      rw [mul_pow, show |a.2| ^ 4 = a.2 ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    have h3 : fourthCost (variance a.1) * (a.2 * theta) ^ 4 / 24 ≤
        (theta ^ 4 / 24) * (a.1 * |a.2| ^ 4) := by
      rw [hpow]
      have := mul_le_mul_of_nonneg_right hfc
        (show 0 ≤ |a.2| ^ 4 * theta ^ 4 / 24 by positivity)
      linarith only [this]
    linarith only [h3, ih']

#print axioms refVariance_eq_V
#print axioms variance_small_lower_eighth
#print axioms varianceReserve_ge_three_fifths
#print axioms actual_gaussian_integral_lower_three_fifths
#print axioms normalized_actual_moments_eighth

end
end Swarm.BBFM7.OuterReferenceMoments
