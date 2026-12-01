import Swarm.Contributions.BBFM7PolarScaledRecursion

/-! Finite shifted geometric stop-loss estimates.  The positive part of
the adverse phase uses a separate literal first moment, not a square-root
bound on the centered second moment.  No infinite geometric law. -/
open Finset
open scoped BigOperators

namespace Swarm.BBFM7.FiniteStopLoss
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open WeightedQuadraticRecursion

noncomputable section
set_option maxHeartbeats 1000000

def natStop (t i : ℕ) : ℝ := ((i-t:ℕ):ℝ)

lemma weighted_mono_all (w f g : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hfg : ∀ i, f i ≤ g i) :
    weighted w f n ≤ weighted w g n := by
  unfold weighted
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hw i))

/-- Shift the test, not the probability law. Every step follows from
the finite affine-test inequality, including the zero padded boundary. -/
theorem finite_nat_stop (w : ℕ → ℝ) (r : ℝ) (n t : ℕ)
    (hr : 0 ≤ r) (hR : r < 1) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w (i+1) ≤ r*w i) :
    weighted w (natStop t) (n+1) ≤
      r^t*(geomFirst r*weighted w (fun _ => 1) (n+1)) := by
  induction t with
  | zero =>
    simpa [natStop] using (finite_geom_bounds w r n hr hR hw hs).1
  | succ t ih =>
    have h := affine_test w (natStop (t+1)) r n hr hw
      (fun i => Nat.cast_nonneg _) (by simp [natStop]) hs
    have he : (fun i => natStop (t+1) (i+1)) = natStop t := by
      funext i
      unfold natStop
      have he' : i+1-(t+1) = i-t := by omega
      rw [he']
    rw [he] at h
    calc
      _ ≤ r*weighted w (natStop t) (n+1) := h
      _ ≤ r*(r^t*(geomFirst r*weighted w (fun _ => 1) (n+1))) :=
        mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [pow_succ]; ring

/-- Exact interpolation on the integer lattice, not a discretization
of a real-valued loss. -/
lemma fractional_stop_eq (i t : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    max 0 ((i:ℝ)-(t:ℝ)-u) =
      (1-u)*natStop t i+u*natStop (t+1) i := by
  by_cases hi : i ≤ t
  · have hi' : (i:ℝ) ≤ (t:ℝ) := by exact_mod_cast hi
    have hle : i ≤ t+1 := by omega
    rw [max_eq_left (show (i:ℝ)-(t:ℝ)-u ≤ 0 by linarith)]
    simp [natStop, Nat.sub_eq_zero_of_le hi, Nat.sub_eq_zero_of_le hle]
  · have ht : t+1 ≤ i := by omega
    have ht' : (t:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast ht
    rw [max_eq_right (show 0 ≤ (i:ℝ)-(t:ℝ)-u by linarith)]
    simp only [natStop, Nat.cast_sub (show t ≤ i by omega), Nat.cast_sub ht,
      Nat.cast_add, Nat.cast_one]
    ring

theorem finite_fractional_stop (w : ℕ → ℝ) (r : ℝ) (n t : ℕ) (u : ℝ)
    (hr : 0 ≤ r) (hR : r < 1) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w (i+1) ≤ r*w i) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    weighted w (fun i => max 0 ((i:ℝ)-(t:ℝ)-u)) (n+1) ≤
      ((1-u)*r^t+u*r^(t+1))*geomFirst r*weighted w (fun _ => 1) (n+1) := by
  have he : (fun i => max 0 ((i:ℝ)-(t:ℝ)-u)) =
      (fun i => (1-u)*natStop t i+u*natStop (t+1) i) := by
    funext i; exact fractional_stop_eq i t u hu hu1
  rw [he, weighted_add, weighted_scale, weighted_scale]
  have h0 := mul_le_mul_of_nonneg_left
    (finite_nat_stop w r n t hr hR hw hs) (sub_nonneg.mpr hu1)
  have h1 := mul_le_mul_of_nonneg_left
    (finite_nat_stop w r n (t+1) hr hR hw hs) hu
  linarith only [h0,h1]

def stopBudget (r a : ℝ) (t : ℕ) (u : ℝ) : ℝ :=
  a*((1-u)*r^t+u*r^(t+1))*geomFirst r

/-- A cell can choose a common real threshold t+u.  The only condition
is the deterministic a*(t+u) <= 1, not a stochastic moment premise. -/
theorem finite_affine_stop (w : ℕ → ℝ) (r a : ℝ) (n t : ℕ) (u : ℝ)
    (hr : 0 ≤ r) (hR : r < 1) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w (i+1) ≤ r*w i) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hcut : a*((t:ℝ)+u) ≤ 1) :
    weighted w (fun i => max 0 (a*(i:ℝ)-1)) (n+1) ≤
      stopBudget r a t u*weighted w (fun _ => 1) (n+1) := by
  have hpt : ∀ i : ℕ, max 0 (a*(i:ℝ)-1) ≤
      a*max 0 ((i:ℝ)-(t:ℝ)-u) := by
    intro i
    apply max_le (mul_nonneg ha (le_max_left _ _))
    calc
      _ ≤ a*((i:ℝ)-(t:ℝ)-u) := by nlinarith only [hcut]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) ha
  calc
    _ ≤ weighted w (fun i => a*max 0 ((i:ℝ)-(t:ℝ)-u)) (n+1) :=
      weighted_mono_all w _ _ (n+1) hw hpt
    _ = a*weighted w (fun i => max 0 ((i:ℝ)-(t:ℝ)-u)) (n+1) :=
      weighted_scale w _ a (n+1)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left
        (finite_fractional_stop w r n t u hr hR hw hs hu hu1) ha
      unfold stopBudget
      linarith only [h]

theorem root_stop (m : ℕ) (z q a : ℝ) (t : ℕ) (u : ℝ)
    (hz : 0 < z) (hq : 0 ≤ q) (hR : rho z*q < 1) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hcut : a*((t:ℝ)+u) ≤ 1) :
    rootMarginal 0 m z q (fun i => max 0 (a*(i:ℝ)-1)) ≤
      stopBudget (rho z*q) a t u*rootMass m z q := by
  have h := finite_affine_stop (rootWeight m z q) (rho z*q) a m t u
    (mul_nonneg (rho_nonneg z) hq) hR
    (fun i => mul_nonneg (excessWeight_nonneg m m 0 z hz.le i) (pow_nonneg hq i))
    (rootWeight_step m z q hz hq) ha hu hu1 hcut
  have hW : 0 < weighted (excessWeight m m 0 z) (fun _ => 1) (m+1) := by
    simpa only [Nat.sub_zero] using normalizer_pos m m 0 le_rfl z hz.le
  unfold rootMass
  simp only [rootMarginal_zero, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hW.le

/-- Uniform alternative for cells touching z=0.  It is still a direct
one-sided first moment and does not charge a centered L2 norm. -/
theorem root_stop_quadratic (m : ℕ) (z q a : ℝ)
    (hz : 0 < z) (hq : 0 ≤ q) (hR : rho z*q < 1) :
    rootMarginal 0 m z q (fun i => max 0 (a*(i:ℝ)-1)) ≤
      (a^2*geomSecond (rho z*q)/4)*rootMass m z q := by
  have hpt : ∀ i : ℕ, max 0 (a*(i:ℝ)-1) ≤ (a^2/4)*(i:ℝ)^2 := by
    intro i
    exact max_le (by positivity) (by nlinarith only [sq_nonneg (a*(i:ℝ)-2)])
  have h := rootMarginal_mono 0 m z q hz.le hq _ _ (fun i _ => hpt i)
  have he := rootMarginal_linear 0 m z q hz.le (fun i => (i:ℝ)^2)
    (fun _ => 0) (a^2/4) 0 0
  simp only [zero_mul, add_zero] at he
  have he' : (fun i : ℕ => (a^2/4)*(i:ℝ)^2) =
      (fun i => (a^2/4)*(i:ℝ)^2+0*(0:ℝ)+0) := by funext i; ring
  rw [he'] at h
  -- Use the exact linearity equality before simplification of its input.
  have hlin := rootMarginal_linear 0 m z q hz.le (fun i => (i:ℝ)^2)
    (fun _ => 0) (a^2/4) 0 0
  rw [hlin] at h
  simp only [zero_mul, add_zero] at h
  have h2 := mul_le_mul_of_nonneg_left (root_geom_moments m z q hz hq hR).2
    (show 0 ≤ a^2/4 by positivity)
  linarith only [h,h2]

end
end Swarm.BBFM7.FiniteStopLoss

#print axioms Swarm.BBFM7.FiniteStopLoss.finite_fractional_stop
#print axioms Swarm.BBFM7.FiniteStopLoss.root_stop
#print axioms Swarm.BBFM7.FiniteStopLoss.root_stop_quadratic
