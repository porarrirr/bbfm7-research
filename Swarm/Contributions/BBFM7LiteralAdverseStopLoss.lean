import Swarm.Contributions.BBFM7FiniteStopLoss

/-! The signed mixed Fourier payment for the literal source.  The root
is centered before the child first moments are added.  Each child
payment is clipped by the actual finite capacity. -/
open Finset
open scoped BigOperators

namespace Swarm.BBFM7.FiniteStopLoss
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open WeightedQuadraticRecursion

noncomputable section
set_option maxHeartbeats 1500000

def lossCoeff (z : ℝ) (i : ℕ) : ℝ :=
  2*(2:ℝ)^i*(probability (levelTilt i z)-probability ((levelTilt i z)^2))

def rootAdverseBudget (z : ℝ) (t : ℕ) (u : ℝ) : ℝ :=
  let R := rho z*polarQ z
  let a := lossCoeff z 0
  min (a^2*geomSecond R/4) (stopBudget R a t u)

def clippedFirst (m : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  min (firstBudget z (polarQ z) i) (levelRow i m:ℝ)

def adverseBudget (d m : ℕ) (z : ℝ) (t : ℕ) (u : ℝ) : ℝ :=
  rootAdverseBudget z t u+
    ∑ i ∈ range d, lossCoeff z (i+1)*clippedFirst m z (i+1)

lemma lossCoeff_nonneg (z : ℝ) (i : ℕ) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ lossCoeff z i := by
  have h := levelTilt_range i z hz hz1
  have hs : (levelTilt i z)^2 ≤ levelTilt i z := by
    nlinarith only [mul_nonneg h.1.le (sub_nonneg.mpr h.2)]
  unfold lossCoeff
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (ActualSignedArc128.prob_mono' _ _ (sq_nonneg _) hs))

lemma rootMarginal_const (i m : ℕ) (z q C : ℝ) (hz : 0 ≤ z) :
    rootMarginal i m z q (fun _ => C) = C*rootMass m z q := by
  simpa only [zero_mul,zero_add] using rootMarginal_linear i m z q hz
    (fun _ => (0:ℝ)) (fun _ => (0:ℝ)) 0 0 C

lemma rootMarginal_scale (i m : ℕ) (z q c : ℝ) (hz : 0 ≤ z)
    (f : ℕ → ℝ) :
    rootMarginal i m z q (fun j => c*f j) = c*rootMarginal i m z q f := by
  simpa only [zero_mul,add_zero] using rootMarginal_linear i m z q hz
    f (fun _ => (0:ℝ)) c 0 0

theorem actual_root_stop_budget (m : ℕ) (z : ℝ) (t : ℕ) (u : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/3)
    (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hcut : lossCoeff z 0*((t:ℝ)+u) ≤ 1) :
    rootMarginal 0 m z (polarQ z) (fun j => max 0 (lossCoeff z 0*(j:ℝ)-1)) ≤
      rootAdverseBudget z t u*rootMass m z (polarQ z) := by
  have hq := polar_root z hz hz1
  have h1 := root_stop_quadratic m z (polarQ z) (lossCoeff z 0) hz hq.1 hq.2.1
  have h2 := root_stop m z (polarQ z) (lossCoeff z 0) t u hz hq.1 hq.2.1
    (lossCoeff_nonneg z 0 hz (by linarith)) hu hu1 hcut
  unfold rootAdverseBudget
  dsimp only
  rcases le_total ((lossCoeff z 0)^2*geomSecond (rho z*polarQ z)/4)
      (stopBudget (rho z*polarQ z) (lossCoeff z 0) t u) with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

theorem actual_clipped_first (i m : ℕ) (z : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/3) :
    rootMarginal i m z (polarQ z) (fun j => (j:ℝ)) ≤
      clippedFirst m z i*rootMass m z (polarQ z) := by
  have hq := polar_root z hz hz1
  have h1 := (root_weighted_all_depth i m z (polarQ z) hz (by linarith) hq.1 hq.2.1).1
  have h2 := rootMarginal_mono i m z (polarQ z) hz.le hq.1
    (fun j => (j:ℝ)) (fun _ => (levelRow i m:ℝ)) (fun j hj => by exact_mod_cast hj)
  rw [rootMarginal_const i m z (polarQ z) (levelRow i m:ℝ) hz.le] at h2
  unfold clippedFirst
  rcases le_total (firstBudget z (polarQ z) i) (levelRow i m:ℝ) with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

lemma meanLoss_split (d : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    meanLoss (d+1) z l =
      lossCoeff z 0*(l 0:ℝ)+∑ i ∈ range d, lossCoeff z (i+1)*(l (i+1):ℝ) := by
  change (∑ i ∈ range (d+1), lossCoeff z i*(l i:ℝ)) = _
  rw [Finset.sum_range_succ']
  ring

/-- The exact root-reweighted adverse moment required by the signed
polar-angle comparison, on the actual source at shift one.  Every
depth and row is allowed; no independent lags, assumed adverse
moment, supplied capacity, or centered L2 estimate. -/
theorem actual_weighted_adverse (d m : ℕ) (z : ℝ) (t : ℕ) (u : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/3)
    (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hcut : lossCoeff z 0*((t:ℝ)+u) ≤ 1) :
    jointExpect (d+1) m m 0 z
      (fun l => polarQ z^(l 0)*max 0 (meanLoss (d+1) z l-1)) ≤
      adverseBudget d m z t u*
        jointExpect (d+1) m m 0 z (fun l => polarQ z^(l 0)) := by
  let q := polarQ z
  let E := jointExpect (d+1) m m 0 z
  let W : (ℕ → ℕ) → ℝ := fun l => q^(l 0)
  let S := rootMass m z q
  let U : (ℕ → ℕ) → ℝ := fun l =>
    W l*max 0 (lossCoeff z 0*(l 0:ℝ)-1)
  let G : ℕ → (ℕ → ℕ) → ℝ := fun i l =>
    W l*(lossCoeff z (i+1)*(l (i+1):ℝ))
  have hq : 0 ≤ q := (polar_root z hz hz1).1
  have hC : ∀ i, 0 ≤ lossCoeff z i := fun i => lossCoeff_nonneg z i hz (by linarith)
  have hroot : E U ≤ rootAdverseBudget z t u*S := by
    change jointExpect (d+1) m m 0 z
      (fun l => q^(l 0)*max 0 (lossCoeff z 0*(l 0:ℝ)-1)) ≤ _
    have hmr := rootMarginal_eq_joint (d+1) 0 m (by omega) z q hz.le
      (fun x => max 0 (lossCoeff z 0*(x:ℝ)-1))
    rw [hmr]
    exact actual_root_stop_budget m z t u hz hz1 hu hu1 hcut
  have hchild : ∀ i ∈ range d, E (G i) ≤
      (lossCoeff z (i+1)*clippedFirst m z (i+1))*S := by
    intro i hi
    change jointExpect (d+1) m m 0 z
      (fun l => q^(l 0)*(lossCoeff z (i+1)*(l (i+1):ℝ))) ≤ _
    have hmc := rootMarginal_eq_joint (d+1) (i+1) m (by
      have := mem_range.mp hi; omega) z q hz.le
      (fun x => lossCoeff z (i+1)*(x:ℝ))
    rw [hmc]
    rw [rootMarginal_scale (i+1) m z q (lossCoeff z (i+1)) hz.le]
    calc
      _ ≤ lossCoeff z (i+1)*(clippedFirst m z (i+1)*S) :=
        mul_le_mul_of_nonneg_left (actual_clipped_first (i+1) m z hz hz1) (hC _)
      _ = _ := by ring
  have hpw : ∀ l : ℕ → ℕ, W l*max 0 (meanLoss (d+1) z l-1) ≤
      U l+∑ i ∈ range d, G i l := by
    intro l
    have hsum : 0 ≤ ∑ i ∈ range d, lossCoeff z (i+1)*(l (i+1):ℝ) :=
      sum_nonneg (fun i _ => mul_nonneg (hC _) (Nat.cast_nonneg _))
    have hmax : max 0 (meanLoss (d+1) z l-1) ≤
        max 0 (lossCoeff z 0*(l 0:ℝ)-1)+
          ∑ i ∈ range d, lossCoeff z (i+1)*(l (i+1):ℝ) := by
      rw [meanLoss_split]
      exact max_le (add_nonneg (le_max_left _ _) hsum)
        (by linarith only [le_max_right 0 (lossCoeff z 0*(l 0:ℝ)-1)])
    have hh := mul_le_mul_of_nonneg_left hmax (pow_nonneg hq (l 0))
    change W l*max 0 (meanLoss (d+1) z l-1) ≤
        W l*(max 0 (lossCoeff z 0*(l 0:ℝ)-1)+
          ∑ i ∈ range d, lossCoeff z (i+1)*(l (i+1):ℝ)) at hh
    rw [mul_add, Finset.mul_sum] at hh
    exact hh
  have hsumE : E (fun l => U l+∑ i ∈ range d, G i l) =
      E U+∑ i ∈ range d, E (G i) := by
    dsimp only [E]
    rw [AggregateLoss.joint_add (d+1) m m 0 le_rfl z hz.le,
      OuterDependentMoments.joint_finset_sum (range d) (d+1) m m 0 le_rfl z hz.le G]
  have hpay := joint_mono_cap (d+1) m m 0 le_rfl z hz.le
    (fun l => W l*max 0 (meanLoss (d+1) z l-1))
    (fun l => U l+∑ i ∈ range d, G i l) (fun l _ => hpw l)
  change E (fun l => W l*max 0 (meanLoss (d+1) z l-1)) ≤
    E (fun l => U l+∑ i ∈ range d, G i l) at hpay
  rw [hsumE] at hpay
  have hfinal : E (fun l => W l*max 0 (meanLoss (d+1) z l-1)) ≤
      adverseBudget d m z t u*S := calc
    _ ≤ E U+∑ i ∈ range d, E (G i) := hpay
    _ ≤ rootAdverseBudget z t u*S+
        ∑ i ∈ range d, (lossCoeff z (i+1)*clippedFirst m z (i+1))*S :=
      add_le_add hroot (Finset.sum_le_sum hchild)
    _ = _ := by unfold adverseBudget; rw [add_mul, Finset.sum_mul]
  rw [joint_rootMass (d+1) m (by omega) z q hz.le]
  exact hfinal

/-- The endpoint directly matches the adverse sign at an integer
shift-one saddle.  The saddle identity is the explicit domain
condition of the large-tilt coverage, not an analytic premise. -/
theorem actual_adverse_at_saddle (d m k : ℕ) (z : ℝ) (t : ℕ) (u : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/3)
    (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hcut : lossCoeff z 0*((t:ℝ)+u) ≤ 1)
    (hk : (k:ℝ)=refMean (d+1) m z-1) :
    jointExpect (d+1) m m 0 z
      (fun l => polarQ z^(l 0)*max 0
        (-(refMean (d+1) m z-meanLoss (d+1) z l-(k:ℝ)))) ≤
      adverseBudget d m z t u*
        jointExpect (d+1) m m 0 z (fun l => polarQ z^(l 0)) := by
  have he : (fun l : ℕ → ℕ => polarQ z^(l 0)*max 0
        (-(refMean (d+1) m z-meanLoss (d+1) z l-(k:ℝ)))) =
      (fun l => polarQ z^(l 0)*max 0 (meanLoss (d+1) z l-1)) := by
    funext l
    rw [hk]
    congr 2
    ring
  rw [he]
  exact actual_weighted_adverse d m z t u hz hz1 hu hu1 hcut

end
end Swarm.BBFM7.FiniteStopLoss

#print axioms Swarm.BBFM7.FiniteStopLoss.actual_weighted_adverse
#print axioms Swarm.BBFM7.FiniteStopLoss.actual_adverse_at_saddle
