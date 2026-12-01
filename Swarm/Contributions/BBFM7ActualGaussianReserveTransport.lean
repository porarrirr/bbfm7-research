import Swarm.Contributions.BBFM7ActualRescaledGaussian

/-! Actual source Gaussian integral with automatic reserve selection.
The positive variance displacement is bounded before expectation,
using the verified finite lag marginal and the exact floor capacity.
No assumed variance reserve or independent lag law is needed by the
automatic endpoint. -/
open Finset MeasureTheory Set
open scoped BigOperators

namespace Swarm.BBFM7.ActualRescaledGaussian
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ExactShiftedGaussian ActualGaussianIntegral

noncomputable section
set_option maxHeartbeats 2000000

lemma prob_pos' (z : ℝ) (hz : 0 < z) : 0 < probability z := by
  unfold probability; positivity

lemma var_pos' (z : ℝ) (hz : 0 < z) : 0 < variance (probability z) := by
  have hp : probability z < 1 := by
    unfold probability
    exact (div_lt_iff₀ (show 0 < 1+z by positivity)).2 (by linarith)
  unfold variance
  exact mul_pos (prob_pos' z hz) (sub_pos.mpr hp)

lemma refVariance_pos' (d m : ℕ) (z : ℝ) (hd : 0 < d) (hm : 0 < m)
    (hz : 0 < z) (hz1 : z ≤ 1) : 0 < refVariance d m z := by
  let g := fun i : ℕ => 2*(levelRow i m:ℝ)*((2:ℝ)^i)^2*
      variance (probability (levelTilt i z))
  have hterm : ∀ i ∈ range d, 0 ≤ g i := by
    intro i _
    have hv := var_pos' _ (levelTilt_range i z hz hz1).1
    dsimp [g]
    positivity
  have hr : g 0 ≤ ∑ i ∈ range d, g i :=
    Finset.single_le_sum hterm (mem_range.mpr hd)
  have hp : 0 < g 0 := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hv := var_pos' z hz
    simp only [g,levelRow,levelTilt,pow_zero,one_pow,mul_one]
    positivity
  exact hp.trans_le hr

lemma reserve_pos' (d m : ℕ) (z : ℝ) (hd : 0 < d) (hm : 0 < m)
    (hz : 0 < z) (hz1 : z ≤ 1) : 0 < varianceReserve d m z := by
  let g := fun i : ℕ => (levelRow i m:ℝ)*((2:ℝ)^i)^2*
      min (2*variance (probability (levelTilt i z)))
        (4*variance (probability ((levelTilt i z)^2)))
  have hterm : ∀ i ∈ range d, 0 ≤ g i := by
    intro i _
    have hv := var_pos' _ (levelTilt_range i z hz hz1).1
    have hv' := var_pos' _ (sq_pos_of_pos (levelTilt_range i z hz hz1).1)
    have hmin : 0 ≤ min (2*variance (probability (levelTilt i z)))
        (4*variance (probability ((levelTilt i z)^2))) :=
      le_min (by positivity) (by positivity)
    dsimp [g]
    positivity
  have hr : g 0 ≤ ∑ i ∈ range d, g i :=
    Finset.single_le_sum hterm (mem_range.mpr hd)
  have hp : 0 < g 0 := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hv := var_pos' z hz
    have hv' := var_pos' (z^2) (sq_pos_of_pos hz)
    have hmin : 0 < min (2*variance (probability z))
        (4*variance (probability (z^2))) :=
      lt_min (by positivity) (by positivity)
    simp only [g,levelRow,levelTilt,pow_zero,one_pow,mul_one]
    positivity
  exact hp.trans_le hr

/-- The scalar ledger may use any smaller c, but no reserve
hypothesis is needed if this literal value is selected. -/
def reserveScale (d m : ℕ) (z : ℝ) : ℝ :=
  min 1 ((25/16)*varianceReserve d m z/refVariance d m z)

theorem reserveScale_spec (d m : ℕ) (z : ℝ) (hd : 0 < d) (hm : 0 < m)
    (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < reserveScale d m z ∧ reserveScale d m z ≤ 1 ∧
      (16/25)*reserveScale d m z*refVariance d m z ≤ varianceReserve d m z := by
  have hV := refVariance_pos' d m z hd hm hz hz1
  have hR := reserve_pos' d m z hd hm hz hz1
  let c := reserveScale d m z
  have hc : c ≤ (25/16)*varianceReserve d m z/refVariance d m z := min_le_right _ _
  have hmul := (le_div_iff₀ hV).1 hc
  refine ⟨lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  change (16/25)*c*refVariance d m z ≤ _
  linarith only [hmul]

def lagCap (m : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  min (3/(2*probability (levelTilt i z))) (levelRow i m:ℝ)

def varCoeff (z : ℝ) (i : ℕ) : ℝ :=
  ((2:ℝ)^i)^2*(4*variance (probability ((levelTilt i z)^2))-
    2*variance (probability (levelTilt i z)))

def positiveVarBudget (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, max 0 (varCoeff z i)*lagCap m z i

def lossSquare (d m k : ℕ) (z : ℝ) : ℝ :=
  jointExpect d m m 0 z (fun l => (refMean d m z-(k:ℝ)-meanLoss d z l)^2)

/-- Both bounds are proved on the literal marginal, so taking
their minimum does not rely on path independence. -/
theorem joint_lag_cap (d i m : ℕ) (z : ℝ) (hi : i < d)
    (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m m 0 z (fun l => (l i:ℝ)) ≤ lagCap m z i := by
  let p := probability (levelTilt i z)
  have hp : 0 < p := prob_pos' _ (levelTilt_range i z hz hz1).1
  have h := (AllTiltDisplacement.actual_scaled_lag_moments i m 0 z hz hz1).1
  change pathExpect i m m 0 z (fun j => p*(j:ℝ)) ≤ 3/2 at h
  rw [←joint_marginal d i m m 0 hi le_rfl z hz.le,
    joint_scale d m m 0 le_rfl z hz.le] at h
  have h1 : jointExpect d m m 0 z (fun l => (l i:ℝ)) ≤ 3/(2*p) := by
    apply (le_div_iff₀ (show 0 < 2*p by positivity)).2
    nlinarith only [h]
  have h2 := joint_mono_cap d m m 0 le_rfl z hz.le
    (fun l => (l i:ℝ)) (fun _ => (levelRow i m:ℝ)) (by
      intro l hl
      rw [levelRow_div]
      exact_mod_cast hl i hi)
  rw [joint_const d m m 0 le_rfl z hz.le] at h2
  exact le_min h1 h2

/-- Correctly handles the positive part of variance displacement:
the maximum is paid pointwise before averaging. In particular this
does NOT replace E[max(0,X)] by max(0,E[X]). -/
theorem actual_positive_variance_budget (d m : ℕ) (z : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m m 0 z (fun l => max 0 (varShift d z l)) ≤
      positiveVarBudget d m z := by
  let g : ℕ → (ℕ → ℕ) → ℝ := fun i l => max 0 (varCoeff z i)*(l i:ℝ)
  have hpw : ∀ l : ℕ → ℕ, max 0 (varShift d z l) ≤ ∑ i ∈ range d, g i l := by
    intro l
    apply max_le
    · exact sum_nonneg (fun i _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    · unfold varShift
      exact sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (le_max_right 0 (varCoeff z i)) (Nat.cast_nonneg _))
  have h := joint_mono_cap d m m 0 le_rfl z hz.le _ _ (fun l _ => hpw l)
  rw [OuterDependentMoments.joint_finset_sum (range d) d m m 0 le_rfl z hz.le g] at h
  apply h.trans
  unfold positiveVarBudget
  apply sum_le_sum
  intro i hi
  change jointExpect d m m 0 z (fun l => max 0 (varCoeff z i)*(l i:ℝ)) ≤ _
  rw [joint_scale d m m 0 le_rfl z hz.le]
  exact mul_le_mul_of_nonneg_left (joint_lag_cap d i m z (mem_range.mp hi) hz hz1)
    (le_max_left _ _)

def gaussianBracket (d m k : ℕ) (z c : ℝ) : ℝ :=
  1-(3/2)*(1/c-1+positiveVarBudget d m z/(c*refVariance d m z))-
    (8/5)*lossSquare d m k z/(c*refVariance d m z)

/-- Literal Gaussian main integral, valid with a certified real
cell scale c, regardless of the shape of the underlying lag law.
The variance budget is explicit and finite, and the sole remaining
stochastic cost is the exact source-centered square itself. -/
theorem actual_gaussian_at_scale (d m k : ℕ) (z c : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hV : 0 < refVariance d m z)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hreserve : (16/25)*c*refVariance d m z ≤ varianceReserve d m z) :
    Real.sqrt (Real.pi/2)/(c*Real.sqrt c)*gaussianBracket d m k z c ≤
      ∫ s : ℝ in Ioi 0, normalizedCurve d m z (refVariance d m z) k s := by
  let V := refVariance d m z
  let A := fun l => max ((16/25)*c) (normalizedA d m z V l)
  let B := normalizedB d m z V k
  let E := jointExpect d m m 0 z
  let f := fun s l => gc (A l/2) (B l) 2 s
  let K := Real.sqrt (Real.pi/2)/(c*Real.sqrt c)
  let X := fun l => max 0 (varShift d z l)
  let Y := fun l => (refMean d m z-(k:ℝ)-meanLoss d z l)^2
  let C := 1-(3/2)*(1/c-1)
  let J := c*V
  have hJ : 0 < J := by dsimp [J]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha (l : ℕ → ℕ) : (16/25)*c ≤ A l := le_max_left _ _
  have hcap (l : ℕ → ℕ) (hl : CapOK d m l) : A l = normalizedA d m z V l := by
    apply max_eq_right
    apply (le_div_iff₀ hV).2
    exact hreserve.trans (actual_variance_ge_reserve d m z l hl)
  have hfin (l : ℕ → ℕ) : Integrable (fun s => f s l)
      (volume.restrict (Ioi (0:ℝ))) := by
    have hp : 0 < A l/2 := by
      have h := ha l
      linarith
    exact (gc_integrable hp (B l) 2).integrableOn
  have hj := joint_integral d m m 0 z (volume.restrict (Ioi (0:ℝ))) f hfin
  have he (s : ℝ) : E (f s) = normalizedCurve d m z V k s := by
    unfold normalizedCurve
    apply le_antisymm
    · apply joint_mono_cap d m m 0 le_rfl z hz.le
      intro l hl
      change gc (A l/2) (B l) 2 s ≤ _
      rw [hcap l hl]
    · apply joint_mono_cap d m m 0 le_rfl z hz.le
      intro l hl
      change _ ≤ gc (A l/2) (B l) 2 s
      rw [hcap l hl]
  have hC0 : 0 ≤ 1/c-1 := by
    have h := (le_div_iff₀ hc).2 (show 1*c ≤ 1 by linarith)
    linarith only [h]
  have hpoint (l : ℕ → ℕ) (hl : CapOK d m l) :
      K*((-(3/2)/J)*X l+(-(8/5)/J)*Y l+C) ≤
        ∫ s : ℝ in Ioi 0, f s l := by
    have h := rescaled_integral_plane (A l) (B l) c hc (ha l)
    have hA : A l/c-1=1/c-1+varShift d z l/J := by
      rw [hcap l hl,normalizedA,actual_variance d m z l hl]
      change (V+varShift d z l)/V/c-1=_
      dsimp [J]
      have hvne : V ≠ 0 := by
        dsimp [V]
        exact hV.ne'
      rw [add_div, div_self hvne]
      ring
    have hB : (B l)^2/c=Y l/J := by
      unfold B normalizedB
      rw [actual_mean d m z l hl,div_pow,Real.sq_sqrt hV.le]
      dsimp [Y,J]
      field_simp [hc.ne',hV.ne']
      dsimp [V]
      rw [mul_div_cancel_left₀ _ hV.ne']
      ring
    have hmax : max 0 (A l/c-1) ≤ 1/c-1+X l/J := by
      rw [hA]
      apply max_le (add_nonneg hC0 (div_nonneg (le_max_left _ _) hJ.le))
      exact add_le_add_right
        (div_le_div_of_nonneg_right (le_max_right 0 (varShift d z l)) hJ.le) _
    rw [hB] at h
    change K*(1-(3/2)*max 0 (A l/c-1)-(8/5)*(Y l/J)) ≤ _ at h
    have hinner : (-(3/2)/J)*X l+(-(8/5)/J)*Y l+C ≤
        1-(3/2)*max 0 (A l/c-1)-(8/5)*(Y l/J) := by
      dsimp [C]
      linarith only [hmax,show (-(3/2)/J)*X l=-(3/2)*(X l/J) by ring,
        show (-(8/5)/J)*Y l=-(8/5)*(Y l/J) by ring]
    exact (mul_le_mul_of_nonneg_left hinner hK).trans h
  have h := joint_mono_cap d m m 0 le_rfl z hz.le _ _ hpoint
  rw [joint_scale d m m 0 le_rfl z hz.le,
    joint_linear d m m 0 le_rfl z hz.le X Y (-(3/2)/J) (-(8/5)/J) C,←hj.2] at h
  change K*((-(3/2)/J)*E X+(-(8/5)/J)*E Y+C) ≤ ∫ s : ℝ in Ioi 0, E (f s) at h
  have hvar : E X ≤ positiveVarBudget d m z := actual_positive_variance_budget d m z hz hz1
  have hvar' := mul_le_mul_of_nonpos_left hvar
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-(3/2):ℝ) ≤ 0) hJ.le)
  have hbr : gaussianBracket d m k z c ≤ (-(3/2)/J)*E X+(-(8/5)/J)*E Y+C := by
    unfold gaussianBracket lossSquare
    change 1-(3/2)*(1/c-1+positiveVarBudget d m z/J)-(8/5)*E Y/J ≤ _
    dsimp [C]
    ring_nf at hvar' ⊢
    linarith only [hvar']
  have hfinal := (mul_le_mul_of_nonneg_left hbr hK).trans h
  simpa only [he,K,V] using hfinal

/-- Fully automatic literal Gaussian lower bound, including positivity
and reserve choice. In particular, no variance-displacement,
independence, integrability, or reserve assumption is an argument. -/
theorem actual_gaussian_automatic (d m k : ℕ) (z : ℝ)
    (hd : 0 < d) (hm : 0 < m) (hz : 0 < z) (hz1 : z ≤ 1) :
    let c := reserveScale d m z
    Real.sqrt (Real.pi/2)/(c*Real.sqrt c)*gaussianBracket d m k z c ≤
      ∫ s : ℝ in Ioi 0, normalizedCurve d m z (refVariance d m z) k s := by
  dsimp only
  obtain ⟨hc,hc1,hreserve⟩ := reserveScale_spec d m z hd hm hz hz1
  exact actual_gaussian_at_scale d m k z (reserveScale d m z) hz hz1
    (refVariance_pos' d m z hd hm hz hz1) hc hc1 hreserve

end
end Swarm.BBFM7.ActualRescaledGaussian

#print axioms Swarm.BBFM7.ActualRescaledGaussian.actual_positive_variance_budget
#print axioms Swarm.BBFM7.ActualRescaledGaussian.actual_gaussian_automatic
