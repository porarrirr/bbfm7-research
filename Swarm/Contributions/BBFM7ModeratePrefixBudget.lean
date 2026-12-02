import Swarm.Contributions.BBFM7ModerateTailAggregate
import Swarm.Contributions.BBFM7SingleGeometricTransport

/-! The comparison law is finite even in the last (unbounded) row band.
Connect the existing momentBox to the literal prefix transport. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModeratePrefixBudget
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open SingleGeometricLedger SingleGeometricMoments SingleGeometricTransport
open MultiBitMoments ModerateTailPayment
noncomputable section
set_option maxHeartbeats 4000000

/-- Success of the actual rational evaluator gives a real finite-cap
mean/variance box. No stochastic comparison of variances is involved. -/
theorem momentBox_sound (r : ℚ) (cap : Option ℕ) (b : MomentBox) (K : ℕ)
    (hb : momentBox r cap = some b)
    (hK : ∀ N : ℕ, cap = some N → K = N) :
    (0 ≤ (r:ℝ) ∧ (r:ℝ) ≤ 1) ∧
    capMean (fun j => (r:ℝ)^j) K ≤ (b.meanHi:ℝ) ∧
    capVar (fun j => (r:ℝ)^j) K ≤ (b.varHi:ℝ) := by
  by_cases hr : 0 ≤ r ∧ r ≤ 1
  · have hr0 : 0 ≤ (r:ℝ) := by exact_mod_cast hr.1
    have hr1 : (r:ℝ) ≤ 1 := by exact_mod_cast hr.2
    refine ⟨⟨hr0,hr1⟩,?_⟩
    cases cap with
    | none =>
      by_cases hlt : r < 1
      · have he : b = ⟨0,up (r/(1-r)),up (r/(1-r)^2)⟩ := by
          simpa [momentBox,hr,hlt] using hb.symm
        subst b
        have hltR : (r:ℝ) < 1 := by exact_mod_cast hlt
        have hm := up_real (r/(1-r))
        have hv := up_real (r/(1-r)^2)
        push_cast at hm hv
        exact ⟨(geomMean_le_ratio _ K hr0 hltR).trans hm,
          (geomVar_le_ratio _ K hr0 hltR).trans hv⟩
      · simp [momentBox,hr,hlt] at hb
    | some N =>
      have hKN := hK N rfl
      subst K
      by_cases h1 : r = 1
      · subst r
        have he : b = ⟨(N:ℚ),(N:ℚ),0⟩ := by
          simpa [momentBox] using hb.symm
        subst b
        exact ⟨by simpa using (geom_one N).1.le,by simpa using (geom_one N).2.le⟩
      · have he : b = ⟨0,up (min (N:ℚ) (r/(1-r))),
            up (min ((N:ℚ)^2/4) (r/(1-r)^2))⟩ := by
          simpa [momentBox,hr,h1] using hb.symm
        subst b
        have hlt : r < 1 := lt_of_le_of_ne hr.2 h1
        have hltR : (r:ℝ) < 1 := by exact_mod_cast hlt
        have hm := up_real (min (N:ℚ) (r/(1-r)))
        have hv := up_real (min ((N:ℚ)^2/4) (r/(1-r)^2))
        rw [Rat.cast_min] at hm hv
        push_cast at hm hv
        exact ⟨(le_min (geomMean_le_cap _ N hr0 hr1)
            (geomMean_le_ratio _ N hr0 hltR)).trans hm,
          (le_min (geomVar_le_cap _ N hr0 hr1)
            (geomVar_le_ratio _ N hr0 hltR)).trans hv⟩
  · simp [momentBox,hr] at hb

/-- Actual single-stage survival ratio lies below the evaluator's rho.
It is not assumed to be independent of the preceding lags. -/
theorem row_ratio_upper (lo hi : ℚ) (z : ℝ) (i : ℕ)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hz : 0 < z) (hz1 : z ≤ 1) :
    rho (levelTilt i z) ≤ ((row lo hi i).rho:ℝ) := by
  let r := row lo hi i
  let t := levelTilt i z
  let p := SmallTilt.prob t
  have hT := levelTilt_range i z hz hz1
  have h := row_tail_bounds lo hi z i hl hzl hzh hz hz1
  have hp : (r.p:ℝ) ≤ p := h.2.1
  have hhalf : p ≤ 1/2 := AllTiltDisplacement.prob_half t hT.1 hT.2
  have hv : (r.v:ℝ) ≤ (r.p:ℝ)*(1-(r.p:ℝ)) := by
    change (down (r.p*(1-r.p)):ℝ) ≤ _
    have h' := down_real (r.p*(1-r.p))
    push_cast at h'
    exact h'
  have hvp : (r.p:ℝ)*(1-(r.p:ℝ)) ≤ p*(1-p) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp)
      (show 0 ≤ 1-(r.p:ℝ)-p by linarith)]
  have hR : 1-2*(r.v:ℝ) ≤ (r.rho:ℝ) := by
    change _ ≤ (up (1-2*r.v):ℝ)
    have h' := up_real (1-2*r.v)
    push_cast at h'
    exact h'
  have he : 1-rho t = 2*p*(1-p) := SmallTilt.rho_prob t hT.1
  change rho t ≤ (r.rho:ℝ)
  linarith only [hv,hvp,hR,he]

def prefixRatio (lo hi : ℚ) (h i : ℕ) : ℝ :=
  if i<h then ((row lo hi i).rho:ℝ) else 1

def prefixWeight (lo hi : ℚ) (h i : ℕ) : ℝ :=
  if i<h then ((row lo hi i).B:ℝ) else 0

lemma varUpper_nonneg (h : ℕ) (C v : ℕ → ℝ)
    (hv : ∀ i<h, 0 ≤ v i) : 0 ≤ varUpper h C v := by
  induction h generalizing C v with
  | zero => simp [varUpper]
  | succ h ih =>
    rw [varUpper]
    exact add_nonneg (ih _ _ (fun i hi => hv (i+1) (by omega)))
      (mul_nonneg (sq_nonneg _) (hv 0 (by omega)))

/-- Both adverse prefix payoffs of the actual source are bounded by
the finite comparison moments read from the unchanged row boxes.
For a last-band cap=None the comparison still has cap m/2^i. -/
theorem actual_prefix_payoffs (h d m : ℕ) (U : Option ℕ)
    (lo hi : ℚ) (z S : ℝ) (b : ℕ → MomentBox)
    (hh : h ≤ d) (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z)
    (hzh : z ≤ (hi:ℝ)) (hz : 0 < z) (hz1 : z ≤ 1)
    (hU : ∀ N : ℕ, U = some N → m ≤ N)
    (hb : ∀ i<h, momentBox (row lo hi i).rho
      (U.map (fun N => N/2^i)) = some (b i)) :
    let _R := prefixRatio lo hi h
    let C := prefixWeight lo hi h
    let mu := meanUpper h C (fun i => (b i).meanHi)
    let v := varUpper h C (fun i => (b i).varHi)
    0 ≤ v ∧
    jointExpect d m m 0 z (fun l => (max 0 (meanLoss h z l-S))^2) ≤
      v+(max 0 (mu-S))^2 ∧
    jointExpect d m m 0 z (fun l => max 0 (meanLoss h z l-S)) ≤
      (Real.sqrt (v+(mu-S)^2)+mu-S)/2 := by
  let R := prefixRatio lo hi h
  let C := prefixWeight lo hi h
  let mu := meanUpper h C (fun i => (b i).meanHi)
  let v := varUpper h C (fun i => (b i).varHi)
  let K := U.getD m
  let T : ℕ → ℕ → ℝ := fun i j => R i^j
  have hmK : m ≤ K := by
    cases U with
    | none => exact le_rfl
    | some N => exact hU N rfl
  have hbox (i : ℕ) (hi' : i<h) :=
    momentBox_sound (row lo hi i).rho (U.map (fun N => N/2^i)) (b i) (K/2^i)
      (hb i hi') (by
        intro N hN
        cases U with
        | none => simp at hN
        | some U =>
          simpa [K] using (Option.some.inj hN))
  have hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1 := by
    intro i
    by_cases hi' : i<h
    · rw [show R i = ((row lo hi i).rho:ℝ) by simp [R,prefixRatio,hi']]
      exact (hbox i hi').1
    · simp [R,prefixRatio,hi']
  have hR : ∀ i, rho (levelTilt i z) ≤ R i := by
    intro i
    by_cases hi' : i<h
    · rw [show R i = ((row lo hi i).rho:ℝ) by simp [R,prefixRatio,hi']]
      exact row_ratio_upper lo hi z i hl hzl hzh hz hz1
    · rw [show R i = 1 by simp [R,prefixRatio,hi']]
      exact (rho_lt_one _ (levelTilt_range i z hz hz1).1).le
  have hC : ∀ i, 0 ≤ C i := by
    intro i
    by_cases hi' : i<h
    · rw [show C i = ((row lo hi i).B:ℝ) by simp [C,prefixWeight,hi']]
      exact (ModerateNormalizedSuffix.weight_bounds i z hz hz1).1.trans
        (row_tail_bounds lo hi z i hl hzl hzh hz hz1).2.2.2
    · simp [C,prefixWeight,hi']
  have hW : ∀ i<h, lossWeight z i ≤ C i := by
    intro i hi'
    rw [show C i = ((row lo hi i).B:ℝ) by simp [C,prefixWeight,hi']]
    exact (row_tail_bounds lo hi z i hl hzl hzh hz hz1).2.2.2
  have hT : TailOK T := fun i =>
    ⟨by simp [T],fun j => pow_nonneg (hr i).1 j,
      geom_tail_antitone (R i) (hr i).1 (hr i).2⟩
  have hmuBox : ∀ i<h, capMean (T i) (K/2^i) ≤ ((b i).meanHi:ℝ) := by
    intro i hi'
    simpa only [T,R,prefixRatio,ite_eq_left hi'] using (hbox i hi').2.1
  have hvBox : ∀ i<h, capVar (T i) (K/2^i) ≤ ((b i).varHi:ℝ) := by
    intro i hi'
    simpa only [T,R,prefixRatio,ite_eq_left hi'] using (hbox i hi').2.2
  have hmu : rewardMean h K T C ≤ mu := rewardMean_le_upper h K T C _ hC hmuBox
  have hv : rewardVar h K T C ≤ v := rewardVar_le_upper h K T C _ hvBox
  have hv0 : 0 ≤ v := varUpper_nonneg h C _ (fun i hi' =>
    (geomVar_nonneg (R i) (K/2^i) (hr i).1 (hr i).2).trans (hvBox i hi'))
  have hp := actual_prefix_le_dom h d m K z R C hh hmK hz hr hR hC hW
    (fun y => (max 0 (y-S))^2) (positive_sq_monotone S)
  have hsq : jointExpect d m m 0 z (fun l => (max 0 (meanLoss h z l-S))^2) ≤
      v+(max 0 (mu-S))^2 := by
    exact hp.trans ((dom_positive_sq h K T C S hT).trans
      (add_le_add hv (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl (sub_le_sub_right hmu S)) 2)))
  refine ⟨hv0,hsq,?_⟩
  let t := Real.sqrt (v+(mu-S)^2)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htSq : t^2 = v+(mu-S)^2 := Real.sq_sqrt (by positivity)
  by_cases ht : t=0
  · have hvs : v+(mu-S)^2=0 := by rw [← htSq,ht]; norm_num
    have hms : mu=S := by nlinarith only [hvs,hv0,sq_nonneg (mu-S)]
    have hvz : v=0 := by rw [hms,sub_self] at hvs; simpa using hvs
    have hsq0 : jointExpect d m m 0 z (fun l => (max 0 (meanLoss h z l-S))^2) ≤ 0 := by
      simpa only [hvz,hms,sub_self,max_self,zero_pow (by norm_num : 2≠0),add_zero] using hsq
    have hfirst := OuterDependentMoments.joint_expect_le_sqrt_sq d m m 0 le_rfl z hz.le
      (fun l => max 0 (meanLoss h z l-S))
    have hzero := Real.sqrt_le_sqrt hsq0
    rw [Real.sqrt_zero] at hzero
    change _ ≤ (t+mu-S)/2
    rw [ht,hms]
    simpa using hfirst.trans hzero
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hmono : Monotone (fun y : ℝ => max 0 (y-S)) :=
      fun _ _ h' => max_le_max le_rfl (sub_le_sub_right h' S)
    have hp' := actual_prefix_le_dom h d m K z R C hh hmK hz hr hR hC hW
      (fun y => max 0 (y-S)) hmono
    exact hp'.trans (dom_positive_first_upper h K T C S mu v t hT hmu hv htpos htSq.ge)

end
#print axioms momentBox_sound
#print axioms row_ratio_upper
#print axioms actual_prefix_payoffs
end Swarm.BBFM7.ModeratePrefixBudget
