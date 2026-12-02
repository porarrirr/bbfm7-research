import Swarm.Contributions.BBFM7ModerateMeshFreePhase

/-! No interval cells on the exterior arc: keep only the literal root
Bernoulli factors and charge the actual root lag by its audited MGF. -/
open Polynomial Finset BinaryResearch
open scoped BigOperators
namespace Swarm.BBFM7.ModerateMeshFree
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
noncomputable section

def rootWeight (z : ℝ) (a : ℝ × ℝ) : ℝ := if a = (probability z,1) then 1 else 0

lemma rootWeight_nonneg (z : ℝ) (a : ℝ × ℝ) : 0 ≤ rootWeight z a := by
  unfold rootWeight
  split_ifs <;> norm_num

lemma root_count (d m : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    2*((m-l 0:ℕ):ℝ) ≤
      bitSum (rootWeight z) (actualBits (d+1) m z l) := by
  let f : ℕ → ℝ := fun i =>
    ((2*(levelRow i m-l i):ℕ):ℝ) *
      rootWeight z (probability (levelTilt i z),(2:ℝ)^i) +
      (l i:ℝ)*rootWeight z (probability ((levelTilt i z)^2),2*(2:ℝ)^i)
  rw [actual_bitSum]
  change _ ≤ ∑ i ∈ range (d+1), f i
  have h := Finset.single_le_sum
    (f := f) (fun i (_ : i ∈ range (d+1)) =>
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (rootWeight_nonneg _ _))
        (mul_nonneg (Nat.cast_nonneg _) (rootWeight_nonneg _ _)))
    (show 0 ∈ range (d+1) by simp)
  have h0 : 2*((m-l 0:ℕ):ℝ) ≤ f 0 := by
    dsimp [f,levelRow,levelTilt]
    norm_num [rootWeight,Nat.cast_mul]
  exact h0.trans h

lemma rotated_abs_le_retained (bs : List (ℝ × ℝ)) (theta k : ℝ)
    (hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1) :
    |rotated bs theta k| ≤ retained 0 (factors bs theta) := by
  let fs := factors bs theta
  let phi := (bitsMean bs-k)*theta
  have hv : ∀ f ∈ fs, Valid f := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact valid_bernoulli a.1 (a.2*theta) (hp a ha).1 (hp a ha).2
  have hfold := valid_fold fs hv
  have hcf := complex_fold fs
  have hdf := damp_fold fs
  change |Real.cos phi*((fs.map toComplex).prod).re -
    Real.sin phi*((fs.map toComplex).prod).im| ≤ retained 0 fs
  rw [← hcf,← hdf]
  change |Real.cos phi*(RetainedFourier.fold fs).re -
    Real.sin phi*(RetainedFourier.fold fs).im| ≤ (RetainedFourier.fold fs).damp
  have hcs : (Real.cos phi*(RetainedFourier.fold fs).re -
      Real.sin phi*(RetainedFourier.fold fs).im)^2 ≤
      (Real.cos phi^2+Real.sin phi^2)*
        ((RetainedFourier.fold fs).re^2+(RetainedFourier.fold fs).im^2) := by
    nlinarith only [sq_nonneg (Real.cos phi*(RetainedFourier.fold fs).im+
      Real.sin phi*(RetainedFourier.fold fs).re)]
  rw [Real.cos_sq_add_sin_sq,one_mul] at hcs
  exact abs_le_of_sq_le_sq (hcs.trans hfold.2.1) hfold.1

lemma root_angular (z theta : ℝ) (hz : 1/3 ≤ z) (hz1 : z ≤ 1)
    (ht : 1/8 ≤ theta) (htp : theta ≤ Real.pi) :
    1/1024 ≤ variance (probability z)*(1-Real.cos theta) := by
  have hcos := cosine_low (1/8:ℝ) (by norm_num)
  have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1/8) htp ht
  have h1 : (9/1280:ℝ) ≤ 1-Real.cos theta := by linarith only [hcos,hmono]
  have h2 := root_variance z hz hz1
  have h := mul_le_mul h2 h1 (by norm_num : (0:ℝ) ≤ 9/1280)
    (by linarith : 0 ≤ variance (probability z))
  norm_num at h
  linarith only [h]

theorem high_path (d m k : ℕ) (z theta : ℝ)
    (hz : 1/3 ≤ z) (hz1 : z ≤ 1) (ht : 1/8 ≤ theta) (htp : theta ≤ Real.pi)
    (l : ℕ → ℕ) (hc : CapOK (d+1) m l) :
    |(centerFactor k theta * charProduct (d+1) m z (centeredPoint z theta) l).re| ≤
      Real.exp (-(m:ℝ)/1024) +
      Real.exp (-(m:ℝ)/16)*Real.exp (prob z*(l 0:ℝ)/2) := by
  let bs := actualBits (d+1) m z l
  have hp := actual_probs d m z l (by linarith) hz1 hc
  have hw : ∀ a ∈ bs, rootWeight z a ≤ 1 ∧
      (bernoulli a.1 (a.2*theta)).damp ≤
        Real.exp (-(1/1024:ℝ)*rootWeight z a) := by
    intro a ha
    by_cases he : a = (probability z,1)
    · subst a
      simp only [rootWeight,ite_true,le_refl,true_and,one_mul,bernoulli]
      apply Real.exp_le_exp.mpr
      have h := root_angular z theta hz hz1 ht htp
      linarith only [h]
    · have hv := variance_nonneg' _ (hp a ha).1 (hp a ha).2
      simp only [rootWeight,he,ite_false,mul_zero,Real.exp_zero,bernoulli]
      refine ⟨by norm_num,Real.exp_le_one_iff.mpr ?_⟩
      exact neg_nonpos.mpr (mul_nonneg hv (sub_nonneg.mpr (Real.cos_le_one _)))
  have hret := retained_weight_payment bs theta (1/1024) 1
    (by norm_num) (by norm_num) (rootWeight z) hp hw 0
  simp only [Nat.cast_zero,zero_mul,sub_zero] at hret
  change retained 0 (factors bs theta) ≤
    Real.exp (-(1/1024:ℝ)*bitSum (rootWeight z) bs) at hret
  have hcount := root_count d m z l
  have hrot := rotated_abs_le_retained bs theta (k:ℝ) hp
  have hbase : |(centerFactor k theta * charProduct (d+1) m z
      (centeredPoint z theta) l).re| ≤ Real.exp (-(1/1024:ℝ)*2*((m-l 0:ℕ):ℝ)) := by
    rw [actual_rotated _ _ _ _ _ _ (by linarith : 0 ≤ z) hc]
    refine hrot.trans (hret.trans ?_)
    apply Real.exp_le_exp.mpr
    linarith only [hcount]
  have hl : l 0 ≤ m := by simpa using hc 0 (by omega)
  have hcast : ((m-l 0:ℕ):ℝ) = (m:ℝ)-(l 0:ℝ) := Nat.cast_sub hl
  rw [hcast] at hbase
  by_cases hgood : 2*l 0 ≤ m
  · have hgood' : 2*(l 0:ℝ) ≤ m := by exact_mod_cast hgood
    have h := Real.exp_le_exp.mpr (show
      -(1/1024:ℝ)*2*((m:ℝ)-(l 0:ℝ)) ≤ -(m:ℝ)/1024 by linarith)
    exact (hbase.trans h).trans (le_add_of_nonneg_right (by positivity))
  · have hbad : (m:ℝ) < 2*(l 0:ℝ) := by exact_mod_cast (lt_of_not_ge hgood)
    have hprob : 1/4 ≤ prob z := (prob_bounds_quarter z hz hz1).1
    have hpay : 0 ≤ -(m:ℝ)/16+prob z*(l 0:ℝ)/2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg (l 0)),hbad]
    have hE : 1 ≤ Real.exp (-(m:ℝ)/16)*Real.exp (prob z*(l 0:ℝ)/2) := by
      rw [← Real.exp_add,← Real.exp_zero]
      exact Real.exp_le_exp.mpr hpay
    have h1 : Real.exp (-(1/1024:ℝ)*2*((m:ℝ)-(l 0:ℝ))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hh : (l 0:ℝ) ≤ m := by exact_mod_cast hl
      linarith
    exact (hbase.trans (h1.trans hE)).trans (le_add_of_nonneg_left (by positivity))

theorem actual_high_phase (d m k : ℕ) (z theta : ℝ)
    (hz : 1/3 ≤ z) (hz1 : z ≤ 1) (ht : 1/8 ≤ theta) (htp : theta ≤ Real.pi) :
    |jointPhase (d+1) m z k theta| ≤ 4*Real.exp (-(m:ℝ)/1024) := by
  let E := jointExpect (d+1) m m 0 z
  let a := Real.exp (-(m:ℝ)/1024)
  let b := Real.exp (-(m:ℝ)/16)
  let f : (ℕ → ℕ) → ℝ := fun l => Real.exp (prob z*(l 0:ℝ)/2)
  have hz0 : 0 < z := by linarith
  have hh := joint_abs_cap (d+1) m z hz0.le
    (fun l => (centerFactor k theta * charProduct (d+1) m z (centeredPoint z theta) l).re)
    (fun l => a+b*f l) (fun l hc => high_path d m k z theta hz hz1 ht htp l hc)
  have he : (fun l => a+b*f l) = (fun l => b*f l+0*f l+a) := by funext l; ring
  rw [he,joint_linear _ _ _ _ le_rfl z hz0.le] at hh
  simp only [zero_mul,add_zero] at hh
  have hM : E f ≤ 3 := by
    change jointExpect (d+1) m m 0 z (fun l => Real.exp (prob z*(l 0:ℝ)/2)) ≤ 3
    rw [joint_marginal (d+1) 0 m m 0 (by omega) le_rfl z hz0.le
      (fun n => Real.exp (prob z*(n:ℝ)/2))]
    have hm := actual_scaled_lag_mgf 0 m 0 z hz0 hz1
    simpa only [levelTilt] using hm
  have hba : b ≤ a := by
    apply Real.exp_le_exp.mpr
    have hm0 : 0 ≤ (m:ℝ) := by positivity
    linarith only [hm0]
  have hb0 : 0 ≤ b := Real.exp_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hM hb0
  change |jointPhase (d+1) m z k theta| ≤ 4*a
  change |jointPhase (d+1) m z k theta| ≤ b*E f+a at hh
  linarith only [hh,hmul,hba]

#print axioms actual_high_phase
end
end Swarm.BBFM7.ModerateMeshFree
