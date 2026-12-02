import Swarm.Contributions.BBFM7RootWeightedTaylor
import Swarm.Contributions.BBFM7RootTiltedSignedLaw

/-!
Signed comparison on the original numerator itself, using one common
root-tilted weight for the phase-square deficit and Taylor error.
The actual variance sign is the elementary merge inequality also
used in #445. There is no good/bad path event.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.RootTiltedSigned

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open RetainedFourier.SourceTaylor

noncomputable section
set_option maxHeartbeats 4000000

private lemma merge_variance_le (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/3) :
    4*variance (probability (x^2)) ≤ 2*variance (probability x) := by
  rw [logistic_variance _ (sq_nonneg x),logistic_variance _ hx]
  have hx2 : x^2 ≤ (1/9:ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (add_nonneg hx (by norm_num : 0 ≤ (1:ℝ)/3))]
  have hx3 : x^3 ≤ (1/27:ℝ) := calc
    x^3 = x^2*x := by ring
    _ ≤ (1/9:ℝ)*(1/3) := mul_le_mul hx2 hu hx (by norm_num)
    _ = _ := by norm_num
  have hp : 2*x*(1+x)^2 ≤ (1+x^2)^2 := by
    nlinarith only [hu,hx2,hx3,sq_nonneg (x^2)]
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*x by positivity)
  calc
    4*(x^2/(1+x^2)^2) = (4*x^2)/(1+x^2)^2 := by ring
    _ ≤ (2*x)/(1+x)^2 := (div_le_div_iff₀ (by positivity)
        (by positivity)).2 (by nlinarith only [hh])
    _ = 2*(x/(1+x)^2) := by ring

private lemma level_third (i : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hu : z ≤ 1/3) : 0 ≤ levelTilt i z ∧ levelTilt i z ≤ 1/3 := by
  induction i generalizing z with
  | zero => exact ⟨hz,hu⟩
  | succ i ih =>
    rw [levelTilt]
    apply ih _ (sq_nonneg z)
    nlinarith only [mul_nonneg hz (sub_nonneg.mpr hu),hu]

theorem actual_variance_nonincrease (d m : ℕ) (z : ℝ)
    (l : ℕ → ℕ) (hz : 0 ≤ z) (hu : z ≤ 1/3) (hc : CapOK d m l) :
    bitsVariance (actualBits d m z l) ≤ refVariance d m z := by
  rw [actual_variance d m z l hc]
  have h : varShift d z l ≤ 0 := by
    unfold varShift
    apply Finset.sum_nonpos
    intro i hi
    obtain ⟨h0,h1⟩ := level_third i z hz hu
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (sub_nonpos.mpr (merge_variance_le _ h0 h1))) (Nat.cast_nonneg _)
  linarith only [h]

private lemma tail_group_eq (d m : ℕ) (z w theta B : ℝ)
    (l r : ℕ → ℕ) :
    groupTotal theta B (layers d m z w l) =
      groupTotal theta B (layers d m z w r) := by
  induction d generalizing m z w l r with
  | zero => rfl
  | succ d ih =>
    change (m:ℝ)*groupPay theta B ⟨m,l 0,0,z,w⟩+
      groupTotal theta B (layers d (m/2) (z^2) (2*w) (fun i => l (i+1))) =
      (m:ℝ)*groupPay theta B ⟨m,r 0,0,z,w⟩+
      groupTotal theta B (layers d (m/2) (z^2) (2*w) (fun i => r (i+1)))
    rw [show groupPay theta B ⟨m,l 0,0,z,w⟩ =
      groupPay theta B ⟨m,r 0,0,z,w⟩ by rfl,ih]

private lemma no_deletion (d m : ℕ) (z w : ℝ) (l : ℕ → ℕ) :
    deletedTotal (layers d m z w l) = 0 := by
  induction d generalizing m z w l with
  | zero => rfl
  | succ d ih =>
    rw [layers, deletedTotal]
    simp only [List.map_cons, List.sum_cons]
    norm_num
    exact ih _ _ _ _

private lemma bitTotal_le_variance (theta B : ℝ) (bs : List (ℝ × ℝ))
    (hp : ∀ b ∈ bs, 0 ≤ b.1 ∧ b.1 ≤ 1) :
    bitTotal theta B bs ≤ bitsVariance bs*theta^2/2 := by
  induction bs with
  | nil => simp [bitTotal,bitsVariance]
  | cons b bs ih =>
    have hb := hp b (by simp)
    have htail := ih (fun a ha => hp a (by simp [ha]))
    have hv := variance_nonneg' b.1 hb.1 hb.2
    have hh := mul_le_mul_of_nonneg_left
      (show 1-Real.cos (b.2*theta) ≤ (b.2*theta)^2/2 by
        linarith only [Real.one_sub_sq_div_two_le_cos (x := b.2*theta)]) hv
    have hc : clipped theta B b ≤ variance b.1*b.2^2*theta^2/2 := by
      calc
        _ ≤ angular theta b := min_le_left _ _
        _ ≤ _ := by unfold angular; nlinarith only [hh]
    simp only [bitTotal,bitsVariance,List.map_cons,List.sum_cons] at *
    nlinarith only [hc,htail]

/-- Recover the same root reserve for the Gaussian itself. This is
essential for paying the signed phase-square deficit, not merely
the absolute Taylor error as in #444. -/
theorem recovered_variance_cost (d m : ℕ) (z theta B : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hB : RootWeightedTaylor.rootCost z theta ≤ B)
    (l : ℕ → ℕ) (hl : CapOK (d+1) m l) :
    RootWeightedTaylor.recoveredReserve d m z theta B -
      2*RootWeightedTaylor.rootCost z theta*(l 0:ℝ) ≤
      bitsVariance (actualBits (d+1) m z l)*theta^2/2 := by
  let c := RootWeightedTaylor.rootCost z theta
  let tail := layers d (m/2) (z^2) 2 (fun i => l (i+1))
  let bs := actualBits (d+1) m z l
  have hB0 : 0 ≤ B := (RootWeightedTaylor.rootCost_nonneg z theta hz).trans hB
  have hlag : l 0 ≤ m := by simpa using hl 0 (by omega)
  have hok : ∀ a ∈ layers (d+1) m z 1 l, LayerOK a := by
    rw [layers_dyadic]
    exact dyadic_layers_ok m d 0 z l hz hz1
      (fun i hi => hl i (by omega)) (Nat.zero_le _)
  have ht : ∀ a ∈ tail, LayerOK a := by
    intro a ha
    apply hok
    rw [layers]
    simpa using List.mem_cons_of_mem _ ha
  have htail := path_group_payment theta B tail ht
  rw [no_deletion,zero_mul,sub_zero,
    tail_group_eq d (m/2) (z^2) 2 theta B (fun i => l (i+1)) (fun _ => 0)] at htail
  have hroot : 2*((m:ℝ)-(l 0:ℝ))*c ≤
      bitTotal theta B (layerBits ⟨m,l 0,0,z,1⟩) := by
    have hp := probability_bounds (z^2) (sq_nonneg z)
    have hn := clipped_nonneg theta B hB0 (probability (z^2),2) hp.1 hp.2
    have he : clipped theta B (probability z,1) = c := min_eq_left hB
    have hcast : ((2*(m-l 0):ℕ):ℝ) = 2*((m:ℝ)-(l 0:ℝ)) := by
      rw [Nat.cast_mul,Nat.cast_sub hlag]
      norm_num
    rw [layerBits,bitTotal_append,bitTotal_replicate,bitTotal_replicate]
    change _ ≤ ((2*(m-l 0)-0:ℕ):ℝ)*clipped theta B (probability z,1)+
      (l 0:ℝ)*clipped theta B (probability (z^2),2*1)
    rw [Nat.sub_zero,hcast,he,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hn)
  have hbits : RootWeightedTaylor.recoveredReserve d m z theta B -
      2*c*(l 0:ℝ) ≤ bitTotal theta B bs := by
    have hbs : bs = layerBits ⟨m,l 0,0,z,1⟩ ++ pathBits tail := by
      simp [bs,actualBits,tail,layers,pathBits]
    rw [hbs,bitTotal_append]
    change 2*(m:ℝ)*c + _ - 2*c*(l 0:ℝ) ≤ _
    linarith only [hroot,htail]
  exact hbits.trans (bitTotal_le_variance theta B bs (path_probs _ hok))

/-- The fixed root weight dominates every angle in the low arc. -/
theorem actual_cutoff_weight (z theta : ℝ) (hz : 0 ≤ z)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/4) (l : ℕ → ℕ) :
    RootWeightedTaylor.rootWeight z theta l ≤ rootWeight (cutoffQ z) l := by
  let v := variance (probability z)
  have hp := probability_bounds z hz
  have hv : 0 ≤ v := variance_nonneg' _ hp.1 hp.2
  have hv1 : v ≤ 1/4 := variance_quarter' _
  have hth : theta^2 ≤ 1/16 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht1)
      (show 0 ≤ (1/4:ℝ)+theta by linarith)]
  have hcos : 2*(1-Real.cos theta) ≤ theta^2 := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := theta)]
  have hc : 2*RootWeightedTaylor.rootCost z theta ≤ v/16 := by
    change 2*(v*(1-Real.cos (1*theta))) ≤ _
    rw [one_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hcos hv,
      mul_le_mul_of_nonneg_left hth hv]
  have hden : v/16 < 1 := by linarith
  have he : Real.exp (2*RootWeightedTaylor.rootCost z theta) ≤ cutoffQ z :=
    (Real.exp_le_exp.mpr hc).trans (exp_upper_recip (v/16) hden)
  unfold RootWeightedTaylor.rootWeight rootWeight
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) he _

def phaseDelta (d m : ℕ) (z : ℝ) (k : ℕ) (l : ℕ → ℕ) : ℝ :=
  bitsMean (actualBits (d+1) m z l)-(k:ℝ)

def signedCost (d m k : ℕ) (z theta : ℝ) (l : ℕ → ℕ) : ℝ :=
  (phaseDelta d m z k l*theta)^2/2 + fourthBudget m d z theta +
    (cubicBudget m d z theta)^2/2 +
    |phaseDelta d m z k l*theta| *cubicBudget m d z theta

/-- A source-level one-sided comparison, with the literal weighted
phase-square and mixed Taylor payments. No assumed damping, variance,
phase, good-event probability, or independent-lag hypothesis. -/
theorem actual_signed_source_compare (d m k : ℕ) (z theta B : ℝ)
    (hd : m < 2^(d+1)) (hz : 0 < z) (hz3 : z ≤ 1/3)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/4)
    (hB : RootWeightedTaylor.rootCost z theta ≤ B) :
    Real.exp (-(refVariance (d+1) m z*theta^2/2)) -
      Real.exp (-RootWeightedTaylor.recoveredReserve d m z theta B+2*B) *
        jointExpect (d+1) m m 0 z (fun l =>
          rootWeight (cutoffQ z) l*signedCost d m k z theta l) ≤
      ExactFourier.phase (numB (2*m)) z k theta := by
  let E := jointExpect (d+1) m m 0 z
  let D := Real.exp (-RootWeightedTaylor.recoveredReserve d m z theta B+2*B)
  let W := rootWeight (cutoffQ z)
  let G := Real.exp (-(refVariance (d+1) m z*theta^2/2))
  let U := fourthBudget m d z theta
  let T := cubicBudget m d z theta
  let F := fun l => (centerFactor k theta *
    charProduct (d+1) m z (centeredPoint z theta) l).re
  have hz1 : z ≤ 1 := by linarith
  have hB0 : 0 ≤ B := (RootWeightedTaylor.rootCost_nonneg z theta hz.le).trans hB
  have hq := cutoffQ_ge_one z hz.le
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hW (l : ℕ → ℕ) : 0 ≤ W l := pow_nonneg (by linarith : 0 ≤ cutoffQ z) _
  have hpw (l : ℕ → ℕ) (hl : CapOK (d+1) m l) :
      G - D*(W l*signedCost d m k z theta l) ≤ F l := by
    let bs := actualBits (d+1) m z l
    let fs := factors bs theta
    let P := phaseDelta d m z k l*theta
    let A := Real.exp (-(bitsVariance bs*theta^2/2))
    have hlag : ∀ i ≤ d, l i ≤ m/2^i := fun i hi => hl i (by omega)
    have hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
      dsimp [bs]
      rw [actualBits_dyadic]
      exact path_probs _ (dyadic_layers_ok m d 0 z l hz.le hz1 hlag (Nat.zero_le _))
    have hf : ∀ f ∈ fs, Valid f := by
      intro f hh
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
      exact valid_bernoulli a.1 (a.2*theta) (hp a ha).1 (hp a ha).2
    obtain ⟨hi0,he0,_⟩ := raw_nonneg _ hf
    have hcost := literal_costs m d 0 z theta l hz.le hz1 hlag (Nat.zero_le _)
    have hi : sumI fs ≤ T := by
      simpa only [fs,bs,factors,actualBits_dyadic,T] using hcost.1
    have he : sumE fs ≤ U := by
      simpa only [fs,bs,factors,actualBits_dyadic,U] using hcost.2
    have hT := hi0.trans hi
    have hU := he0.trans he
    have hsq : sumI fs ^ 2 ≤ T^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (add_nonneg hi0 hT)]
    have hpair : pairI fs ≤ T^2/2 :=
      (pairI_le_square fs).trans (by linarith only [hsq])
    have hsin : |Real.sin P| *sumI fs ≤ |P| *T :=
      mul_le_mul (Real.abs_sin_le_abs (x := P)) hi hi0 (abs_nonneg _)
    have hweight := actual_cutoff_weight z theta hz.le ht0 ht1 l
    have hret := RootWeightedTaylor.actual_retained_recovered d m 2 z theta B
      hz.le hz1 hB l hl
    have hret' : retained 2 fs ≤ D*W l := by
      apply hret.trans
      simpa [D,W] using mul_le_mul_of_nonneg_left hweight hD
    have herr := actual_retained_error d m z theta (D*W l) k l hz.le hz1 hl hret'
    change |F l - Real.cos P*A| ≤
      D*W l*(sumE fs+pairI fs+|Real.sin P| *sumI fs) at herr
    have herr' : |F l-Real.cos P*A| ≤ D*W l*(U+T^2/2+|P| *T) :=
      herr.trans (mul_le_mul_of_nonneg_left
        (by linarith only [he,hpair,hsin]) (mul_nonneg hD (hW l)))
    have hvar := actual_variance_nonincrease (d+1) m z l hz.le hz3 hl
    have hGA : G ≤ A := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hvar (sq_nonneg theta)]
    have hvc := recovered_variance_cost d m z theta B hz.le hz1 hB l hl
    have hA : A ≤ D*W l := by
      calc
        _ ≤ D*RootWeightedTaylor.rootWeight z theta l := by
          dsimp [A,D,RootWeightedTaylor.rootWeight]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith only [hvc,hB0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hweight hD
    have hcos := mul_le_mul_of_nonneg_right
      (Real.one_sub_sq_div_two_le_cos (x := P)) (show 0 ≤ A by exact Real.exp_nonneg _)
    change (1-P^2/2)*A ≤ Real.cos P*A at hcos
    have hphase := mul_le_mul_of_nonneg_left hA (show 0 ≤ P^2/2 by positivity)
    have hgauss : G-(P^2/2)*(D*W l) ≤ Real.cos P*A := by
      linarith only [hGA,hcos,hphase]
    have hh := neg_abs_le (F l-Real.cos P*A)
    change G-D*(W l*(P^2/2+U+T^2/2+|P| *T)) ≤ F l
    nlinarith only [hgauss,herr',hh]
  have h := joint_mono_cap (d+1) m m 0 le_rfl z hz.le
    (fun l => G-D*(W l*signedCost d m k z theta l)) F hpw
  have e : (fun l => G-D*(W l*signedCost d m k z theta l)) =
    (fun l => (-D)*(W l*signedCost d m k z theta l)+
      0*(W l*signedCost d m k z theta l)+G) := by
    funext l
    ring
  rw [e,joint_linear (d+1) m m 0 le_rfl z hz.le] at h
  change (-D)*E (fun l => W l*signedCost d m k z theta l)+
    0*E (fun l => W l*signedCost d m k z theta l)+G ≤ E F at h
  rw [← jointPhase_eq (d+1) m hd z hz.le k theta]
  change G-D*E (fun l => W l*signedCost d m k z theta l) ≤ E F
  linarith only [h]

#print axioms recovered_variance_cost
#print axioms actual_cutoff_weight
#print axioms actual_signed_source_compare

end
end Swarm.BBFM7.RootTiltedSigned
