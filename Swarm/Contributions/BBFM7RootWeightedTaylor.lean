import Swarm.Contributions.BBFM7OuterDependentMoments

/-!
Recover the original root damping in the retained-two Fourier Taylor
error by integrating its loss under the literal dependent path law.
Keep every deterministic deeper group payment. No good/bad event,
independent lag law, assumed damping, or supplied moment bound.
-/

open Polynomial Finset
open scoped BigOperators

namespace Swarm.BBFM7.RootWeightedTaylor

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open RetainedFourier.SourceTaylor
open OuterDependentMoments (joint_cauchy_schwarz joint_nonneg_all)

noncomputable section
set_option maxHeartbeats 2000000

def rootCost (z theta : ℝ) : ℝ :=
  angular theta (probability z, 1)

def rootWeight (z theta : ℝ) (lag : ℕ → ℕ) : ℝ :=
  Real.exp (2 * rootCost z theta * (lag 0 : ℝ))

/-- The root is paid at its original two-bit cost, not the minimum of
the original and merged alternatives. All deeper group minima remain. -/
def recoveredReserve (d m : ℕ) (z theta B : ℝ) : ℝ :=
  2 * (m : ℝ) * rootCost z theta +
    groupTotal theta B (layers d (m/2) (z^2) 2 (fun _ => 0))

lemma rootCost_nonneg (z theta : ℝ) (hz : 0 ≤ z) :
    0 ≤ rootCost z theta :=
  angular_nonneg theta _ (probability_bounds z hz).1
    (probability_bounds z hz).2

private lemma groups_independent (d m : ℕ) (z w theta B : ℝ)
    (l r : ℕ → ℕ) :
    groupTotal theta B (layers d m z w l) =
      groupTotal theta B (layers d m z w r) := by
  induction d generalizing m z w l r with
  | zero => rfl
  | succ d ih =>
    change (m : ℝ) * groupPay theta B ⟨m,l 0,0,z,w⟩ +
      groupTotal theta B (layers d (m/2) (z^2) (2*w) (fun i => l (i+1))) =
      (m : ℝ) * groupPay theta B ⟨m,r 0,0,z,w⟩ +
      groupTotal theta B (layers d (m/2) (z^2) (2*w) (fun i => r (i+1)))
    rw [show groupPay theta B ⟨m,l 0,0,z,w⟩ =
      groupPay theta B ⟨m,r 0,0,z,w⟩ by rfl, ih]

private lemma layers_no_deletions (d m : ℕ) (z w : ℝ) (l : ℕ → ℕ) :
    deletedTotal (layers d m z w l) = 0 := by
  induction d generalizing m z w l with
  | zero => rfl
  | succ d ih =>
    rw [layers]
    simp only [deletedTotal,List.map_cons,List.sum_cons,Nat.cast_zero]
    rw [zero_add]
    change deletedTotal (layers d (m/2) (z^2) (2*w) (fun i => l (i+1))) = 0
    exact ih _ _ _ _

/-- On a literal path the cost of losing original root bits is at most
2*c*lag(0), while the exact deterministic reserve of every deeper
layer survives. Any number of omissions is permitted. -/
theorem actual_retained_recovered (d m j : ℕ) (z theta B : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : rootCost z theta ≤ B)
    (lag : ℕ → ℕ) (hcap : CapOK (d+1) m lag) :
    retained j (factors (actualBits (d+1) m z lag) theta) ≤
      Real.exp (-recoveredReserve d m z theta B + (j : ℝ)*B) *
        rootWeight z theta lag := by
  let c := rootCost z theta
  let tail := layers d (m/2) (z^2) 2 (fun i => lag (i+1))
  let bs := actualBits (d+1) m z lag
  have hc : 0 ≤ c := rootCost_nonneg z theta hz
  have hB0 : 0 ≤ B := hc.trans hB
  have hl : lag 0 ≤ m := by
    simpa using hcap 0 (by omega)
  have hok : ∀ a ∈ layers (d+1) m z 1 lag, LayerOK a := by
    rw [layers_dyadic]
    exact dyadic_layers_ok m d 0 z lag hz hz1
      (fun i hi => hcap i (by omega)) (Nat.zero_le _)
  have ht : ∀ a ∈ tail, LayerOK a := by
    intro a ha
    apply hok
    rw [layers,mul_one]
    exact List.mem_cons_of_mem _ ha
  have htail := path_group_payment theta B tail ht
  have hdel : deletedTotal tail = 0 := layers_no_deletions _ _ _ _ _
  rw [hdel, zero_mul, sub_zero] at htail
  have hsame : groupTotal theta B tail =
      groupTotal theta B (layers d (m/2) (z^2) 2 (fun _ => 0)) :=
    groups_independent _ _ _ _ _ _ _ _
  rw [hsame] at htail
  have hroot : 2*((m:ℝ)-(lag 0:ℝ))*c ≤
      bitTotal theta B (layerBits ⟨m,lag 0,0,z,1⟩) := by
    have hp := probability_bounds (z^2) (sq_nonneg z)
    have hn := clipped_nonneg theta B hB0 (probability (z^2), 2) hp.1 hp.2
    have he : clipped theta B (probability z, 1) = c := min_eq_left hB
    have hcast : ((2*(m-lag 0):ℕ):ℝ) =
        2*((m:ℝ)-(lag 0:ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hl]
      norm_num
    rw [layerBits, bitTotal_append, bitTotal_replicate, bitTotal_replicate]
    change 2*((m:ℝ)-(lag 0:ℝ))*c ≤
      ((2*(m-lag 0)-0:ℕ):ℝ)*clipped theta B (probability z,1) +
        (lag 0:ℝ)*clipped theta B (probability (z^2),2*1)
    rw [Nat.sub_zero, hcast, he, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hn)
  have hbits : recoveredReserve d m z theta B - 2*c*(lag 0:ℝ) ≤
      bitTotal theta B bs := by
    dsimp [bs,actualBits]
    rw [layers,mul_one,pathBits]
    change _ ≤ bitTotal theta B
      (layerBits ⟨m,lag 0,0,z,1⟩ ++ pathBits tail)
    rw [bitTotal_append]
    unfold recoveredReserve
    change 2*(m:ℝ)*c + _ - 2*c*(lag 0:ℝ) ≤ _
    linarith only [hroot, htail]
  have hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
    change ∀ a ∈ pathBits (layers (d+1) m z 1 lag), _
    exact path_probs _ hok
  have hh := retained_weight_payment bs theta 1 B zero_le_one hB0
    (clipped theta B) hp (fun a _ => ⟨clipped_le theta B a,
      factor_clipped theta B a⟩) j
  change retained j (factors bs theta) ≤ _ at hh
  apply hh.trans
  unfold rootWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -1*(bitTotal theta B bs - (j:ℝ)*B) ≤
    -recoveredReserve d m z theta B + (j:ℝ)*B + 2*c*(lag 0:ℝ)
  linarith only [hbits]

/-- The square of the recovered root weight has expectation <=4/3
on the actual finite joint source law. In particular this does not
require an independent geometric root approximation. -/
theorem actual_root_weight_square (d m : ℕ) (z theta : ℝ)
    (hz : 0 < z) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2) :
    jointExpect (d+1) m m 0 z (fun l => (rootWeight z theta l)^2) ≤ 4/3 := by
  let c := rootCost z theta
  let v := variance (probability z)
  let r := rho z
  let q := Real.exp (4*c)
  let w := excessWeight m m 0 z
  let W := weighted w (fun _ => 1) (m+1)
  have hv : 0 < v := by
    dsimp [v]
    rw [logistic_variance z hz.le]
    positivity
  have hv4 : v ≤ 1/4 := variance_quarter' _
  have hc : 0 ≤ c := rootCost_nonneg z theta hz.le
  have hceq : c = v*(1-Real.cos theta) := by
    simp [c, v, rootCost, angular]
  have hth : theta^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht1)
      (show 0 ≤ (1/2:ℝ)+theta by linarith)]
  have hcos : 1-Real.cos theta ≤ 1/8 := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := theta), hth]
  have hcsmall : 4*c ≤ v/2 := by
    rw [hceq]
    linarith only [mul_le_mul_of_nonneg_left hcos hv.le]
  have hr : r = 1-2*v := by
    dsimp [r, v]
    rw [rho_prob z hz]
    change 1-2*probability z*(1-probability z) = 1-2*(probability z*(1-probability z))
    ring
  have hq : 1 ≤ q := by
    dsimp [q]
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (show 0 ≤ 4*c by positivity)
  have hq0 : 0 ≤ q := by linarith
  have hden : 0 < 1-4*c := by linarith
  have hb : q*(1-4*c) ≤ 1 :=
    (le_div_iff₀ hden).mp (exp_upper_recip (4*c) (by linarith))
  have hcoef : r ≤ (1-(3/2)*v)*(1-4*c) := by
    rw [hr]
    nlinarith only [hcsmall, mul_nonneg hc hv.le]
  have hrv : r*q ≤ 1-(3/2)*v := by
    calc
      _ ≤ ((1-(3/2)*v)*(1-4*c))*q :=
        mul_le_mul_of_nonneg_right hcoef hq0
      _ = (1-(3/2)*v)*(q*(1-4*c)) := by ring
      _ ≤ (1-(3/2)*v)*1 :=
        mul_le_mul_of_nonneg_left hb (by linarith)
      _ = _ := by ring
  have hd : 0 < 1-r*q := by linarith
  have hratio : 1-r ≤ (4/3)*(1-r*q) := by
    rw [hr] at hrv ⊢
    linarith only [hrv]
  have hW : 0 < W := by
    simpa [W,w] using normalizer_pos m m 0 le_rfl z hz.le
  have hm := actual_excess_mgf m m 0 le_rfl z q hz hq
  change (1-r*q)*weighted w (fun i => q^i) (m+1) ≤ (1-r)*W at hm
  have hnum : weighted w (fun i => q^i) (m+1) ≤ (4/3)*W := by
    apply le_of_mul_le_mul_left _ hd
    calc
      _ ≤ (1-r)*W := hm
      _ ≤ ((4/3)*(1-r*q))*W := mul_le_mul_of_nonneg_right hratio hW.le
      _ = _ := by ring
  have he : (fun l : ℕ → ℕ => (rootWeight z theta l)^2) =
      (fun l => Real.exp (4*c*(l 0:ℝ))) := by
    funext l
    change (Real.exp (2*c*(l 0:ℝ)))^2 = _
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, joint_marginal (d+1) 0 m m 0 (by omega) le_rfl z hz.le
    (fun i => Real.exp (4*c*(i:ℝ)))]
  change conditional m m 0 z (fun i => Real.exp (4*c*(i:ℝ))) ≤ 4/3
  unfold conditional
  simp only [Nat.sub_self, zero_add, Nat.sub_zero]
  change weighted w (fun i => Real.exp (4*c*(i:ℝ))) (m+1) / W ≤ 4/3
  simp_rw [AggregateLoss.exp_nat_mul]
  exact (div_le_iff₀ hW).2 hnum

/-- Exact same-law Cauchy-Schwarz pays the root loss even when the
remaining test depends on all lags, including the root itself. -/
theorem actual_weighted_abs (d m : ℕ) (z theta : ℝ)
    (hz : 0 < z) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2)
    (f : (ℕ → ℕ) → ℝ) :
    jointExpect (d+1) m m 0 z (fun l => rootWeight z theta l * |f l|) ≤
      (7/6)*Real.sqrt (jointExpect (d+1) m m 0 z (fun l => (f l)^2)) := by
  let E := jointExpect (d+1) m m 0 z
  let X := E (fun l => (f l)^2)
  let Y := E (fun l => rootWeight z theta l * |f l|)
  have hX : 0 ≤ X := joint_nonneg_all (d+1) m m 0 le_rfl z hz.le _ (fun l => sq_nonneg _)
  have hcs := joint_cauchy_schwarz (d+1) m m 0 le_rfl z hz.le
    (rootWeight z theta) (fun l => |f l|)
  simp only [sq_abs] at hcs
  change Y^2 ≤ E (fun l => (rootWeight z theta l)^2)*X at hcs
  have hW := actual_root_weight_square d m z theta hz ht0 ht1
  change E (fun l => (rootWeight z theta l)^2) ≤ 4/3 at hW
  have hsq : Y^2 ≤ ((7/6:ℝ)*Real.sqrt X)^2 := by
    nlinarith only [hcs, mul_le_mul_of_nonneg_right hW hX, Real.sq_sqrt hX, hX]
  exact (le_abs_self Y).trans (abs_le_of_sq_le_sq hsq (by positivity))

theorem actual_weight_mean (d m : ℕ) (z theta : ℝ)
    (hz : 0 < z) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2) :
    jointExpect (d+1) m m 0 z (rootWeight z theta) ≤ 7/6 := by
  have h := actual_weighted_abs d m z theta hz ht0 ht1 (fun _ => 1)
  simpa only [abs_one, mul_one, one_pow, joint_const (d+1) m m 0 le_rfl z hz.le 1,
    Real.sqrt_one] using h

private theorem actual_costs (d m : ℕ) (z theta : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (l : ℕ → ℕ) (hl : CapOK (d+1) m l) :
    let fs := factors (actualBits (d+1) m z l) theta
    sumI fs ≤ cubicBudget m d z theta ∧ sumE fs ≤ fourthBudget m d z theta ∧
      (∀ f ∈ fs, Valid f) := by
  let fs := factors (actualBits (d+1) m z l) theta
  have hlag : ∀ i ≤ d, l i ≤ m/2^i := fun i hi => hl i (by omega)
  have hcost := literal_costs m d 0 z theta l hz hz1 hlag (Nat.zero_le _)
  have hp : ∀ a ∈ actualBits (d+1) m z l, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
    rw [actualBits_dyadic]
    exact path_probs _ (dyadic_layers_ok m d 0 z l hz hz1 hlag (Nat.zero_le _))
  have hf : ∀ f ∈ fs, Valid f := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact valid_bernoulli a.1 (a.2*theta) (hp a ha).1 (hp a ha).2
  have hi : sumI fs ≤ cubicBudget m d z theta := by
    simpa only [fs, factors, actualBits_dyadic] using hcost.1
  have he : sumE fs ≤ fourthBudget m d z theta := by
    simpa only [fs, factors, actualBits_dyadic] using hcost.2
  exact ⟨hi,he,hf⟩

/-- Actual Fourier phase vs actual shifted Gaussian mixture, with
the original root angular reserve and the full deeper reserve.
The phase L^2 norm is on the literal joint law. There is no retained
damping premise, stratum probability premise, or assumed moment bound. -/
theorem actual_mixture_error_recovered (d m k : ℕ) (z theta B : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2)
    (hB : rootCost z theta ≤ B) :
    |jointPhase (d+1) m z k theta - mixGaussian (d+1) m z theta k| ≤
      (7/6)*Real.exp (-recoveredReserve d m z theta B+2*B) *
        (fourthBudget m d z theta+(cubicBudget m d z theta)^2/2+
          Real.sqrt (jointExpect (d+1) m m 0 z (fun l =>
            ((bitsMean (actualBits (d+1) m z l)-(k:ℝ))*theta)^2)) *
          cubicBudget m d z theta) := by
  let E := jointExpect (d+1) m m 0 z
  let phase := fun l => (bitsMean (actualBits (d+1) m z l)-(k:ℝ))*theta
  let F := fun l => (centerFactor k theta *
    charProduct (d+1) m z (centeredPoint z theta) l).re
  let G := fun l => shiftedGaussian (actualBits (d+1) m z l) theta (k:ℝ)
  let A := Real.sqrt (E (fun l => (phase l)^2))
  let D := Real.exp (-recoveredReserve d m z theta B+2*B)
  let W := rootWeight z theta
  let U := fourthBudget m d z theta
  let T := cubicBudget m d z theta
  let C := U+T^2/2
  have hzcap : CapOK (d+1) m (fun _ => 0) := by
    intro i _
    exact Nat.zero_le _
  obtain ⟨hiz,hez,hfz⟩ := actual_costs d m z theta hz.le hz1 (fun _ => 0) hzcap
  obtain ⟨hiz0,hez0,_⟩ := raw_nonneg _ hfz
  have hT : 0 ≤ T := hiz0.trans hiz
  have hU : 0 ≤ U := hez0.trans hez
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hpt (l : ℕ → ℕ) (hl : CapOK (d+1) m l) :
      |F l-G l| ≤ D*W l*(C+|phase l| *T) := by
    let fs := factors (actualBits (d+1) m z l) theta
    obtain ⟨hi,he,hf⟩ := actual_costs d m z theta hz.le hz1 l hl
    change sumI fs ≤ T at hi
    change sumE fs ≤ U at he
    have hi0 := (raw_nonneg fs hf).1
    have hisq : sumI fs ^ 2 ≤ T^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (add_nonneg hi0 hT)]
    have hpair : pairI fs ≤ T^2/2 :=
      (pairI_le_square fs).trans (by linarith only [hisq])
    have hsin : |Real.sin (phase l)| *sumI fs ≤ |phase l| *T :=
      mul_le_mul (Real.abs_sin_le_abs (x := phase l)) hi hi0 (abs_nonneg _)
    have hd := actual_retained_recovered d m 2 z theta B hz.le hz1 hB l hl
    change retained 2 fs ≤ D*W l at hd
    have hloc := actual_retained_error d m z theta (D*W l) k l hz.le hz1 hl hd
    change |F l-G l| ≤ D*W l*(sumE fs+pairI fs+|Real.sin (phase l)| *sumI fs) at hloc
    have hn : 0 ≤ W l := Real.exp_nonneg _
    exact hloc.trans (mul_le_mul_of_nonneg_left
      (by dsimp [C]; linarith only [he,hpair,hsin]) (mul_nonneg hD hn))
  have hh := joint_abs_cap (d+1) m z hz.le (fun l => F l-G l)
    (fun l => D*W l*(C+|phase l| *T)) hpt
  have e1 : (fun l => F l-G l) = (fun l => 1*F l+(-1)*G l+0) := by
    funext l
    ring
  have e2 : (fun l => D*W l*(C+|phase l| *T)) =
      (fun l => D*(C*W l+T*(W l* |phase l|)+0)) := by
    funext l
    ring
  rw [e1, joint_linear (d+1) m m 0 le_rfl z hz.le, e2,
    joint_scale (d+1) m m 0 le_rfl z hz.le,
    joint_linear (d+1) m m 0 le_rfl z hz.le] at hh
  change |1*E F+(-1)*E G+0| ≤ D*(C*E W+T*E (fun l => W l* |phase l|)+0) at hh
  have hW := actual_weight_mean d m z theta hz ht0 ht1
  change E W ≤ 7/6 at hW
  have hP := actual_weighted_abs d m z theta hz ht0 ht1 phase
  change E (fun l => W l* |phase l|) ≤ (7/6)*A at hP
  have hsum : C*E W+T*E (fun l => W l* |phase l|)+0 ≤ (7/6)*(C+A*T) := by
    linarith only [mul_le_mul_of_nonneg_left hW hC, mul_le_mul_of_nonneg_left hP hT]
  change |E F-E G| ≤ (7/6)*D*(C+A*T)
  calc
    _ = |1*E F+(-1)*E G+0| := by ring_nf
    _ ≤ _ := hh
    _ ≤ D*((7/6)*(C+A*T)) := mul_le_mul_of_nonneg_left hsum hD
    _ = _ := by ring

/-- Literal source polynomial endpoint: the left side is not an
abstract characteristic function supplied by a hypothesis. -/
theorem actual_source_error_recovered (d m k : ℕ) (z theta B : ℝ)
    (hd : m < 2^(d+1)) (hz : 0 < z) (hz1 : z ≤ 1)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1/2)
    (hB : rootCost z theta ≤ B) :
    |ExactFourier.phase (numB (2*m)) z k theta - mixGaussian (d+1) m z theta k| ≤
      (7/6)*Real.exp (-recoveredReserve d m z theta B+2*B) *
        (fourthBudget m d z theta+(cubicBudget m d z theta)^2/2+
          Real.sqrt (jointExpect (d+1) m m 0 z (fun l =>
            ((bitsMean (actualBits (d+1) m z l)-(k:ℝ))*theta)^2)) *
          cubicBudget m d z theta) := by
  rw [← jointPhase_eq (d+1) m hd z hz.le k theta]
  exact actual_mixture_error_recovered d m k z theta B hz hz1 ht0 ht1 hB

/-- Uniform gain throughout a continuous large-tilt subregion,
rather than a sampled improvement of the scalar certificate. -/
theorem recovered_gain_large (d m : ℕ) (z theta B : ℝ)
    (hz : 0 < z) (hz8 : z ≤ 1/8) (hN : 49 ≤ (m:ℝ)*z)
    (ht0 : 1/4 ≤ theta) (ht1 : theta ≤ 1/2) :
    groupTotal theta B (dyadicLayers m d 0 z (fun _ => 0)) + 1 ≤
      recoveredReserve d m z theta B := by
  let v := variance (probability z)
  let u := variance (probability (z^2))
  let c := rootCost z theta
  let g := groupPay theta B ⟨m,0,0,z,1⟩
  have hv : 0 < v := by
    dsimp [v]
    rw [logistic_variance z hz.le]
    positivity
  have hu : 0 ≤ u := by
    dsimp [u]
    rw [logistic_variance (z^2) (sq_nonneg z)]
    positivity
  have hvlow : (64/81)*z ≤ v := by
    dsimp [v]
    rw [logistic_variance z hz.le]
    apply (le_div_iff₀ (by positivity : 0 < (1+z)^2)).2
    have hp : (1+z)^2 ≤ (9/8:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ ((64/81)*z)*(9/8:ℝ)^2 :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have huz : u ≤ z^2 := by
    dsimp [u]
    rw [logistic_variance (z^2) (sq_nonneg z)]
    apply (div_le_iff₀ (by positivity : 0 < (1+z^2)^2)).2
    have hp : (1:ℝ) ≤ (1+z^2)^2 := by
      nlinarith only [sq_nonneg z, sq_nonneg (z^2)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (sq_nonneg z)
  have hur : u ≤ (81/512)*v := by
    linarith only [huz, hvlow, mul_le_mul_of_nonneg_left hz8 hz.le]
  have htheta : |theta| ≤ 1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ theta)]
    linarith
  have hroot : (9/10)*v*theta^2 ≤ 2*c := by
    have h := mul_le_mul_of_nonneg_left (cosine_low theta htheta) hv.le
    have he : c = v*(1-Real.cos theta) := by simp [c, v, rootCost, angular]
    rw [he]
    linarith only [h]
  have hg0 : g ≤ angular theta (probability (z^2),2) := by
    dsimp only [g,groupPay]
    simpa only [mul_one] using
      (min_le_right (2*clipped theta B (probability z,1))
        (clipped theta B (probability (z^2),2))).trans (min_le_left _ _)
  have hg : g ≤ 2*u*theta^2 := by
    have hcos : 1-Real.cos (2*theta) ≤ 2*theta^2 := by
      nlinarith only [Real.one_sub_sq_div_two_le_cos (x := 2*theta)]
    have h := mul_le_mul_of_nonneg_left hcos hu
    change g ≤ u*(1-Real.cos (2*theta)) at hg0
    linarith only [hg0,h]
  have hdiff : (1/2)*v*theta^2 ≤ 2*c-g := by
    nlinarith only [hroot,hg,mul_le_mul_of_nonneg_right hur (sq_nonneg theta),
      mul_nonneg hv.le (sq_nonneg theta)]
  have hmV : (49:ℝ)*64/81 ≤ (m:ℝ)*v := by
    linarith only [hN,mul_le_mul_of_nonneg_left hvlow (Nat.cast_nonneg m)]
  have htsq : (1/16:ℝ) ≤ theta^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht0)
      (show 0 ≤ theta+1/4 by linarith)]
  have h1 := mul_le_mul_of_nonneg_left htsq (mul_nonneg (Nat.cast_nonneg m) hv.le)
  have h2 := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg m)
  have hgain : 1 ≤ 2*(m:ℝ)*c-(m:ℝ)*g := by
    nlinarith only [hmV,h1,h2]
  rw [← layers_dyadic,layers,mul_one]
  simp only [groupTotal,List.map_cons,List.sum_cons]
  unfold recoveredReserve
  change (m:ℝ)*g +
      groupTotal theta B (layers d (m/2) (z^2) 2 (fun _ => 0)) + 1 ≤
    2*(m:ℝ)*c +
      groupTotal theta B (layers d (m/2) (z^2) 2 (fun _ => 0))
  linarith only [hgain]

theorem recovered_half_common (d m : ℕ) (z theta B : ℝ)
    (hz : 0 < z) (hz8 : z ≤ 1/8) (hN : 49 ≤ (m:ℝ)*z)
    (ht0 : 1/4 ≤ theta) (ht1 : theta ≤ 1/2) :
    (7/6)*Real.exp (-recoveredReserve d m z theta B+2*B) ≤
      (1/2)*commonReserve m d 0 z theta B := by
  let G := groupTotal theta B (dyadicLayers m d 0 z (fun _ => 0))
  let D := commonReserve m d 0 z theta B
  have hgain : G+1 ≤ recoveredReserve d m z theta B :=
    recovered_gain_large d m z theta B hz hz8 hN ht0 ht1
  have hD : D = Real.exp (-G+2*B) := by
    simp [D,commonReserve,G]
  have hE : Real.exp (-1:ℝ) ≤ 2/5 := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (1:ℝ) by norm_num)
    have h' : (5/2:ℝ) ≤ Real.exp 1 := by norm_num at h; exact h
    have hh := mul_le_mul_of_nonneg_right h' (Real.exp_nonneg (-1))
    rw [← Real.exp_add, show (1:ℝ)+ -1=0 by norm_num, Real.exp_zero] at hh
    linarith only [hh]
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hh : Real.exp (-recoveredReserve d m z theta B+2*B) ≤
      Real.exp (-1)*D := by
    rw [hD,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hgain]
  change (7/6)*Real.exp (-recoveredReserve d m z theta B+2*B) ≤ (1/2)*D
  calc
    _ ≤ (7/6)*(Real.exp (-1)*D) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ ≤ (7/6)*((2/5)*D) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hE hD0) (by norm_num)
    _ ≤ _ := by linarith only [hD0]

#print axioms recovered_gain_large
#print axioms recovered_half_common
#print axioms actual_retained_recovered
#print axioms actual_root_weight_square
#print axioms actual_weighted_abs
#print axioms actual_mixture_error_recovered
#print axioms actual_source_error_recovered

end
end Swarm.BBFM7.RootWeightedTaylor
