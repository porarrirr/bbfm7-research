import Swarm.Contributions.BBFM7FiniteMeanCompletion
import Swarm.Contributions.BBFM7FiniteCarryResidual

/-! The three normalized U=none signed-deficit outputs on the literal
jointExpect measure. Use separate first/second moment payments for the
coarse remainder: spending the L² payment on the one-sided first moment
would not justify the actual checker. -/

namespace Swarm.BBFM7.UnboundedSourceDeficit

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open OuterDependentMoments ExcessDecoder SourceDeficitWindow
open ClippedGeometricLaw ClippedDeficitPayment DirectedFiniteDominator
open DirectedScalarReplay SourceDeficitPayment FiniteCarryResidual
open FiniteMeanCompletion

noncomputable section

lemma normalize_payment (u v w rt root : ℝ) (hrt : 0<rt) (hroot : rt≤root)
    (hv : 0≤v) (h : u≤v+root*w) :
    u/root≤v/rt+w := by
  have hr : 0<root := hrt.trans_le hroot
  calc
    u/root≤(v+root*w)/root := div_le_div_of_nonneg_right h hr.le
    _ = v/root+w := by field_simp [ne_of_gt hr]; ring
    _ ≤ v/rt+w := add_le_add_right (div_le_div_of_nonneg_left hv hrt hroot) _

/-- Source endpoint for the unchanged none branch. No limit, signed-moment
premise, infinite comparator, or independent source lag is used.
The remaining premises are precisely deterministic row/window/carry
transport and separate norm/mean payments of omitted fine/coarse levels. -/
theorem actual_unbounded_dominator_budget (D m s p d : ℕ) (lam z n : ℝ)
    (hl : 0≤lam) (hz : 0<z) (hz1 : z≤1)
    (hD : s+d≤D) (rs : List Row) (N : ℚ) (cut : ℕ)
    (hrt : 0<(sqrtDown N:ℝ)) (hroot : (sqrtDown N:ℝ)≤Real.sqrt n)
    (ha : ∀ r∈rs, 0≤r.ac)
    (hr : ∀ r∈selected rs cut, 0≤r.rho ∧ r.rho<1)
    (hlen : p+d=(terms rs cut 0).length)
    (K : ℕ → ℕ)
    (hK : ∀ i<d, levelRow (s+i) m≤K (p+i))
    (hR : ∀ i<d, rho (levelTilt (s+i) z)≤R (terms rs cut 0) (p+i))
    (F H : (ℕ → ℕ) → ℝ) (hF0 : ∀ l, 0≤F l) (hH0 : ∀ l, 0≤H l)
    (hdom : ∀ l, CapOK D m l →
      scaledLoss D lam z l≤
        score (p+d) (C (terms rs cut 0)) (unboundedInitial rs cut:ℝ)
          (windowExcess m s p d l)+F l+H l)
    (hF : actualNorm D m z F≤(finePay rs cut:ℝ))
    (hH : actualNorm D m z H≤Real.sqrt n*(highPay rs N cut false:ℝ))
    (hH1 : jointExpect D m m 0 z H≤Real.sqrt n*(highPay rs N cut true:ℝ)) :
    let q := dominator rs N cut 4 none
    actualNorm D m z (fun l => lam*meanLoss D z l-4)/Real.sqrt n≤(q.1:ℝ) ∧
    jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4))/Real.sqrt n≤(q.2.1:ℝ) ∧
    actualNorm D m z (fun l => max 0 (lam*meanLoss D z l-4))/Real.sqrt n≤(q.2.2:ℝ) := by
  let ts := terms rs cut 0
  let x := (unboundedInitial rs cut:ℝ)
  let X := scaledLoss D lam z
  let Z := fun l => score (p+d) (C ts) x (windowExcess m s p d l)
  let P := unboundedStats rs cut
  let Q := roundedPay P.1 P.2.1 P.2.2
  let f := (finePay rs cut:ℝ)
  let root := Real.sqrt n
  have hv := terms_valid rs cut 0 ha hr
  have hr0 (i : ℕ) : 0≤R ts i := by exact_mod_cast (valid_getD ts hv i).2.1
  have hr1 (i : ℕ) : R ts i≤1 := by exact_mod_cast (valid_getD ts hv i).2.2.le
  have hc (i : ℕ) : 0≤C ts i := by exact_mod_cast (valid_getD ts hv i).1
  have hx : 0≤x := by exact_mod_cast unbounded_initial_nonneg rs cut ha
  have hZ (l : ℕ → ℕ) : 0≤Z l := score_nonneg _ _ _ hx hc _
  have hX (l : ℕ → ℕ) : 0≤X l := scaledLoss_nonneg D lam z hl hz hz1 l
  have hFcomp := source_window_score_le D m s p d z hz hD (R ts) K (C ts) x
    hx hc hr0 hr1 hK hR signedEnvelope signedEnvelope_mono
  have h1comp := source_window_score_le D m s p d z hz hD (R ts) K (C ts) x
    hx hc hr0 hr1 hK hR adverse (fun a b _ h => adverse_mono a b h)
  have h2comp := source_window_score_le D m s p d z hz hD (R ts) K (C ts) x
    hx hc hr0 hr1 hK hR adverseSquare (fun a b _ h => adverseSquare_mono a b h)
  have hpay := unbounded_stats_payoffs rs cut K ha hr
  dsimp only at hpay
  rw [← hlen] at hpay
  have hA : Real.sqrt (jointExpect D m m 0 z (fun l => signedEnvelope (Z l)))≤(Q.1:ℝ) :=
    (Real.sqrt_le_sqrt hFcomp).trans hpay.1
  have hAn : jointExpect D m m 0 z (fun l => adverse (Z l))≤(Q.2.1:ℝ) :=
    h1comp.trans hpay.2.1
  have hAp : actualNorm D m z (fun l => adverse (Z l))≤(Q.2.2:ℝ) :=
    (Real.sqrt_le_sqrt h2comp).trans hpay.2.2
  let T := fun l => F l+H l
  have hT0 (l : ℕ → ℕ) : 0≤T l := add_nonneg (hF0 l) (hH0 l)
  have hdom' (l : ℕ → ℕ) (hcap : CapOK D m l) : X l≤Z l+T l := by
    have h := hdom l hcap
    dsimp [X,Z,T]
    linarith only [h]
  have hT : actualNorm D m z T≤f+root*(highPay rs N cut false:ℝ) :=
    (actualNorm_add D m z hz.le F H).trans (add_le_add hF hH)
  have hL2 := actual_residual_payment D m z hz.le X Z T hX hZ hT0 hdom'
    (actualNorm D m z T) (Q.1:ℝ) (Q.2.1:ℝ) (Q.2.2:ℝ) le_rfl hA hAn hAp
  have hfirst := joint_mono_cap D m m 0 le_rfl z hz.le
    (fun l => adverse (X l)) (fun l => adverse (Z l)+(F l+H l))
    (fun l hcap => (pointwise_signed_residual (X l) (Z l) (T l)
      (hX l) (hZ l) (hT0 l) (hdom' l hcap)).2.2)
  rw [OuterDependentMoments.joint_add D m m 0 le_rfl z hz.le,
      OuterDependentMoments.joint_add D m m 0 le_rfl z hz.le] at hfirst
  have hF1 : jointExpect D m m 0 z F≤f :=
    (joint_expect_le_sqrt_sq D m m 0 le_rfl z hz.le F).trans hF
  have hf0 : 0≤f := (Real.sqrt_nonneg _).trans hF
  have hqA : 0≤(Q.1:ℝ) := (Real.sqrt_nonneg _).trans hA
  have hqAn : 0≤(Q.2.1:ℝ) :=
    (joint_nonneg_all D m m 0 le_rfl z hz.le _ (fun _ => le_max_left _ _)).trans hAn
  have hqAp : 0≤(Q.2.2:ℝ) := (Real.sqrt_nonneg _).trans hAp
  have hA' : actualNorm D m z (fun l => X l-4)≤(Q.1:ℝ)+f+root*(highPay rs N cut false:ℝ) := by
    linarith only [hL2.1,hT]
  have hAn' : jointExpect D m m 0 z (fun l => adverse (X l))≤
      (Q.2.1:ℝ)+f+root*(highPay rs N cut true:ℝ) := by
    linarith only [hfirst,hAn,hF1,hH1]
  have hAp' : actualNorm D m z (fun l => adverse (X l))≤
      (Q.2.2:ℝ)+f+root*(highPay rs N cut false:ℝ) := by
    linarith only [hL2.2.2,hT]
  dsimp only
  rw [dominator_none_eq]
  dsimp only
  change actualNorm D m z (fun l => X l-4)/root≤_ ∧
    jointExpect D m m 0 z (fun l => adverse (X l))/root≤_ ∧
    actualNorm D m z (fun l => adverse (X l))/root≤_
  exact ⟨(normalize_payment _ _ _ _ _ hrt hroot (add_nonneg hqA hf0) hA').trans
      (by exact_mod_cast le_up ((Q.1+finePay rs cut)/sqrtDown N+highPay rs N cut false)),
    (normalize_payment _ _ _ _ _ hrt hroot (add_nonneg hqAn hf0) hAn').trans
      (by exact_mod_cast le_up ((Q.2.1+finePay rs cut)/sqrtDown N+highPay rs N cut true)),
    (normalize_payment _ _ _ _ _ hrt hroot (add_nonneg hqAp hf0) hAp').trans
      (by exact_mod_cast le_up ((Q.2.2+finePay rs cut)/sqrtDown N+highPay rs N cut false))⟩

#print axioms actual_unbounded_dominator_budget

end
end Swarm.BBFM7.UnboundedSourceDeficit
