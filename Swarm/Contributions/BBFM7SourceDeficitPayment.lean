import Swarm.Contributions.BBFM7SourceDeficitWindow

/-! Source-level transport of all three signed-deficit budgets from the
actual #422 finite dominator. The residual is paid under the SAME joint
law. No independent coupling of that residual with comparison variables
is required. -/

namespace Swarm.BBFM7.SourceDeficitPayment

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open OuterDependentMoments ExcessDecoder SourceDeficitWindow
open ClippedGeometricLaw ClippedDeficitPayment DirectedFiniteDominator
open DirectedScalarReplay

noncomputable section

def actualNorm (D m : ℕ) (z : ℝ) (f : (ℕ → ℕ) → ℝ) : ℝ :=
  Real.sqrt (jointExpect D m m 0 z (fun l => (f l)^2))

lemma actualNorm_add (D m : ℕ) (z : ℝ) (hz : 0≤z)
    (f g : (ℕ → ℕ) → ℝ) :
    actualNorm D m z (fun l => f l+g l) ≤
      actualNorm D m z f+actualNorm D m z g := by
  let A := jointExpect D m m 0 z (fun l => (f l)^2)
  let B := jointExpect D m m 0 z (fun l => (g l)^2)
  let C := jointExpect D m m 0 z (fun l => f l*g l)
  have hA : 0≤A := joint_nonneg_all D m m 0 le_rfl z hz _ (fun _ => sq_nonneg _)
  have hB : 0≤B := joint_nonneg_all D m m 0 le_rfl z hz _ (fun _ => sq_nonneg _)
  have hcs : C^2≤A*B := joint_cauchy_schwarz D m m 0 le_rfl z hz f g
  have hsq : (Real.sqrt A*Real.sqrt B)^2=A*B := by
    rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
  have hC : C≤Real.sqrt A*Real.sqrt B := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0<C+Real.sqrt A*Real.sqrt B by
        have h0 := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
        linarith)
    nlinarith only [hp,hcs,hsq]
  have he : (fun l => (f l+g l)^2) =
      (fun l => (f l)^2+2*(f l*g l)+(g l)^2) := by
    funext l
    ring
  have hE : jointExpect D m m 0 z (fun l => (f l+g l)^2)=A+2*C+B := by
    rw [he,OuterDependentMoments.joint_add D m m 0 le_rfl z hz,OuterDependentMoments.joint_add D m m 0 le_rfl z hz,
      joint_scale D m m 0 le_rfl z hz]
  have hle : jointExpect D m m 0 z (fun l => (f l+g l)^2) ≤
      (Real.sqrt A+Real.sqrt B)^2 := by
    rw [hE,add_sq,Real.sq_sqrt hA,Real.sq_sqrt hB]
    linarith only [hC]
  unfold actualNorm
  change Real.sqrt (jointExpect D m m 0 z (fun l => (f l+g l)^2)) ≤
    Real.sqrt A+Real.sqrt B
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq_eq_abs _ |>.trans
    (abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

lemma pointwise_signed_residual (X Z R : ℝ) (hX : 0≤X) (hZ : 0≤Z)
    (hR : 0≤R) (h : X≤Z+R) :
    (X-4)^2 ≤ (|min X Z-4|+R)^2 ∧
      (min X Z-4)^2 ≤ signedEnvelope Z ∧
      adverse X ≤ adverse Z+R := by
  let Y := min X Z
  have hY : 0≤Y := le_min hX hZ
  have hYZ : Y≤Z := min_le_right _ _
  have hYX : Y≤X := min_le_left _ _
  have hd : X-Y≤R := by
    dsimp [Y]
    rcases le_total X Z with h'|h'
    · rw [min_eq_left h']
      linarith
    · rw [min_eq_right h']
      linarith
  have ht := abs_add_le (Y-4) (X-Y)
  rw [show Y-4+(X-Y)=X-4 by ring,abs_of_nonneg (sub_nonneg.mpr hYX)] at ht
  have habs : |X-4|≤|Y-4|+R := by linarith
  have hs := pow_le_pow_left₀ (abs_nonneg (X-4)) habs 2
  rw [sq_abs] at hs
  have h2 : (Y-4)^2≤signedEnvelope Z :=
    (le_max_right _ _).trans (signedEnvelope_mono Y Z hY hYZ)
  have h3 : adverse X≤adverse Z+R := by
    unfold adverse
    apply max_le
    · exact add_nonneg (le_max_left _ _) hR
    · have h' : Z-4≤max 0 (Z-4) := le_max_right _ _
      linarith
  exact ⟨hs,h2,h3⟩

/-- Residual transfer without constructing a joint coupling. Pointwise
truncate X by the score Z under the actual source measure. Only the
monotone signed majorant and adverse payoffs are compared to the
independent clipped law. -/
theorem actual_residual_payment (D m : ℕ) (z : ℝ) (hz : 0≤z)
    (X Z R : (ℕ → ℕ) → ℝ)
    (hX : ∀ l, 0≤X l) (hZ : ∀ l, 0≤Z l) (hR : ∀ l, 0≤R l)
    (hdom : ∀ l, CapOK D m l → X l≤Z l+R l)
    (eps A An Ap : ℝ)
    (hres : actualNorm D m z R≤eps)
    (hA : Real.sqrt (jointExpect D m m 0 z (fun l => signedEnvelope (Z l)))≤A)
    (hAn : jointExpect D m m 0 z (fun l => adverse (Z l))≤An)
    (hAp : actualNorm D m z (fun l => adverse (Z l))≤Ap) :
    actualNorm D m z (fun l => X l-4)≤A+eps ∧
      jointExpect D m m 0 z (fun l => adverse (X l))≤An+eps ∧
      actualNorm D m z (fun l => adverse (X l))≤Ap+eps := by
  let Y := fun l => |min (X l) (Z l)-4|
  have h1 : actualNorm D m z (fun l => X l-4)≤
      actualNorm D m z (fun l => Y l+R l) := by
    unfold actualNorm
    apply Real.sqrt_le_sqrt
    apply joint_mono_cap D m m 0 le_rfl z hz
    intro l hl
    exact (pointwise_signed_residual _ _ _ (hX l) (hZ l) (hR l) (hdom l hl)).1
  have hY : actualNorm D m z Y≤A := by
    unfold actualNorm
    apply le_trans (Real.sqrt_le_sqrt _) hA
    apply joint_mono_cap D m m 0 le_rfl z hz
    intro l hl
    dsimp [Y]
    rw [sq_abs]
    exact (pointwise_signed_residual _ _ _ (hX l) (hZ l) (hR l) (hdom l hl)).2.1
  have hRmean : jointExpect D m m 0 z R≤eps :=
    (joint_expect_le_sqrt_sq D m m 0 le_rfl z hz R).trans hres
  have h2 := joint_mono_cap D m m 0 le_rfl z hz
    (fun l => adverse (X l)) (fun l => adverse (Z l)+R l)
    (fun l hl => (pointwise_signed_residual _ _ _ (hX l) (hZ l) (hR l) (hdom l hl)).2.2)
  rw [OuterDependentMoments.joint_add D m m 0 le_rfl z hz] at h2
  have h3 : actualNorm D m z (fun l => adverse (X l))≤
      actualNorm D m z (fun l => adverse (Z l)+R l) := by
    unfold actualNorm
    apply Real.sqrt_le_sqrt
    apply joint_mono_cap D m m 0 le_rfl z hz
    intro l hl
    exact pow_le_pow_left₀ (le_max_left _ _)
      (pointwise_signed_residual _ _ _ (hX l) (hZ l) (hR l) (hdom l hl)).2.2 2
  exact ⟨h1.trans ((actualNorm_add D m z hz Y R).trans (add_le_add hY hres)),
    h2.trans (add_le_add hAn hRmean),
    h3.trans ((actualNorm_add D m z hz (fun l => adverse (Z l)) R).trans
      (add_le_add hAp hres))⟩

/-- This is the source endpoint for the unmodified finite dominator.
The only remaining source-specific premises are deterministic row
enclosures and the omitted-level/carry remainder. None of the three
signed moments or any comparison-law moment is an input. -/
theorem actual_finite_dominator_budget (D m s p d : ℕ) (lam z : ℝ)
    (hl : 0≤lam) (hz : 0<z) (hz1 : z≤1)
    (hD : s+d≤D) (rs : List Row) (N U : ℚ) (cut : ℕ)
    (hU : 0≤U) (ha : ∀ r ∈ rs, 0≤r.ac) (ht : ∀ r ∈ rs, 0<r.tl)
    (hr : ∀ r ∈ selected rs cut, 0≤r.rho ∧ r.rho<1)
    (hlen : p+d=(terms rs cut U).length)
    (hK : ∀ i<d, levelRow (s+i) m≤K (terms rs cut U) (p+i))
    (hR : ∀ i<d, rho (levelTilt (s+i) z)≤R (terms rs cut U) (p+i))
    (res : (ℕ → ℕ) → ℝ) (hres0 : ∀ l, 0≤res l)
    (hdom : ∀ l, CapOK D m l →
      scaledLoss D lam z l≤
        score (p+d) (C (terms rs cut U)) (initial rs cut U:ℝ)
          (windowExcess m s p d l)+res l)
    (hres : actualNorm D m z res≤1/40) :
    let q := dominator rs N cut 4 (some U)
    actualNorm D m z (fun l => lam*meanLoss D z l-4)≤(q.1:ℝ) ∧
    jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4))≤(q.2.1:ℝ) ∧
    actualNorm D m z (fun l => max 0 (lam*meanLoss D z l-4))≤(q.2.2:ℝ) := by
  let ts := terms rs cut U
  let x := (initial rs cut U:ℝ)
  let X := scaledLoss D lam z
  let Z := fun l => score (p+d) (C ts) x (windowExcess m s p d l)
  let q := dominator rs N cut 4 (some U)
  have hv := terms_valid rs cut U ha hr
  have hr0 (i : ℕ) : 0≤R ts i := show (0:ℝ) ≤ ((ts.getD i default).ratio:ℝ) by exact_mod_cast (valid_getD ts hv i).2.1
  have hr1 (i : ℕ) : R ts i≤1 := show ((ts.getD i default).ratio:ℝ) ≤ 1 by exact_mod_cast (valid_getD ts hv i).2.2.le
  have hc (i : ℕ) : 0≤C ts i := show (0:ℝ) ≤ ((ts.getD i default).coeff:ℝ) by exact_mod_cast (valid_getD ts hv i).1
  have hx : 0≤x := show (0:ℝ) ≤ (initial rs cut U:ℝ) by exact_mod_cast initial_nonneg rs cut U hU ha ht
  have hZ (l : ℕ → ℕ) : 0≤Z l := score_nonneg _ _ _ hx hc _
  have hF := source_window_score_le D m s p d z hz hD (R ts) (K ts) (C ts) x
    hx hc hr0 hr1 hK hR signedEnvelope signedEnvelope_mono
  have h1 := source_window_score_le D m s p d z hz hD (R ts) (K ts) (C ts) x
    hx hc hr0 hr1 hK hR adverse (fun a b _ h => adverse_mono a b h)
  have h2 := source_window_score_le D m s p d z hz hD (R ts) (K ts) (C ts) x
    hx hc hr0 hr1 hK hR adverseSquare (fun a b _ h => adverseSquare_mono a b h)
  have hpay := finite_dominator_payoffs rs N U cut hU ha ht hr
  dsimp only at hpay
  rw [← hlen] at hpay
  let AF := Real.sqrt (affineEval (p+d) (R ts) (K ts) (C ts) x signedEnvelope)
  let A1 := affineEval (p+d) (R ts) (K ts) (C ts) x adverse
  let A2 := Real.sqrt (affineEval (p+d) (R ts) (K ts) (C ts) x adverseSquare)
  have h := actual_residual_payment D m z hz.le X Z res
    (fun l => scaledLoss_nonneg D lam z hl hz hz1 l) hZ hres0 hdom
    (1/40) AF A1 A2 hres (Real.sqrt_le_sqrt hF) h1 (Real.sqrt_le_sqrt h2)
  exact ⟨h.1.trans hpay.1,h.2.1.trans hpay.2.1,h.2.2.trans hpay.2.2⟩

#print axioms actual_residual_payment
#print axioms actual_finite_dominator_budget

end
end Swarm.BBFM7.SourceDeficitPayment
