import Swarm.Contributions.BBFM7FiniteMeanCompletion
import Swarm.Contributions.BBFM7FiniteCarryResidual

/-! The three normalized U=none signed-deficit outputs on the literal
jointExpect measure. Use separate first/second moment payments for the
coarse remainder: spending the L² payment on the one-sided first moment
would not justify the actual checker. -/

open Finset
open scoped BigOperators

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

def uterms (rs : List Row) (cut : ℕ) (m : ℕ) : List Term :=
  let sel := selected rs cut
  sel.map (fun r => ⟨coeff sel r,r.rho,m⟩)
def uinitial (rs : List Row) (cut : ℕ) : ℚ := unboundedInitial rs cut
def ustats (rs : List Row) (cut : ℕ) (_m : ℕ) : ℚ × ℚ × ℚ := unboundedStats rs cut

lemma affineEval_congr_RC (d : ℕ) (r₁ r₂ : ℕ → ℝ) (K : ℕ → ℕ)
    (c₁ c₂ : ℕ → ℝ) (x : ℝ) (f : ℝ → ℝ)
    (hr : ∀ i, r₁ i=r₂ i) (hc : ∀ i, c₁ i=c₂ i) :
    affineEval d r₁ K c₁ x f=affineEval d r₂ K c₂ x f := by
  induction d generalizing r₁ r₂ K c₁ c₂ x with
  | zero => rfl
  | succ d ih =>
    simp only [affineEval]
    rw [hr 0,hc 0]
    apply congrArg
    funext e
    exact ih (fun i => r₁ (i+1)) (fun i => r₂ (i+1)) (fun i => K (i+1))
      (fun i => c₁ (i+1)) (fun i => c₂ (i+1)) (x+c₂ 0*(e:ℝ))
      (fun i => hr (i+1)) (fun i => hc (i+1))

lemma uterms_length_eq_terms (rs : List Row) (cut m : ℕ) :
    (uterms rs cut m).length=(terms rs cut 0).length := by
  simp [uterms,terms]

lemma uterms_R_eq_terms (rs : List Row) (cut m i : ℕ) :
    R (uterms rs cut m) i=R (terms rs cut 0) i := by
  unfold R uterms terms
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (selected rs cut)[i]? <;> rfl

lemma uterms_C_eq_terms (rs : List Row) (cut m i : ℕ) :
    C (uterms rs cut m) i=C (terms rs cut 0) i := by
  unfold C uterms terms
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (selected rs cut)[i]? <;> rfl

lemma uterms_valid (rs : List Row) (cut m : ℕ)
    (ha : ∀ r∈rs, 0≤r.ac)
    (hr : ∀ r∈selected rs cut, 0≤r.rho ∧ r.rho<1) :
    ∀ t∈uterms rs cut m, ValidTerm t := by
  intro t ht
  unfold uterms at ht
  rcases List.mem_map.mp ht with ⟨r,hm,rfl⟩
  exact ⟨selected_ac_nonneg rs cut r ha,hr r hm⟩


def finePay (rs : List Row) (cut : ℕ) : ℚ :=
  4/(3*4096^2)+8*sumQ ((selected rs cut).map (fun r => r.ac/(2:ℚ)^(r.j+1)))

def highPay (rs : List Row) (N : ℚ) (cut : ℕ) (first : Bool) : ℚ :=
  1/10^8+sumQ ((remainder rs cut).map (fun r => coarseNorm r N first))

lemma ustats_eq_dominator_fold (rs : List Row) (cut m : ℕ) :
    ustats rs cut m =
      (selected rs cut).foldl (fun (ml,mh,var) r =>
        let c := sumQ (((selected rs cut).filter (fun s => r.j≤s.j)).map
          (fun s => s.ac/(2:ℚ)^(s.j-r.j)))
        let rho := r.rho
        (ml+down (c*(rho/(1-rho))),mh+up (c*(rho/(1-rho))),
          var+up (c*c*(rho/(1-rho)^2))))
        (uinitial rs cut,uinitial rs cut,0) := by
  unfold ustats unboundedStats terms uinitial unboundedInitial coeff unboundedStep
  rw [List.foldl_map]

theorem dominator_none_eq (rs : List Row) (N : ℚ) (cut m : ℕ) :
    dominator rs N cut 4 none =
      let p := ustats rs cut m
      let q := roundedPay p.1 p.2.1 p.2.2
      let f := finePay rs cut
      let rt := sqrtDown N
      (up ((q.1+f)/rt+highPay rs N cut false),
       up ((q.2.1+f)/rt+highPay rs N cut true),
       up ((q.2.2+f)/rt+highPay rs N cut false)) := by
  rw [ustats_eq_dominator_fold rs cut m]
  simp only [dominator,roundedPay,selected,remainder,uinitial,unboundedInitial,finePay,highPay]
  norm_num


lemma normalize_payment (u v w rt root : ℝ) (hrt : 0<rt) (hroot : rt≤root)
    (hv : 0≤v) (h : u≤v+root*w) :
    u/root≤v/rt+w := by
  have hr : 0<root := hrt.trans_le hroot
  calc
    u/root≤(v+root*w)/root := div_le_div_of_nonneg_right h hr.le
    _ = v/root+w := by field_simp [ne_of_gt hr]
    _ ≤ v/rt+w := by
      have hd := div_le_div_of_nonneg_left hv hrt hroot
      linarith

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
    (hlen : p+d=(uterms rs cut m).length)
    (hK : ∀ i<d, levelRow (s+i) m≤K (uterms rs cut m) (p+i))
    (hR : ∀ i<d, rho (levelTilt (s+i) z)≤R (uterms rs cut m) (p+i))
    (F H : (ℕ → ℕ) → ℝ) (hF0 : ∀ l, 0≤F l) (hH0 : ∀ l, 0≤H l)
    (hdom : ∀ l, CapOK D m l →
      scaledLoss D lam z l≤
        score (p+d) (C (uterms rs cut m)) (uinitial rs cut:ℝ)
          (windowExcess m s p d l)+F l+H l)
    (hF : actualNorm D m z F≤(finePay rs cut:ℝ))
    (hH : actualNorm D m z H≤Real.sqrt n*(highPay rs N cut false:ℝ))
    (hH1 : jointExpect D m m 0 z H≤Real.sqrt n*(highPay rs N cut true:ℝ)) :
    let q := dominator rs N cut 4 none
    actualNorm D m z (fun l => lam*meanLoss D z l-4)/Real.sqrt n≤(q.1:ℝ) ∧
    jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4))/Real.sqrt n≤(q.2.1:ℝ) ∧
    actualNorm D m z (fun l => max 0 (lam*meanLoss D z l-4))/Real.sqrt n≤(q.2.2:ℝ) := by
  let ts := uterms rs cut m
  let x := (uinitial rs cut:ℝ)
  let X := scaledLoss D lam z
  let Z := fun l => score (p+d) (C ts) x (windowExcess m s p d l)
  let P := ustats rs cut m
  let Q := roundedPay P.1 P.2.1 P.2.2
  let f := (finePay rs cut:ℝ)
  let root := Real.sqrt n
  have hv := uterms_valid rs cut m ha hr
  have hc (i : ℕ) : 0≤C ts i := by
    dsimp [C]
    exact_mod_cast (valid_getD ts hv i).1
  have hxQ : 0≤uinitial rs cut := by
    unfold uinitial
    apply sumQ_nonneg
    intro a ha'
    rcases List.mem_map.mp ha' with ⟨r,hm,rfl⟩
    exact ha r (List.mem_filter.mp hm).1
  have hx : 0≤x := by
    dsimp [x]
    exact_mod_cast hxQ
  have hZ (l : ℕ → ℕ) : 0≤Z l := score_nonneg _ _ _ hx hc _
  have hX (l : ℕ → ℕ) : 0≤X l := scaledLoss_nonneg D lam z hl hz hz1 l
  have hrR (i : ℕ) : 0≤R ts i := by
    dsimp [R]
    exact_mod_cast (valid_getD ts hv i).2.1
  have hrR1 (i : ℕ) : R ts i≤1 := by
    dsimp [R]
    exact_mod_cast (valid_getD ts hv i).2.2.le
  have hbounds := unbounded_stats_payoffs rs cut (K ts) ha hr
  have hAffine (f : ℝ → ℝ) :
      affineEval (terms rs cut 0).length (R (terms rs cut 0)) (K ts)
        (C (terms rs cut 0)) (unboundedInitial rs cut:ℝ) f =
      affineEval ts.length (R ts) (K ts) (C ts) x f := by
    dsimp [x]
    rw [← uterms_length_eq_terms rs cut m]
    exact affineEval_congr_RC _ _ _ _ _ _ _ _
      (fun i => (uterms_R_eq_terms rs cut m i).symm)
      (fun i => (uterms_C_eq_terms rs cut m i).symm)
  have hb1 := hbounds.1
  rw [hAffine signedEnvelope] at hb1
  have hb2 := hbounds.2.1
  rw [hAffine adverse] at hb2
  have hb3 := hbounds.2.2
  rw [hAffine adverseSquare] at hb3
  have hEnvJoint := source_window_score_le D m s p d z hz hD
    (R ts) (K ts) (C ts) x hx hc hrR hrR1 hK hR signedEnvelope
    (fun a b ha0 hab => signedEnvelope_mono a b ha0 hab)
  have hEnvAff : affineEval (p+d) (R ts) (K ts) (C ts) x signedEnvelope≤
      affineEval ts.length (R ts) (K ts) (C ts) x signedEnvelope := by
    rw [hlen]
  have hAdvJoint := source_window_score_le D m s p d z hz hD
    (R ts) (K ts) (C ts) x hx hc hrR hrR1 hK hR adverse
    (fun a b _ hab => adverse_mono a b hab)
  have hAdvAff : affineEval (p+d) (R ts) (K ts) (C ts) x adverse≤
      affineEval ts.length (R ts) (K ts) (C ts) x adverse := by
    rw [hlen]
  have hSqJoint := source_window_score_le D m s p d z hz hD
    (R ts) (K ts) (C ts) x hx hc hrR hrR1 hK hR adverseSquare
    (fun a b _ hab => adverseSquare_mono a b hab)
  have hSqAff : affineEval (p+d) (R ts) (K ts) (C ts) x adverseSquare≤
      affineEval ts.length (R ts) (K ts) (C ts) x adverseSquare := by
    rw [hlen]
  have hA : Real.sqrt (jointExpect D m m 0 z (fun l => signedEnvelope (Z l)))≤(Q.1:ℝ) := by
    have hs := Real.sqrt_le_sqrt (hEnvJoint.trans hEnvAff)
    exact hs.trans hb1
  have hAn : jointExpect D m m 0 z (fun l => adverse (Z l))≤(Q.2.1:ℝ) :=
    (hAdvJoint.trans hAdvAff).trans hb2
  have hAp : actualNorm D m z (fun l => adverse (Z l))≤(Q.2.2:ℝ) := by
    unfold actualNorm
    have he : (fun l => (adverse (Z l))^2) =
        (fun l => adverseSquare (Z l)) := by
      funext l
      rfl
    rw [he]
    exact (Real.sqrt_le_sqrt (hSqJoint.trans hSqAff)).trans hb3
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
  rw [dominator_none_eq rs N cut m]
  dsimp only
  change actualNorm D m z (fun l => X l-4)/root≤_ ∧
    jointExpect D m m 0 z (fun l => adverse (X l))/root≤_ ∧
    actualNorm D m z (fun l => adverse (X l))/root≤_
  exact ⟨(normalize_payment _ _ _ _ _ hrt hroot (add_nonneg hqA hf0) hA').trans
      (by
        apply cast_up_bound
        push_cast
        ring),
    (normalize_payment _ _ _ _ _ hrt hroot (add_nonneg hqAn hf0) hAn').trans
      (by
        apply cast_up_bound
        push_cast
        ring),
    (normalize_payment _ _ _ _ _ hrt hroot (add_nonneg hqAp hf0) hAp').trans
      (by
        apply cast_up_bound
        push_cast
        ring)⟩

/-- Exact unbounded fine payment, rather than the finite band's fixed
1/40. The remaining scalar sum is the geometric fine-level sum and
the actual predecessor is covered by its existing marginal norm. -/
theorem actual_finePay_budget (D m : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1)
    (rs : List Row) (cut : ℕ) (F : Finset ℕ) (a : ℕ → ℝ)
    (hi : ∀ i∈F, i<D)
    (hp : ∀ i∈F, (1/3:ℝ)≤SmallTilt.prob (levelTilt i z))
    (ha : ∀ i∈F, 0≤a i)
    (hs : ∑ i∈F,a i≤1/(6*(4096:ℝ)^2))
    (P : (ℕ → ℕ) → ℝ) (hP : actualNorm D m z P≤8)
    (c : ℝ) (hc : 0≤c)
    (hceq : c=(sumQ ((selected rs cut).map (fun r => r.ac/(2:ℚ)^(r.j+1))):ℝ)) :
    actualNorm D m z (fun l => (∑ i∈F,a i*(l i:ℝ))+c*P l)≤(finePay rs cut:ℝ) := by
  have hh := actualNorm_add D m z hz.le
    (fun l => ∑ i∈F,a i*(l i:ℝ)) (fun l => c*P l)
  rw [actualNorm_scale D m z hz.le c hc P] at hh
  have h1 := (fine_sum_norm D m z hz hz1 F a hi hp ha).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤8))
  have h2 := mul_le_mul_of_nonneg_left hP hc
  unfold finePay
  push_cast
  rw [← hceq]
  linarith only [hh,h1,h2]

#print axioms actual_finePay_budget

#print axioms dominator_none_eq
#print axioms actual_unbounded_dominator_budget

end
end Swarm.BBFM7.UnboundedSourceDeficit
