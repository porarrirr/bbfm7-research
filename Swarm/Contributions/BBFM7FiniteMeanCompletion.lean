import Swarm.Contributions.BBFM7FiniteCarryResidual

/-! The U=none comparator in DirectedScalarReplay does not require
an infinite probability space or a limiting argument. Complete the
mean of a finite clipped geometric by a nonnegative deterministic
translation, retaining its smaller variance. Only the artificial
comparator is a product; the source law remains jointExpect. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.FiniteMeanCompletion

open DirectedExp DirectedScalarReplay ClippedGeometricLaw
open DirectedDeficitArithmetic ClippedDeficitPayment
open DirectedFiniteDominator ExcessDecoder SourceDeficitWindow SourceDeficitPayment
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open OuterDependentMoments

noncomputable section

def infMean (r : ℝ) : ℝ := r/(1-r)
def infVar (r : ℝ) : ℝ := r/(1-r)^2
def missing (r : ℝ) (K : ℕ) : ℝ := r^(K+1)/(1-r)

lemma missing_nonneg (r : ℝ) (K : ℕ) (hr : 0≤r) (hr1 : r<1) :
    0≤missing r K :=
  div_nonneg (pow_nonneg hr _) (sub_nonneg.mpr hr1.le)

theorem clipped_mean_completion (r : ℝ) (K : ℕ) (hr1 : r<1) :
    clippedMean r K+missing r K=infMean r := by
  rw [clippedMean_closed r hr1]
  unfold missing infMean
  rw [pow_succ]
  field_simp [show 1-r≠0 by linarith]
  ring

/-- Exact variance deficit: no measure, infinite sum or limit. -/
theorem clipped_variance_gap (r : ℝ) (K : ℕ) (hr1 : r<1) :
    infVar r-(clippedSecond r K-clippedMean r K^2)=
      r^(K+1)*((2*(K:ℝ)+1)*(1-r)+r^(K+1))/(1-r)^2 := by
  rw [clippedSecond_closed r hr1,clippedMean_closed r hr1]
  unfold infVar
  rw [pow_succ]
  field_simp [show 1-r≠0 by linarith]
  ring

theorem clipped_var_le_inf (r : ℝ) (K : ℕ) (hr : 0≤r) (hr1 : r<1) :
    clippedSecond r K-clippedMean r K^2 ≤ infVar r := by
  have h := clipped_variance_gap r K hr1
  have hp : 0≤r^(K+1)*((2*(K:ℝ)+1)*(1-r)+r^(K+1))/(1-r)^2 := by
    apply div_nonneg _ (sq_nonneg _)
    exact mul_nonneg (pow_nonneg hr _)
      (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr1.le)) (pow_nonneg hr _))
  linarith only [h,hp]

def missingTotal : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → (ℕ → ℝ) → ℝ
  | 0, _, _, _ => 0
  | n+1, r, K, c => c 0*missing (r 0) (K 0)+
      missingTotal n (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))

def meanTotal : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | n+1, r, c => c 0*infMean (r 0)+meanTotal n (fun i => r (i+1)) (fun i => c (i+1))

def varTotal : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | n+1, r, c => c 0^2*infVar (r 0)+varTotal n (fun i => r (i+1)) (fun i => c (i+1))

theorem missingTotal_nonneg (n : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1) (hc : ∀ i, 0≤c i) :
    0≤missingTotal n r K c := by
  induction n generalizing r K c with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (mul_nonneg (hc 0) (missing_nonneg _ _ (hr 0) (hr1 0)))
      (ih _ _ _ (fun i => hr (i+1)) (fun i => hr1 (i+1)) (fun i => hc (i+1)))

theorem totalMean_completed (n : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (hr1 : ∀ i, r i<1) :
    totalMean n r K c+missingTotal n r K c=meanTotal n r c := by
  induction n generalizing r K c with
  | zero => simp [totalMean,missingTotal,meanTotal]
  | succ n ih =>
    simp only [totalMean,missingTotal,meanTotal]
    rw [show c 0*clippedMean (r 0) (K 0)+
        totalMean n (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))+
        (c 0*missing (r 0) (K 0)+
        missingTotal n (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))) =
        c 0*(clippedMean (r 0) (K 0)+missing (r 0) (K 0))+
        (totalMean n (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))+
        missingTotal n (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))) by ring]
    rw [clipped_mean_completion _ _ (hr1 0),ih _ _ _ (fun i => hr1 (i+1))]

theorem totalVar_le_inf (n : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1) :
    totalVar n r K c≤varTotal n r c := by
  induction n generalizing r K c with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_le_add
      (mul_le_mul_of_nonneg_left (clipped_var_le_inf _ _ (hr 0) (hr1 0)) (sq_nonneg _))
      (ih _ _ _ (fun i => hr (i+1)) (fun i => hr1 (i+1)))

lemma affine_translate_le (n : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (x t : ℝ) (ht : 0≤t) (hx : 0≤x) (hc : ∀ i, 0≤c i)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i≤1)
    (f : ℝ → ℝ) (hf : ∀ a b, 0≤a → a≤b → f a≤f b) :
    affineEval n r K c x f≤affineEval n r K c (x+t) f := by
  rw [affineEval_eq,affineEval_eq]
  apply clipJoint_mono n r K hr hr1
  intro e
  apply hf _ _ (score_nonneg _ _ _ hx hc _)
  unfold score
  linarith

/-- Soundness of the unchanged signed payment using the unbounded
geometric mean and variance, uniformly in arbitrary finite caps. -/
theorem completed_roundedPay (n : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (x : ℝ) (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1)
    (hc : ∀ i, 0≤c i) (hx : 0≤x)
    (ml mh v : ℚ) (hl0 : 0≤ml) (hv0 : 0≤v)
    (hl : (ml:ℝ)≤x+meanTotal n r c)
    (hu : x+meanTotal n r c≤(mh:ℝ)) (hv : varTotal n r c≤(v:ℝ)) :
    Real.sqrt (affineEval n r K c x signedEnvelope)≤((roundedPay ml mh v).1:ℝ) ∧
    affineEval n r K c x adverse≤((roundedPay ml mh v).2.1:ℝ) ∧
    Real.sqrt (affineEval n r K c x adverseSquare)≤((roundedPay ml mh v).2.2:ℝ) := by
  let t := missingTotal n r K c
  have ht : 0≤t := missingTotal_nonneg n r K c hr hr1 hc
  have hmean : x+t+totalMean n r K c=x+meanTotal n r c := by
    have h := totalMean_completed n r K c hr1
    dsimp [t]
    linarith only [h]
  have hr' (i : ℕ) : r i≤1 := (hr1 i).le
  have h := roundedPay_sound n r K hr hr' c (x+t) ml mh v hl0 hv0
    (by rw [hmean]; exact hl) (by rw [hmean]; exact hu)
    ((totalVar_le_inf n r K c hr hr1).trans hv)
  exact ⟨(Real.sqrt_le_sqrt (affine_translate_le n r K c x t ht hx hc hr hr'
    signedEnvelope signedEnvelope_mono)).trans h.1,
    (affine_translate_le n r K c x t ht hx hc hr hr' adverse
      (fun a b _ hab => adverse_mono a b hab)).trans h.2.1,
    (Real.sqrt_le_sqrt (affine_translate_le n r K c x t ht hx hc hr hr'
      adverseSquare (fun a b _ hab => adverseSquare_mono a b hab))).trans h.2.2⟩

/-- Unbounded branch uses arbitrary finite caps for semantics, but the
scalar fold is independent of those caps, exactly as in #422. -/
def uterms (rs : List Row) (cut m : ℕ) : List Term :=
  (selected rs cut).map (fun r => ⟨coeff (rs.filter (fun r => r.j≤cut+12)) r,r.rho,m⟩)

def uinitial (rs : List Row) (cut : ℕ) : ℚ :=
  sumQ ((selected rs cut).map Row.ac)

def ustep (p : ℚ × ℚ × ℚ) (t : Term) : ℚ × ℚ × ℚ :=
  let a := t.ratio/(1-t.ratio)
  let v := t.ratio/(1-t.ratio)^2
  (p.1+down (t.coeff*a),p.2.1+up (t.coeff*a),p.2.2+up (t.coeff*t.coeff*v))

def ustats (rs : List Row) (cut _m : ℕ) : ℚ × ℚ × ℚ :=
  let sel := selected rs cut
  let x := uinitial rs cut
  sel.foldl (fun x r =>
    let c := coeff sel r
    let rho := r.rho
    let g := (rho/(1-rho),rho/(1-rho),rho/(1-rho)^2)
    (x.1+down (c*g.1),x.2.1+up (c*g.2.1),x.2.2+up (c*c*g.2.2))) (x,x,0)

theorem uterms_valid (rs : List Row) (cut m : ℕ)
    (ha : ∀ r ∈ rs, 0≤r.ac)
    (hr : ∀ r ∈ selected rs cut, 0≤r.rho ∧ r.rho<1) :
    ∀ t ∈ uterms rs cut m, ValidTerm t := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨r,hm,rfl⟩
  exact ⟨selected_ac_nonneg rs cut r ha,hr r hm⟩

lemma R_tail (t : Term) (ts : List Term) :
    (fun i => R (t::ts) (i+1))=R ts := by
  funext i
  rfl

lemma C_tail (t : Term) (ts : List Term) :
    (fun i => C (t::ts) (i+1))=C ts := by
  funext i
  rfl

lemma meanTotal_cons (t : Term) (ts : List Term) :
    meanTotal (t::ts).length (R (t::ts)) (C (t::ts)) =
      (t.coeff:ℝ)*infMean (t.ratio:ℝ)+meanTotal ts.length (R ts) (C ts) := by
  simp only [List.length_cons,meanTotal]
  rw [R_tail t ts,C_tail t ts]
  simp [R,C]

lemma varTotal_cons (t : Term) (ts : List Term) :
    varTotal (t::ts).length (R (t::ts)) (C (t::ts)) =
      (t.coeff:ℝ)^2*infVar (t.ratio:ℝ)+varTotal ts.length (R ts) (C ts) := by
  simp only [List.length_cons,varTotal]
  rw [R_tail t ts,C_tail t ts]
  simp [R,C]

theorem ufold_sound (ts : List Term) (p : ℚ × ℚ × ℚ) (x y : ℝ)
    (hv : ∀ t ∈ ts, ValidTerm t) (hp0 : 0≤p.1) (hpV : 0≤p.2.2)
    (hl : (p.1:ℝ)≤x) (hu : x≤(p.2.1:ℝ)) (hV : y≤(p.2.2:ℝ)) :
    let q := ts.foldl ustep p
    0≤q.1 ∧ 0≤q.2.2 ∧ (q.1:ℝ)≤x+meanTotal ts.length (R ts) (C ts) ∧
      x+meanTotal ts.length (R ts) (C ts)≤(q.2.1:ℝ) ∧
      y+varTotal ts.length (R ts) (C ts)≤(q.2.2:ℝ) := by
  induction ts generalizing p x y with
  | nil =>
    simpa only [List.foldl_nil,List.length_nil,meanTotal,varTotal,add_zero] using
      And.intro hp0 (And.intro hpV (And.intro hl (And.intro hu hV)))
  | cons t ts ih =>
    rcases hv t (by simp) with ⟨hc,hr,hr1⟩
    let a : ℚ := t.ratio/(1-t.ratio)
    let v : ℚ := t.ratio/(1-t.ratio)^2
    have ha : 0≤a := div_nonneg hr (sub_nonneg.mpr hr1.le)
    have hv0 : 0≤v := div_nonneg hr (sq_nonneg _)
    have haR : (a:ℝ)=infMean (t.ratio:ℝ) := by simp [a,infMean]
    have hvR : (v:ℝ)=infVar (t.ratio:ℝ) := by simp [v,infVar]
    have hlow : (down (t.coeff*a):ℝ)≤(t.coeff:ℝ)*(a:ℝ) := by
      exact_mod_cast down_le (t.coeff*a)
    have hhigh : (t.coeff:ℝ)*(a:ℝ)≤(up (t.coeff*a):ℝ) := by
      exact_mod_cast le_up (t.coeff*a)
    have hvar : (t.coeff:ℝ)^2*(v:ℝ)≤(up (t.coeff*t.coeff*v):ℝ) := by
      rw [pow_two]
      exact_mod_cast le_up (t.coeff*t.coeff*v)
    have h1 : 0≤(ustep p t).1 := add_nonneg hp0 (down_nonneg _ (mul_nonneg hc ha))
    have h2 : 0≤(ustep p t).2.2 := add_nonneg hpV
      ((mul_nonneg (mul_nonneg hc hc) hv0).trans (le_up _))
    have h3 : ((ustep p t).1:ℝ)≤x+(t.coeff:ℝ)*infMean (t.ratio:ℝ) := by
      dsimp [ustep]
      push_cast
      rw [←haR]
      linarith only [hl,hlow]
    have h4 : x+(t.coeff:ℝ)*infMean (t.ratio:ℝ)≤((ustep p t).2.1:ℝ) := by
      dsimp [ustep]
      push_cast
      rw [←haR]
      linarith only [hu,hhigh]
    have h5 : y+(t.coeff:ℝ)^2*infVar (t.ratio:ℝ)≤((ustep p t).2.2:ℝ) := by
      dsimp [ustep]
      push_cast
      rw [←hvR]
      linarith only [hV,hvar]
    have hh := ih (ustep p t) _ _ (fun u hm => hv u (by simp [hm])) h1 h2 h3 h4 h5
    dsimp only at hh ⊢
    rw [List.foldl_cons,meanTotal_cons,varTotal_cons]
    simpa only [add_assoc] using hh

theorem ustats_eq_uterm_fold (rs : List Row) (cut m : ℕ) :
    ustats rs cut m = (uterms rs cut m).foldl ustep (uinitial rs cut,uinitial rs cut,0) := by
  unfold ustats uterms selected uinitial
  rw [List.foldl_map]
  have hfun : (fun x r =>
      let c := coeff (rs.filter (fun r => r.j≤cut+12)) r
      let rho := r.rho
      let g := (rho/(1-rho),rho/(1-rho),rho/(1-rho)^2)
      (x.1+down (c*g.1),x.2.1+up (c*g.2.1),x.2.2+up (c*c*g.2.2))) =
      (fun x r => ustep x ⟨coeff (rs.filter (fun r => r.j≤cut+12)) r,r.rho,m⟩) := by
    funext x r
    rfl
  dsimp only
  rw [hfun]

/-- Exact pre-normalization payment of the U=none branch, on the
actual source window (not on an abstract independent actual lag law).
The cap m is sufficient at all physical levels, including absent rows. -/
theorem actual_window_unbounded_pay (D m s p d : ℕ) (z : ℝ) (hz : 0<z)
    (hD : s+d≤D) (rs : List Row) (cut : ℕ)
    (ha : ∀ r ∈ rs, 0≤r.ac)
    (hr : ∀ r ∈ selected rs cut, 0≤r.rho ∧ r.rho<1)
    (hlen : p+d=(uterms rs cut m).length)
    (hK : ∀ i<d, levelRow (s+i) m≤K (uterms rs cut m) (p+i))
    (hR : ∀ i<d, rho (levelTilt (s+i) z)≤R (uterms rs cut m) (p+i)) :
    let ts := uterms rs cut m
    let x := (uinitial rs cut:ℝ)
    let Z := fun l => score (p+d) (C ts) x (windowExcess m s p d l)
    let st := ustats rs cut m
    let q := roundedPay st.1 st.2.1 st.2.2
    actualNorm D m z (fun l => Real.sqrt (signedEnvelope (Z l)))≤(q.1:ℝ) ∧
    jointExpect D m m 0 z (fun l => adverse (Z l))≤(q.2.1:ℝ) ∧
    actualNorm D m z (fun l => adverse (Z l))≤(q.2.2:ℝ) := by
  let ts := uterms rs cut m
  let x := uinitial rs cut
  let st := ustats rs cut m
  have hx : 0≤x := sumQ_nonneg _ (by
    intro a h
    rcases List.mem_map.mp h with ⟨r,hm,rfl⟩
    exact ha r (List.mem_filter.mp hm).1)
  have hv := uterms_valid rs cut m ha hr
  have hr0 (i : ℕ) : 0≤R ts i := by
    dsimp [R]
    exact_mod_cast (valid_getD ts hv i).2.1
  have hr1 (i : ℕ) : R ts i<1 := by
    dsimp [R]
    exact_mod_cast (valid_getD ts hv i).2.2
  have hc (i : ℕ) : 0≤C ts i := by
    dsimp [C]
    exact_mod_cast (valid_getD ts hv i).1
  have hs := ufold_sound ts (x,x,0) (x:ℝ) 0 hv hx le_rfl le_rfl le_rfl (by norm_num)
  rw [← ustats_eq_uterm_fold rs cut m] at hs
  dsimp only at hs
  simp only [zero_add] at hs
  have hpay := completed_roundedPay ts.length (R ts) (K ts) (C ts) (x:ℝ)
    hr0 hr1 hc (by exact_mod_cast hx) st.1 st.2.1 st.2.2 hs.1 hs.2.1
    hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  have hr' (i : ℕ) : R ts i≤1 := (hr1 i).le
  have hF := source_window_score_le D m s p d z hz hD (R ts) (K ts) (C ts) (x:ℝ)
    (by exact_mod_cast hx) hc hr0 hr' hK hR signedEnvelope signedEnvelope_mono
  have hA := source_window_score_le D m s p d z hz hD (R ts) (K ts) (C ts) (x:ℝ)
    (by exact_mod_cast hx) hc hr0 hr' hK hR adverse (fun a b _ h => adverse_mono a b h)
  have hB := source_window_score_le D m s p d z hz hD (R ts) (K ts) (C ts) (x:ℝ)
    (by exact_mod_cast hx) hc hr0 hr' hK hR adverseSquare (fun a b _ h => adverseSquare_mono a b h)
  rw [←hlen] at hpay
  dsimp only
  unfold actualNorm
  have hsq : (fun l => (Real.sqrt (signedEnvelope
      (score (p+d) (C ts) (x:ℝ) (windowExcess m s p d l))))^2) =
      (fun l => signedEnvelope (score (p+d) (C ts) (x:ℝ) (windowExcess m s p d l))) := by
    funext l
    apply Real.sq_sqrt
    unfold signedEnvelope
    exact (by norm_num : (0:ℝ)≤16).trans (le_max_left _ _)
  rw [hsq]
  exact ⟨(Real.sqrt_le_sqrt hF).trans hpay.1,hA.trans hpay.2.1,
    (Real.sqrt_le_sqrt hB).trans hpay.2.2⟩

#print axioms clipped_variance_gap
#print axioms completed_roundedPay
#print axioms actual_window_unbounded_pay

end
end Swarm.BBFM7.FiniteMeanCompletion
