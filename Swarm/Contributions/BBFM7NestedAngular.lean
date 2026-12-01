import Swarm.Contributions.BBFM7IntegratedChordSource

/-! Optimal first-moment-only simultaneous angular recovery. The
dependence of the actual carry coordinates is left completely intact.
The bound is a positive Gaussian mixture with one term per selected
layer, not a product of marginal expectations. -/

open Finset MeasureTheory
open scoped BigOperators

namespace Swarm.BBFM7.NestedAngular

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open RetainedFourier.SignedError
open ActualSignedArc128
open IntegratedChordSource

noncomputable section

structure Layer where
  j : ℕ
  c : ℝ
  f : ℝ

structure LayerOK (d m : ℕ) (z : ℝ) (x : Layer) : Prop where
  index : x.j < d
  row : 0 < levelRow x.j m
  nonneg : 0 ≤ x.c
  flo : 0 ≤ x.f
  fhi : x.f ≤ 1
  mean : jointExpect d m m 0 z (fraction x.j m) ≤ x.f

def pathReward (m : ℕ) (s : ℝ) (l : ℕ → ℕ) : List Layer → ℝ
  | [] => 1
  | x::xs => reward x.j m x.c s l * pathReward m s l xs

def envelope (s : ℝ) : List Layer → ℝ
  | [] => 1
  | x::xs => x.f + Real.exp (-(x.c*s^2))*(envelope s xs-x.f)

/-- Consecutive caps must be in ascending order for every integrated
mixture coefficient to be nonnegative. -/
def Ordered (p : ℝ) : List Layer → Prop
  | [] => p ≤ 1
  | x::xs => p ≤ x.f ∧ Ordered x.f xs

def payoff (J : ℝ → ℝ) (D p : ℝ) : List Layer → ℝ
  | [] => (1-p)*J D
  | x::xs => (x.f-p)*J D + payoff J (D+x.c) x.f xs

theorem pathReward_bounds (d m : ℕ) (z s : ℝ) (l : ℕ → ℕ)
    (hcap : CapOK d m l) (xs : List Layer)
    (hvalid : ∀ x ∈ xs, LayerOK d m z x) :
    0 ≤ pathReward m s l xs ∧ pathReward m s l xs ≤ 1 := by
  induction xs with
  | nil => simp [pathReward]
  | cons x xs ih =>
    have hx := hvalid x (by simp)
    have ht := ih (fun y hy => hvalid y (by simp [hy]))
    have hf := fraction_bounds d m x.j hx.index hx.row l hcap
    have hq : reward x.j m x.c s l ≤ 1 := by
      unfold reward
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (mul_nonneg hx.nonneg (sq_nonneg s)) (sub_nonneg.mpr hf.2)))
    have hq0 : 0 ≤ reward x.j m x.c s l := Real.exp_nonneg _
    change 0 ≤ reward x.j m x.c s l * pathReward m s l xs ∧
      reward x.j m x.c s l * pathReward m s l xs ≤ 1
    exact ⟨mul_nonneg hq0 ht.1, by
      calc
        _ ≤ 1*1 := mul_le_mul hq ht.2 ht.1 (by norm_num)
        _ = _ := one_mul _⟩

/-- This uses the joint law only through its normalized positive
linearity. No joint moments, independence or pairwise correlations.
The order is arbitrary here; ascending caps give the optimal envelope. -/
theorem joint_nested_bound (d m : ℕ) (z s : ℝ) (hz : 0 ≤ z)
    (xs : List Layer) (hvalid : ∀ x ∈ xs, LayerOK d m z x) :
    jointExpect d m m 0 z (fun l => pathReward m s l xs) ≤ envelope s xs := by
  induction xs with
  | nil =>
    simp [pathReward,envelope,joint_const d m m 0 le_rfl z hz]
  | cons x xs ih =>
    have hx := hvalid x (by simp)
    have htail : ∀ y ∈ xs, LayerOK d m z y :=
      fun y hy => hvalid y (by simp [hy])
    have hi := ih htail
    let q := Real.exp (-(x.c*s^2))
    have hq0 : 0 ≤ q := Real.exp_nonneg _
    have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hx.nonneg (sq_nonneg s)))
    have hp (l : ℕ → ℕ) (hl : CapOK d m l) :
        reward x.j m x.c s l * pathReward m s l xs ≤
          q*pathReward m s l xs+(1-q)*fraction x.j m l+0 := by
      have hf := fraction_bounds d m x.j hx.index hx.row l hl
      have ht := pathReward_bounds d m z s l hl xs htail
      have hsec := JointGaussianRecoveredDamping.exp_secant
        (-(x.c*s^2)) 0 (fraction x.j m l) hf.1 hf.2
      rw [Real.exp_zero] at hsec
      have hh : reward x.j m x.c s l ≤ q+(1-q)*fraction x.j m l := by
        unfold reward
        rw [show -(x.c*s^2*(1-fraction x.j m l)) =
          (1-fraction x.j m l)*(-(x.c*s^2))+fraction x.j m l*0 by ring]
        dsimp [q]
        nlinarith only [hsec]
      calc
        _ ≤ (q+(1-q)*fraction x.j m l)*pathReward m s l xs :=
          mul_le_mul_of_nonneg_right hh ht.1
        _ = q*pathReward m s l xs+
            ((1-q)*fraction x.j m l)*pathReward m s l xs := by ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left ht.2
            (mul_nonneg (sub_nonneg.mpr hq1) hf.1)
          linarith only [h]
    have h := joint_mono_cap d m m 0 le_rfl z hz
      (fun l => reward x.j m x.c s l*pathReward m s l xs)
      (fun l => q*pathReward m s l xs+(1-q)*fraction x.j m l+0) hp
    rw [joint_linear d m m 0 le_rfl z hz] at h
    have h1 := mul_le_mul_of_nonneg_left hi hq0
    have h2 := mul_le_mul_of_nonneg_left hx.mean (sub_nonneg.mpr hq1)
    change jointExpect d m m 0 z
      (fun l => reward x.j m x.c s l*pathReward m s l xs) ≤
        x.f+q*(envelope s xs-x.f)
    linarith only [h,h1,h2]

/-- The result applies to the literal source marginal theorem. The
hypothesis compares only an outward deterministic cap with the
already verified first-moment bound. -/
theorem actual_layerOK (d m : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (x : Layer) (hi : x.j < d) (hr : 0 < levelRow x.j m)
    (hc : 0 ≤ x.c) (hf0 : 0 ≤ x.f) (hf1 : x.f ≤ 1)
    (hf : min 1 ((3/2)/(SmallTilt.prob (levelTilt x.j z)*
      (levelRow x.j m:ℝ))) ≤ x.f) : LayerOK d m z x :=
  ⟨hi,hr,hc,hf0,hf1,(actual_fraction_mean d m x.j hi hr z hz hz1).trans hf⟩

/-- The positive mixture permits independent outward enclosure of
every Gaussian moment without any subtraction of rounded integrals. -/
theorem payoff_mono (J K : ℝ → ℝ) (D p : ℝ) (xs : List Layer)
    (hs : Ordered p xs) (hc : ∀ x ∈ xs, 0 ≤ x.c)
    (h : ∀ t ≥ D, J t ≤ K t) :
    payoff J D p xs ≤ payoff K D p xs := by
  induction xs generalizing D p with
  | nil =>
    exact mul_le_mul_of_nonneg_left (h D le_rfl) (sub_nonneg.mpr hs)
  | cons x xs ih =>
    change p ≤ x.f ∧ Ordered x.f xs at hs
    have hD : D ≤ D+x.c := le_add_of_nonneg_right (hc x (by simp))
    change (x.f-p)*J D+payoff J (D+x.c) x.f xs ≤
      (x.f-p)*K D+payoff K (D+x.c) x.f xs
    exact add_le_add (mul_le_mul_of_nonneg_left (h D le_rfl) (sub_nonneg.mpr hs.1))
      (ih (D+x.c) x.f hs.2 (fun y hy => hc y (by simp [hy]))
        (fun t ht => h t (hD.trans ht)))

lemma weight_shift (D C : ℝ) (r : ℕ) (s : ℝ) :
    weight (D+C) r s = weight D r s * Real.exp (-(C*s^2)) := by
  unfold weight
  rw [show -(D+C)*s^2 = -D*s^2+ -(C*s^2) by ring,Real.exp_add]
  ring

theorem payoff_pointwise (xs : List Layer) (D p s : ℝ) (r : ℕ) :
    payoff (fun t => weight t r s) D p xs =
      (envelope s xs-p)*weight D r s := by
  induction xs generalizing D p with
  | nil => rfl
  | cons x xs ih =>
    simp only [payoff,envelope,ih,weight_shift]
    ring

theorem payoff_integral (xs : List Layer) (D p : ℝ) (r : ℕ) (μ : Measure ℝ)
    (hc : ∀ x ∈ xs, 0 ≤ x.c)
    (hI : ∀ t ≥ D, Integrable (weight t r) μ) :
    Integrable (fun s => payoff (fun t => weight t r s) D p xs) μ ∧
      (∫ s, payoff (fun t => weight t r s) D p xs ∂μ) =
        payoff (fun t => moment t r μ) D p xs := by
  induction xs generalizing D p with
  | nil =>
    exact ⟨(hI D le_rfl).const_mul _, by simp [payoff,moment,integral_const_mul]⟩
  | cons x xs ih =>
    have hD : D ≤ D+x.c := le_add_of_nonneg_right (hc x (by simp))
    have hi := ih (D+x.c) x.f (fun y hy => hc y (by simp [hy]))
      (fun t ht => hI t (hD.trans ht))
    have h0 := (hI D le_rfl).const_mul (x.f-p)
    simp only [payoff]
    refine ⟨h0.add hi.1,?_⟩
    change (∫ s, (x.f-p)*weight D r s + payoff (fun t => weight t r s) (D+x.c) x.f xs ∂μ) =
      (x.f-p)*(∫ s, weight D r s ∂μ)+payoff (fun t => moment t r μ) (D+x.c) x.f xs
    rw [integral_add h0 hi.1,integral_const_mul,hi.2]

private lemma joint_continuous_nested :
    ∀ (d m a b : ℕ) (z : ℝ) (f : ℝ → (ℕ → ℕ) → ℝ),
      (∀ l, Continuous (fun t => f t l)) →
      Continuous (fun t => jointExpect d m a b z (f t)) := by
  intro d
  induction d with
  | zero => intro m a b z f hf; simp only [jointExpect]; exact hf _
  | succ d ih =>
    intro m a b z f hf
    simp only [jointExpect,conditional,weighted]
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (ih _ _ _ _ (fun t tail => f t (consLag (m-a+j) tail))
        (fun tail => hf _)))).div_const _

lemma pathReward_continuous (m : ℕ) (l : ℕ → ℕ) (xs : List Layer) :
    Continuous (fun s => pathReward m s l xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons x xs ih =>
    exact (show Continuous (fun s => reward x.j m x.c s l) by
      unfold reward; fun_prop).mul ih

/-- Integrated sharp marginal bound on the actual joint law. Integrability
of the averaged reward follows from domination by the base Gaussian.
All stronger damping integrals are integrable for the same reason. -/
theorem integrated_nested (d m : ℕ) (z D : ℝ) (hz : 0 ≤ z)
    (xs : List Layer) (hvalid : ∀ x ∈ xs, LayerOK d m z x)
    (r : ℕ) (μ : Measure ℝ) (h0 : Integrable (weight D r) μ) :
    (∫ s, weight D r s*jointExpect d m m 0 z (fun l => pathReward m s l xs) ∂μ) ≤
      payoff (fun t => moment t r μ) D 0 xs := by
  let F := fun s => weight D r s*jointExpect d m m 0 z (fun l => pathReward m s l xs)
  let G := fun s => payoff (fun t => weight t r s) D 0 xs
  have hW : Continuous (weight D r) := by unfold weight; fun_prop
  have hE : Continuous (fun s => jointExpect d m m 0 z (fun l => pathReward m s l xs)) :=
    joint_continuous_nested d m m 0 z _ (fun l => pathReward_continuous m l xs)
  have hb (s : ℝ) : 0 ≤ jointExpect d m m 0 z (fun l => pathReward m s l xs) ∧
      jointExpect d m m 0 z (fun l => pathReward m s l xs) ≤ 1 := by
    have h1 := joint_mono_cap d m m 0 le_rfl z hz (fun _ => 0)
      (fun l => pathReward m s l xs)
      (fun l hl => (pathReward_bounds d m z s l hl xs hvalid).1)
    have h2 := joint_mono_cap d m m 0 le_rfl z hz
      (fun l => pathReward m s l xs) (fun _ => 1)
      (fun l hl => (pathReward_bounds d m z s l hl xs hvalid).2)
    rw [joint_const d m m 0 le_rfl z hz] at h1 h2
    exact ⟨h1,h2⟩
  have hF : Integrable F μ := by
    apply h0.mono_nonneg (hW.mul hE).aestronglyMeasurable
    · exact ae_of_all _ (fun s => mul_nonneg (by unfold weight; positivity) (hb s).1)
    · apply ae_of_all
      intro s
      simpa only [F,mul_one,Pi.mul_apply] using
        mul_le_mul_of_nonneg_left (hb s).2 (show 0 ≤ weight D r s by unfold weight; positivity)
  have hI (t : ℝ) (ht : D ≤ t) : Integrable (weight t r) μ := by
    have hcont : Continuous (weight t r) := by unfold weight; fun_prop
    apply h0.mono_nonneg hcont.aestronglyMeasurable
    · exact ae_of_all _ (fun s => by unfold weight; positivity)
    · apply ae_of_all
      intro s
      unfold weight
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right ht (sq_nonneg s)
      linarith only [h]
  have hg := payoff_integral xs D 0 r μ
    (fun x hx => (hvalid x hx).nonneg) hI
  have hp : F ≤ G := by
    intro s
    calc
      F s ≤ weight D r s*envelope s xs :=
        mul_le_mul_of_nonneg_left (joint_nested_bound d m z s hz xs hvalid)
          (by unfold weight; positivity)
      _ = G s := by
        dsimp [G]
        rw [payoff_pointwise]
        ring
  exact (integral_mono hF hg.1 hp).trans_eq hg.2

/-- Sum all original-versus-merged gains. This is a deterministic
statement about the literal bit list; every actual supported lag is
allowed. The same lemma works for angular and Gaussian costs. -/
theorem actual_group_recovery_all (d m : ℕ) (z : ℝ)
    (l : ℕ → ℕ) (hcap : CapOK d m l) (cost : ℝ×ℝ → ℝ)
    (o g : ℕ → ℝ)
    (ho : ∀ i < d, o i ≤ 2*cost (probability (levelTilt i z),(2:ℝ)^i))
    (hg : ∀ i < d, g i ≤ cost (probability ((levelTilt i z)^2),2*(2:ℝ)^i)) :
    groupLower d m o g+
      (∑ i ∈ range d, ((levelRow i m:ℝ)-(l i:ℝ))*max 0 (o i-g i)) ≤
      bitSum cost (actualBits d m z l) := by
  rw [actual_bitSum]
  unfold groupLower
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hil : l i ≤ levelRow i m := by
    rw [levelRow_div]
    exact hcap i (mem_range.mp hi)
  have hr : (l i:ℝ) ≤ (levelRow i m:ℝ) := by exact_mod_cast hil
  have hrec := group_recovery (levelRow i m:ℝ) (l i:ℝ)
    (o i) (g i) (Nat.cast_nonneg _) hr
  have h1 := mul_le_mul_of_nonneg_left (ho i (mem_range.mp hi)) (sub_nonneg.mpr hr)
  have h2 := mul_le_mul_of_nonneg_left (hg i (mem_range.mp hi)) (Nat.cast_nonneg (l i))
  push_cast [Nat.cast_sub hil]
  nlinarith only [hrec,h1,h2]

/-- An arbitrary number of actual retained-factor omissions are paid
against the full all-layer sum, not against any one selected layer. -/
theorem actual_retained_recovery_all (d m k : ℕ) (z theta B : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B)
    (l : ℕ → ℕ) (hcap : CapOK (d+1) m l) (o g : ℕ → ℝ)
    (ho : ∀ i < d+1, o i ≤
      2*clipped theta B (probability (levelTilt i z),(2:ℝ)^i))
    (hg : ∀ i < d+1, g i ≤
      clipped theta B (probability ((levelTilt i z)^2),2*(2:ℝ)^i)) :
    retained k (signedFactors (actualBits (d+1) m z l) theta) ≤
      Real.exp (-groupLower (d+1) m o g+(k:ℝ)*B-
        (∑ i ∈ range (d+1), ((levelRow i m:ℝ)-(l i:ℝ))*max 0 (o i-g i))) := by
  let bs := actualBits (d+1) m z l
  have hlag : ∀ i ≤ d, l i ≤ m/2^i := fun i hi =>
    hcap i (Nat.lt_succ_of_le hi)
  have hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
    dsimp [bs]
    rw [actualBits_dyadic]
    exact path_probs _ (dyadic_layers_ok m d 0 z l hz hz1 hlag (Nat.zero_le _))
  have hr := retained_weight_payment bs theta 1 B zero_le_one hB
    (clipped theta B) hp
    (fun a _ => ⟨clipped_le theta B a,factor_clipped theta B a⟩) k
  have hs := actual_group_recovery_all (d+1) m z l hcap (clipped theta B) o g ho hg
  rw [signedFactors,signed_retained_eq]
  apply hr.trans
  apply Real.exp_le_exp.mpr
  change -1*(bitSum (clipped theta B) bs-(k:ℝ)*B) ≤ _
  dsimp [bs]
  linarith only [hs]

def layerCost (m : ℕ) (s : ℝ) (l : ℕ → ℕ) (x : Layer) : ℝ :=
  x.c*s^2*(1-fraction x.j m l)

lemma pathReward_exp (m : ℕ) (s : ℝ) (l : ℕ → ℕ) (xs : List Layer) :
    pathReward m s l xs =
      Real.exp (-((xs.map (layerCost m s l)).sum)) := by
  induction xs with
  | nil => simp [pathReward]
  | cons x xs ih =>
    simp only [pathReward,List.map_cons,List.sum_cons,ih,reward,layerCost]
    rw [← Real.exp_add]
    congr 1
    ring

/-- Distinct selected physical rows are charged only once, including
when their order is changed to sort the marginal caps. -/
theorem selected_sum_le (xs : List Layer) (S : Finset ℕ)
    (g : ℕ → ℝ) (f : Layer → ℝ)
    (hn : (xs.map Layer.j).Nodup) (hm : ∀ x ∈ xs, x.j ∈ S)
    (hg : ∀ i ∈ S, 0 ≤ g i) (hf : ∀ x ∈ xs, f x ≤ g x.j) :
    (xs.map f).sum ≤ ∑ i ∈ S, g i := by
  induction xs generalizing S with
  | nil =>
    simpa using Finset.sum_nonneg hg
  | cons x xs ih =>
    have hh : x.j ∉ xs.map Layer.j ∧ (xs.map Layer.j).Nodup := by simpa using hn
    have hx := hm x (by simp)
    have hy (y : Layer) (h : y ∈ xs) : y.j ∈ S.erase x.j := by
      apply Finset.mem_erase.mpr
      refine ⟨?_,hm y (by simp [h])⟩
      intro he
      exact hh.1 (he ▸ List.mem_map.mpr ⟨y,h,rfl⟩)
    have ht := ih (S.erase x.j) hh.2 hy
      (fun i hi => hg i (Finset.mem_of_mem_erase hi))
      (fun y hy => hf y (by simp [hy]))
    have hsum := Finset.sum_erase_add S g hx
    simp only [List.map_cons,List.sum_cons]
    linarith only [ht,hf x (by simp),hsum]

/-- Normalized actual retained bound for any distinct subset of rows.
The hbase/hgap inequalities are the same literal floor and variance
comparisons as for a single layer in #418; no extra stochastic input. -/
theorem normalized_retained_all (d m k : ℕ) (z theta B s D : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B)
    (l : ℕ → ℕ) (hcap : CapOK (d+1) m l) (o g : ℕ → ℝ)
    (ho : ∀ i < d+1, o i ≤
      2*clipped theta B (probability (levelTilt i z),(2:ℝ)^i))
    (hg : ∀ i < d+1, g i ≤
      clipped theta B (probability ((levelTilt i z)^2),2*(2:ℝ)^i))
    (hbase : D*s^2+(k:ℝ)*B ≤ groupLower (d+1) m o g)
    (xs : List Layer) (hn : (xs.map Layer.j).Nodup)
    (hvalid : ∀ x ∈ xs, LayerOK (d+1) m z x)
    (hgap : ∀ x ∈ xs, x.c*s^2 ≤
      (levelRow x.j m:ℝ)*max 0 (o x.j-g x.j)) :
    retained k (signedFactors (actualBits (d+1) m z l) theta) ≤
      Real.exp (-D*s^2)*pathReward m s l xs := by
  let G := fun i => ((levelRow i m:ℝ)-(l i:ℝ))*max 0 (o i-g i)
  have hG (i : ℕ) (hi : i ∈ range (d+1)) : 0 ≤ G i := by
    have h := hcap i (mem_range.mp hi)
    have h' : l i ≤ levelRow i m := by simpa only [levelRow_div] using h
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h')) (le_max_left _ _)
  have hpay (x : Layer) (hx : x ∈ xs) : layerCost m s l x ≤ G x.j := by
    have hv := hvalid x hx
    have hfr := fraction_bounds (d+1) m x.j hv.index hv.row l hcap
    have hm : 0 < (levelRow x.j m:ℝ) := by exact_mod_cast hv.row
    have he : G x.j = ((levelRow x.j m:ℝ)*max 0 (o x.j-g x.j))*
        (1-fraction x.j m l) := by
      dsimp [G,fraction]
      field_simp [hm.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right (hgap x hx) (sub_nonneg.mpr hfr.2)
  have hs := selected_sum_le xs (range (d+1)) G (layerCost m s l) hn
    (fun x hx => mem_range.mpr (hvalid x hx).index) hG hpay
  have h := actual_retained_recovery_all d m k z theta B hz hz1 hB l hcap o g ho hg
  rw [pathReward_exp,← Real.exp_add]
  apply h.trans
  apply Real.exp_le_exp.mpr
  dsimp [G] at hs
  linarith only [hbase,hs]

end

#print axioms joint_nested_bound
#print axioms integrated_nested
#print axioms payoff_mono
#print axioms actual_group_recovery_all
#print axioms normalized_retained_all

end Swarm.BBFM7.NestedAngular
