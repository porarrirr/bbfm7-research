import Swarm.Contributions.BBFM7LiteralLowArcTable

/-! Literal signed integral transport from the row table. The continuity
helpers follow the finite-law recursion in #418; no numerical acceptance
or independent-law assumption is introduced. The remaining payment is
only the actual retained/deficit integral, to be bounded by the chord
and Young certificates. -/

open Finset MeasureTheory Set
open scoped BigOperators Interval

namespace Swarm.BBFM7.LiteralLowArcTable

open ReferenceVariance RetainedFourier RetainedFourier.SignedError
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open OuterReferenceMoments OuterUnconditionalCurvature ActualSignedArc128
open DirectedScalarReplay LiteralRowTransport LiteralTableMoments

noncomputable section

private lemma joint_cont :
    ∀ (d m a b : ℕ) (z : ℝ) (f : ℝ → (ℕ→ℕ) → ℝ),
      (∀ l, Continuous (fun t => f t l)) →
      Continuous (fun t => jointExpect d m a b z (f t)) := by
  intro d
  induction d with
  | zero => intro m a b z f hf; exact hf _
  | succ d ih =>
    intro m a b z f hf
    simp only [jointExpect,conditional,weighted]
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (ih _ _ _ _ (fun t tail => f t (consLag (m-a+j) tail)) (fun tail => hf _)))).div_const _

private lemma damp_cont (a : ℝ×ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).damp) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma icost_cont (a : ℝ×ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).imagCost) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma ecost_cont (a : ℝ×ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).realCost) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma retained_cont (bs : List (ℝ×ℝ)) (k : ℕ) :
    Continuous (fun t => retained k (signedFactors bs t)) := by
  induction bs generalizing k with
  | nil => exact continuous_const
  | cons a bs ih =>
    cases k with
    | zero =>
      change Continuous (fun t => (signedBernoulli a.1 (a.2*t)).damp*
        retained 0 (signedFactors bs t))
      exact (damp_cont a).mul (ih 0)
    | succ k =>
      change Continuous (fun t => max (retained k (signedFactors bs t))
        ((signedBernoulli a.1 (a.2*t)).damp*retained (k+1) (signedFactors bs t)))
      exact (ih k).max ((damp_cont a).mul (ih (k+1)))

private lemma sumI_cont (bs : List (ℝ×ℝ)) :
    Continuous (fun t => sumI (signedFactors bs t)) := by
  induction bs with
  | nil => exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t => (signedBernoulli a.1 (a.2*t)).imagCost+
      sumI (signedFactors bs t))
    exact (icost_cont a).add ih

private lemma sumE_cont (bs : List (ℝ×ℝ)) :
    Continuous (fun t => sumE (signedFactors bs t)) := by
  induction bs with
  | nil => exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t => (signedBernoulli a.1 (a.2*t)).realCost+
      sumE (signedFactors bs t))
    exact (ecost_cont a).add ih

private lemma pairI_cont (bs : List (ℝ×ℝ)) :
    Continuous (fun t => pairI (signedFactors bs t)) := by
  induction bs with
  | nil => exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t => (signedBernoulli a.1 (a.2*t)).imagCost*
      sumI (signedFactors bs t)+pairI (signedFactors bs t))
    exact ((icost_cont a).mul (sumI_cont bs)).add ih

private lemma error_cont (d m : ℕ) (lam : ℝ) (l : ℕ→ℕ) :
    Continuous (fun t => signedPathErrorS d m lam 4 t l) := by
  let bs := actualBits d m (Real.exp (-lam)) l
  have hb : Continuous (fun t : ℝ => t/lam) := by fun_prop
  exact (((retained_cont bs 1).mul (sumE_cont bs)).add
      ((retained_cont bs 2).mul (pairI_cont bs))).add
    ((hb.mul continuous_const).mul ((retained_cont bs 1).mul (sumI_cont bs)))

def retMean (m : ℕ) (lam s : ℝ) : ℝ :=
  jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
    (ret2 (Nat.log 2 m+1) m lam (s/Real.sqrt (V m lam)))

def mixedMean (m : ℕ) (lam s : ℝ) : ℝ :=
  jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam)) (fun l =>
    adverse (Nat.log 2 m+1) m lam l*ret2 (Nat.log 2 m+1) m lam
      (s/Real.sqrt (V m lam)) l)

def normError (m : ℕ) (lam s : ℝ) : ℝ :=
  let theta := s/Real.sqrt (V m lam)
  V m lam* (2*(1-Real.cos theta))*
    jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
      (signedPathErrorS (Nat.log 2 m+1) m lam 4 theta)

def c6 (a b N0 : ℚ) : ℝ :=
  (B4table a b:ℝ)/(24*(N0:ℝ)*(VlowerTable a b N0:ℝ)^2)
def c8 (a b N0 : ℚ) : ℝ :=
  (B3table a b:ℝ)^2/(72*(N0:ℝ)*(VlowerTable a b N0:ℝ)^3)
def cx (a b N0 : ℚ) : ℝ :=
  (B3table a b:ℝ)/(6*(N0:ℝ)*(VlowerTable a b N0:ℝ)^2)

private lemma retMean_cont (m : ℕ) (lam : ℝ) : Continuous (retMean m lam) := by
  unfold retMean
  apply joint_cont
  intro l
  exact (retained_cont (actualBits (Nat.log 2 m+1) m (Real.exp (-lam)) l) 2).comp
    (by fun_prop : Continuous (fun s : ℝ => s/Real.sqrt (V m lam)))

private lemma mixedMean_cont (m : ℕ) (lam : ℝ) : Continuous (mixedMean m lam) := by
  unfold mixedMean
  apply joint_cont
  intro l
  exact continuous_const.mul ((retained_cont
    (actualBits (Nat.log 2 m+1) m (Real.exp (-lam)) l) 2).comp
    (by fun_prop : Continuous (fun s : ℝ => s/Real.sqrt (V m lam))))

private lemma normError_cont (m : ℕ) (lam : ℝ) : Continuous (normError m lam) := by
  unfold normError
  have he := joint_cont (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
    (fun t l => signedPathErrorS (Nat.log 2 m+1) m lam 4 t l) (error_cont _ _ _)
  exact (by fun_prop : Continuous (fun s : ℝ =>
      V m lam*(2*(1-Real.cos (s/Real.sqrt (V m lam)))))).mul
    (he.comp (by fun_prop))

private lemma table_costs_nonneg (a b : ℚ) (u : ℝ)
    (ha : 0≤a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ)) :
    0≤(B3table a b:ℝ) ∧ 0≤(B4table a b:ℝ) := by
  have hu : 0≤u := (show (0:ℝ)≤a by exact_mod_cast ha).trans hau
  unfold B3table B4table
  push_cast
  rw [sumQ_range,sumQ_range]
  constructor
  · have h : 0≤∑ j ∈ range 19,((row a b j).b3:ℝ) :=
      Finset.sum_nonneg (fun j _ => (K3_nonneg _ (by positivity)).trans
        (row_sound a b u j ha hau hub).b3_le)
    positivity
  · have h : 0≤∑ j ∈ range 19,((row a b j).b4:ℝ) :=
      Finset.sum_nonneg (fun j _ => (K4_nonneg _ (by positivity)).trans
        (row_sound a b u j ha hau hub).b4_le)
    positivity

/-- Exact pointwise normalized integrand of #410's hlow_margin.
Every coefficient is the actual rational table formula; the same
joint-law retained product is used in both moments. -/
theorem normalized_integrand_le (a b N0 : ℚ) (p m : ℕ) (lam u s : ℝ)
    (ha : 0≤a) (hb : b≤1) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (hl : 0<lam) (hl8 : lam≤1/8) (hp : 3≤p) (hpiv : lam*(2:ℝ)^p=u)
    (hu0 : 1/2≤u) (hu1 : u≤1)
    (hN0 : 128≤N0) (hN : (N0:ℝ)≤(m:ℝ)*lam) (hvl : 0<VlowerTable a b N0)
    (hs0 : 0≤s) (hs1 : s≤Real.sqrt (V m lam)*(9*lam/32)) :
    normError m lam s ≤
      c6 a b N0*s^6*retMean m lam s+
      c8 a b N0*s^8*retMean m lam s+
      cx a b N0*s^6*mixedMean m lam s := by
  let d := Nat.log 2 m+1
  let z := Real.exp (-lam)
  let V0 := V m lam
  let theta := s/Real.sqrt V0
  let R := ret2 d m lam theta
  let X := adverse d m lam
  let E := jointExpect d m m 0 z
  have hN128 : (128:ℝ)≤(m:ℝ)*lam := (show (128:ℝ)≤N0 by exact_mod_cast hN0).trans hN
  have hm : 0<(m:ℝ) := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn hl.le
    linarith only [hN128,h]
  have hV : 0<V0 := (show 0<(23/20:ℝ)*(m:ℝ)/lam by positivity).trans_le
    (variance_small_lower_eighth m lam hl hl8 hN128)
  have hsqrt := Real.sqrt_pos.mpr hV
  have ht : 0≤theta := div_nonneg hs0 hsqrt.le
  have ht1 : theta≤9*lam/32 := by
    apply (div_le_iff₀ hsqrt).2
    nlinarith only [hs1]
  have hs : theta*Real.sqrt V0=s := by
    dsimp [theta]
    field_simp [hsqrt.ne']
  have hN0R : 0<(N0:ℝ) := by exact_mod_cast (show 0<N0 by linarith)
  have hv0 : 0<(VlowerTable a b N0:ℝ) := by exact_mod_cast hvl
  have hcost := table_costs_nonneg a b u ha hau hub
  have h6 : 0≤c6 a b N0 := by
    unfold c6
    exact div_nonneg hcost.2 (mul_nonneg (mul_nonneg (by norm_num) hN0R.le) (sq_nonneg _))
  have h8 : 0≤c8 a b N0 := by
    unfold c8
    exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hN0R.le)
      (pow_nonneg hv0.le _))
  have hx : 0≤cx a b N0 := by
    unfold cx
    exact div_nonneg hcost.1 (mul_nonneg (mul_nonneg (by norm_num) hN0R.le) (sq_nonneg _))
  let w := V0*(2*(1-Real.cos theta))
  have hw : 0≤w := mul_nonneg hV.le (by linarith only [Real.cos_le_one theta])
  have hw' : w≤s^2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x:=theta)
    have hh := mul_le_mul_of_nonneg_left (show 2*(1-Real.cos theta)≤theta^2 by linarith) hV.le
    have he : s^2=theta^2*V0 := by rw [← hs,mul_pow,Real.sq_sqrt hV.le]
    dsimp [w]
    linarith only [hh,he]
  let A := c6 a b N0*s^6+c8 a b N0*s^8
  let B := cx a b N0*s^6
  have hpath (l : ℕ→ℕ) (hcap : CapOK d m l) :
      w*signedPathErrorS d m lam 4 theta l ≤ A*R l+B*(X l*R l) := by
    have h := actual_table_signed_error a b N0 p m lam u theta l ha hb hau hub
      hl hp hpiv hu0 hu1 hN0 hN hvl ht ht1 hcap
    dsimp only at h
    rw [hs] at h
    have h' : signedPathErrorS d m lam 4 theta l ≤
        R l*(c6 a b N0*s^4+c8 a b N0*s^6+cx a b N0*s^4*X l) := by
      unfold c6 c8 cx
      convert h using 1
      ring
    let P := c6 a b N0*s^4+c8 a b N0*s^6+cx a b N0*s^4*X l
    have hX : 0≤X l := le_max_left _ _
    have hP : 0≤P := by dsimp [P]; positivity
    have hR : 0≤R l := retained_nonneg _ (fun f hf =>
      (actual_valid_signed (Nat.log 2 m) m lam theta l hl ht ht1 f hf).1) 2
    calc
      _ ≤ w*(R l*P) := mul_le_mul_of_nonneg_left h' hw
      _ ≤ s^2*(R l*P) := mul_le_mul_of_nonneg_right hw' (mul_nonneg hR hP)
      _ = _ := by dsimp [A,B,P]; ring
  have h := joint_mono_cap d m m 0 le_rfl z (Real.exp_pos _).le
    (fun l => w*signedPathErrorS d m lam 4 theta l) (fun l => A*R l+B*(X l*R l))
    hpath
  rw [joint_scale d m m 0 le_rfl z (Real.exp_pos _).le] at h
  have he : (fun l => A*R l+B*(X l*R l)) =
      (fun l => A*R l+B*(X l*R l)+0) := by funext l; ring
  rw [he,joint_linear d m m 0 le_rfl z (Real.exp_pos _).le,add_zero] at h
  change w*E (signedPathErrorS d m lam 4 theta) ≤ _
  change _ ≤ A*retMean m lam s+B*mixedMean m lam s at h
  dsimp [A,B] at h
  linarith only [h]

/-- The exact signed-error integral in hlow_margin is bounded by the
three actual retained moments in the normalized frequency coordinate.
The coefficient formulas are the ones computed by #422. No remaining
integrability premise and no replacement of the actual joint law. -/
theorem literal_low_arc_integral_payment (a b N0 : ℚ) (p m : ℕ) (lam u : ℝ)
    (ha : 0≤a) (hb : b≤1) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (hl : 0<lam) (hl8 : lam≤1/8) (hp : 3≤p) (hpiv : lam*(2:ℝ)^p=u)
    (hu0 : 1/2≤u) (hu1 : u≤1)
    (hN0 : 128≤N0) (hN : (N0:ℝ)≤(m:ℝ)*lam) (hvl : 0<VlowerTable a b N0) :
    let d := Nat.log 2 m+1
    let S := Real.sqrt (V m lam)*(9*lam/32)
    (V m lam)^((3:ℝ)/2)*
      (∫ theta in (0:ℝ)..(9*lam/32),2*(1-Real.cos theta)*
        jointExpect d m m 0 (Real.exp (-lam)) (signedPathErrorS d m lam 4 theta)) ≤
      c6 a b N0*(∫ s in (0:ℝ)..S,s^6*retMean m lam s)+
      c8 a b N0*(∫ s in (0:ℝ)..S,s^8*retMean m lam s)+
      cx a b N0*(∫ s in (0:ℝ)..S,s^6*mixedMean m lam s) := by
  dsimp only
  let V0 := V m lam
  let d := Nat.log 2 m+1
  let z := Real.exp (-lam)
  let t := 9*lam/32
  let S := Real.sqrt V0*t
  have hN128 : (128:ℝ)≤(m:ℝ)*lam := (show (128:ℝ)≤N0 by exact_mod_cast hN0).trans hN
  have hm : 0<(m:ℝ) := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn hl.le
    linarith only [hN128,h]
  have hV : 0<V0 := (show 0<(23/20:ℝ)*(m:ℝ)/lam by positivity).trans_le
    (variance_small_lower_eighth m lam hl hl8 hN128)
  have hsqrt := Real.sqrt_pos.mpr hV
  have hS : 0≤S := by dsimp [S,t]; positivity
  have hV32 : V0^((3:ℝ)/2)=V0*Real.sqrt V0 := by
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hV,Real.rpow_one,← Real.sqrt_eq_rpow]
  let g := normError m lam
  let L := fun theta => 2*(1-Real.cos theta)*
    jointExpect d m m 0 z (signedPathErrorS d m lam 4 theta)
  have hcomp := intervalIntegral.integral_comp_mul_left
    (a:=(0:ℝ)) (b:=t) (c:=Real.sqrt V0) g
  simp only [mul_zero] at hcomp
  have hsubst : (∫ s in (0:ℝ)..S,g s)=Real.sqrt V0*(∫ theta in (0:ℝ)..t,g (Real.sqrt V0*theta)) := by
    dsimp [S]
    rw [hcomp hsqrt.ne',smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hsqrt.ne',one_mul]
  have hnorm : V0^((3:ℝ)/2)*(∫ theta in (0:ℝ)..t,L theta)=∫ s in (0:ℝ)..S,g s := by
    rw [hsubst,hV32,mul_comm V0 (Real.sqrt V0),mul_assoc,← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro theta _
    dsimp [g,normError,L]
    have he : Real.sqrt (V m lam)*theta/Real.sqrt (V m lam)=theta := by
      rw [mul_comm (Real.sqrt (V m lam)) theta]
      exact mul_div_cancel_right₀ theta hsqrt.ne'
    rw [he]
    ring
  let F6 := fun s : ℝ => c6 a b N0*(s^6*retMean m lam s)
  let F8 := fun s : ℝ => c8 a b N0*(s^8*retMean m lam s)
  let FX := fun s : ℝ => cx a b N0*(s^6*mixedMean m lam s)
  have h6 : Continuous F6 := continuous_const.mul ((continuous_id.pow 6).mul (retMean_cont m lam))
  have h8 : Continuous F8 := continuous_const.mul ((continuous_id.pow 8).mul (retMean_cont m lam))
  have hx : Continuous FX := continuous_const.mul ((continuous_id.pow 6).mul (mixedMean_cont m lam))
  have hbound : (∫ s in (0:ℝ)..S,g s) ≤ ∫ s in (0:ℝ)..S,F6 s+F8 s+FX s := by
    apply intervalIntegral.integral_mono_on hS ((normError_cont m lam).intervalIntegrable _ _)
      (((h6.add h8).add hx).intervalIntegrable _ _)
    intro s hs
    have h := normalized_integrand_le a b N0 p m lam u s ha hb hau hub hl hl8 hp hpiv
      hu0 hu1 hN0 hN hvl hs.1 hs.2
    dsimp [F6,F8,FX,g]
    linarith only [h]
  have hdecomp : (fun s : ℝ => F6 s+F8 s+FX s) =
      (fun s => F6 s+(fun s => F8 s+FX s) s) := by
    funext s
    ring
  have hsum8x : IntervalIntegrable (fun s : ℝ => F8 s+FX s) volume 0 S :=
    (h8.add hx).intervalIntegrable _ _
  rw [hdecomp,intervalIntegral.integral_add (h6.intervalIntegrable _ _) hsum8x,
    intervalIntegral.integral_add (h8.intervalIntegrable _ _) (hx.intervalIntegrable _ _)] at hbound
  dsimp [F6,F8,FX] at hbound
  simp only [intervalIntegral.integral_const_mul] at hbound
  change V0^((3:ℝ)/2)*(∫ theta in (0:ℝ)..t,L theta) ≤ _
  rw [hnorm,add_assoc]
  exact hbound

/-- Exact checker list equality: the lower reference variance uses
relative rows 9,...,18, in exactly the order of the existing evaluator. -/
theorem vl_checker_eq (a b N0 : ℚ) :
    VlowerTable a b N0 =
      sumQ ((((List.range 19).map (row a b)).filter (fun r => r.j≥9)).map
        (fun r => down (2*r.tl*r.vl*(1-r.tu/N0)))) := by
  rfl

/-- Positivity of the exact lower variance table is a numerical guard
of the existing evaluator, not a source-analysis assumption. -/
theorem margin_positive_vl (a b N0 : ℚ) (U : Option ℚ)
    (h : 0 < margin a b N0 U) : 1 < VlowerTable a b N0 := by
  cases U with
  | none =>
    unfold margin marginLedger Ledger.value at h
    dsimp only at h
    split at h
    · rename_i hg
      rw [vl_checker_eq]
      exact hg.1
    · norm_num at h
  | some u =>
    unfold margin marginLedger Ledger.value at h
    dsimp only at h
    split at h
    · rename_i hg
      rw [vl_checker_eq]
      exact hg.1
    · norm_num at h

lemma uniform_cover (n : ℕ) (hn : 0<n) (x : ℝ) (h0 : 0≤x) (h1 : x≤n) :
    ∃ i : ℕ, i<n ∧ (i:ℝ)≤x ∧ x≤(i:ℝ)+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : x≤(n:ℝ)
    · by_cases hn0 : n=0
      · subst n
        exact ⟨0,by decide,by simpa using h0,by norm_num at h ⊢; linarith⟩
      · obtain ⟨i,hi,hlo,hhi⟩ := ih (Nat.pos_of_ne_zero hn0) h
        exact ⟨i,by omega,hlo,hhi⟩
    · refine ⟨n,Nat.lt_succ_self _,le_of_not_ge h,?_⟩
      exact_mod_cast h1

/-- Every positive small-tilt pivot is in one of the exact 128 closed
cells. No floating logarithm or rounding in the cover. -/
theorem pivot_cell_cover (u : ℝ) (h0 : 1/2≤u) (h1 : u≤1) :
    ∃ i : Fin 128,
      ((128+(i.val:ℚ))/256:ℚ) ≤ u ∧ u ≤ ((129+(i.val:ℚ))/256:ℚ) := by
  have h : 0≤256*u-128 := by linarith
  have hh : 256*u-128≤(128:ℝ) := by linarith
  obtain ⟨i,hi,hlo,hhi⟩ := uniform_cover 128 (by decide) (256*u-128) h (by exact_mod_cast hh)
  refine ⟨⟨i,hi⟩,?_,?_⟩ <;> push_cast <;> linarith only [hlo,hhi]

#print axioms normalized_integrand_le
#print axioms literal_low_arc_integral_payment

end
end Swarm.BBFM7.LiteralLowArcTable
