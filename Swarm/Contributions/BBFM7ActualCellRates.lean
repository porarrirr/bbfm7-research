import Swarm.Contributions.BBFM7CellArcTransport

/-! Derive all rate and geometry hypotheses from the literal cell,
the checker's guard and the actual dependent-law moment theorems. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ActualCellRates

open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open SourcePathKernel.JointMoments.AggregateLoss
open SourceDeficitPayment AdjointCarryTransport
open RetainedFourier RetainedFourier.SignedError
open SlabSourceBounds SignedSlabPayments SignedGaussianClosure
open ConcreteAngularTable ConcreteAngularWitness ConcreteAngularIntegral
open ConcreteLowArcIntegral LiteralTableMoments LiteralLowArcTable LiteralRowTransport
open DirectedScalarReplay DirectedCoverageCross DirectedQuadratureSoundness
open LiteralMarginLedger CellMarginMoments CellMarginFold CellArcTransport

noncomputable section
set_option maxHeartbeats 12000000

def normN (c : Cell) (U : Option ℚ) : ℚ := match U with
  | none => 1
  | some _ => c.N

def countDen (c : Cell) (U : Option ℚ) : ℚ := match U with
  | none => sqrtDown c.N
  | some _ => c.N

lemma normN_cast (c : Cell) (U : Option ℚ) : (normN c U:ℝ) =
    (match U with | none => (1:ℝ) | some _ => (c.N:ℝ)) := by
  cases U <;> simp [normN]

abbrev kap (c : Cell) (U : Option ℚ) := deficitScale U (count c)
abbrev Q3 (c : Cell) := maxMoment (dep c) c.m (ztilt c.lam) cubicWeight
abbrev Q4 (c : Cell) := maxMoment (dep c) c.m (ztilt c.lam) fourthWeight

def b4 (c : Cell) (U : Option ℚ) : ℝ :=
  ((L c U).B4:ℝ)/(24*(vl c:ℝ)^2*(c.N:ℝ))
def b3 (c : Cell) (U : Option ℚ) : ℝ :=
  ((L c U).B3:ℝ)/(6*Real.sqrt ((vl c:ℝ)^3*(c.N:ℝ)))
def bx (c : Cell) (U : Option ℚ) : ℝ :=
  ((L c U).B3:ℝ)/(6*(vl c:ℝ)^2*(countDen c U:ℝ))
def D0 (c : Cell) (U : Option ℚ) : ℝ :=
  ((L c U).D:ℝ)/((vl c:ℝ)*(normN c U:ℝ))
def A0 (c : Cell) (U : Option ℚ) : ℝ :=
  ((L c U).A:ℝ)/Real.sqrt ((vl c:ℝ)*(normN c U:ℝ))

lemma ledger_term_eq_angular (c : Cell) (x : Group) :
    down (x.row.tl*min x.o x.g*(1-x.row.tu/c.N)) = ConcreteAngularTable.term c 1 x := by
  unfold ConcreteAngularTable.term
  ring_nf

lemma ledger_amin (c : Cell) (U : Option ℚ) :
    (L c U).amin=aminQ c U := by
  cases U with
  | none => rfl
  | some u =>
    simp [L,literalLedger,marginLedger,aminQ,ConcreteAngularWitness.amin,
      ConcreteAngularTable.raw,ledger_term_eq_angular,rows,vu,
      LiteralTableMoments.VupperTable,Function.comp_def]

lemma literal_guards (c : Cell) (U : Option ℚ) (h : (L c U).guard) :
    1<vl c ∧ 16/25≤aminQ c U ∧ 0<(L c U).base ∧
    0<lowD c bcut ∧ (∀ i<9,0<lowD c (lowBu i)) ∧
    (∀ i<29,0<damp (groups (rows c) (some (midEnd i))) c.N 0 (vu c)) := by
  change 1<vl c ∧ vu c<25/16 ∧ 16/25≤(L c U).amin ∧ 0<(L c U).base ∧
    0<lowD c bcut ∧
    (List.range 9).all (fun i => decide (0<lowD c (lowBu i))) ∧
    (bcut::((List.range 33).map (fun i => (i:ℚ)/16)).filter
      (fun s => s>bcut)).all (fun s => decide (0<damp (groups (rows c)
        (some (if s=bcut then 5/16 else min 2 (s+1/16)))) c.N 0 (vu c))) at h
  obtain ⟨hvl,_,ham,hbase,hwhole,hlo,hmi⟩ := h
  rw [ledger_amin] at ham
  refine ⟨hvl,ham,hbase,hwhole,?_,?_⟩
  · intro i hi
    have hh := List.all_eq_true.mp hlo i (List.mem_range.mpr hi)
    exact of_decide_eq_true hh
  · intro i hi
    have hm : midBreak i∈(bcut::((List.range 33).map (fun i => (i:ℚ)/16)).filter
        (fun s => s>bcut)) := by interval_cases i <;> decide +kernel
    have he : midEnd i=(if midBreak i=bcut then 5/16 else min 2 (midBreak i+1/16)) := by
      interval_cases i <;> norm_num [midBreak,midEnd,bcut]
    rw [he]
    exact of_decide_eq_true (List.all_eq_true.mp hmi _ hm)

lemma sqrtN_pos (c : Cell) (hc : CellOK c) : 0<sqrtDown c.N :=
  sqrtDown_positive_of_half_grid c.N ((by norm_num [grid] : (1:ℚ)/(2*grid)≤128).trans hc.Nmin)

theorem physical_geometry (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (hguard : (L c U).guard)
    (hU : ∀ u,U=some u→count c≤(u:ℝ)) : ArcGeometry c U := by
  obtain ⟨hvL,_,_,hd,hlo,hmid⟩ := literal_guards c U hguard
  have hvq : 0<vl c := (by norm_num : (0:ℚ)<1).trans hvL
  have hvR : (0:ℝ)<vl c := by exact_mod_cast hvq
  have hn := count_pos c hc
  have hvlow := actual_table_reference_lower c.a c.b c.N c.pivot c.m c.lam c.u
    hc.apos.le hc.bmax hc.alo hc.bhi hc.lpos hc.pivmin hc.piv hc.ulo hc.uhi hc.Nmin hc.Nlo
  have hv : 0<V c.m c.lam := by
    by_contra! h
    exact (not_le_of_gt (mul_pos hn hvR))
      (hvlow.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
  have hN : (128:ℝ)≤count c := (by exact_mod_cast hc.Nmin : (128:ℝ)≤c.N).trans hc.Nlo
  have hvup := actual_table_reference_upper c.a c.b c.pivot c.m c.lam c.u
    hc.apos.le hc.alo hc.bhi hc.lpos hc.piv hc.ulo hc.uhi hN
  have hvu : 0<vu c := by
    by_contra! h
    have h' : (vu c:ℝ)≤0 := by exact_mod_cast h
    exact (not_le_of_gt (mul_pos (sq_pos_of_pos hc.lpos) hv))
      (hvup.trans (mul_nonpos_of_nonneg_of_nonpos hn.le h'))
  have hs0 : 0≤smin c := by unfold smin sqrtDown; positivity
  have hspos : 0≤S c := by
    dsimp [S,R]
    exact mul_nonneg hc.lpos.le (Real.sqrt_nonneg _)
  have hS2 : (S c)^2=c.lam^2*V c.m c.lam := by
    dsimp [S,R]
    rw [mul_pow,Real.sq_sqrt hv.le]
  have hsle : (smin c:ℝ)≤S c := by
    have hNq : (0:ℚ)<c.N := (by norm_num : (0:ℚ)<128).trans_le hc.Nmin
    have hh := (sqrtRound_sound (c.N*vl c) (mul_nonneg hNq.le hvq.le)).1
    have hb : ((c.N*vl c:ℚ):ℝ)≤(S c)^2 := by
      rw [hS2,Rat.cast_mul]
      exact (mul_le_mul_of_nonneg_right hc.Nlo hvR.le).trans hvlow
    exact hh.trans ((Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq hspos))
  refine ⟨hv,hvu,hs0,hsle,?_,hlo,hd,hmid⟩
  intro v h
  cases U with
  | none => simp [smax] at h
  | some u =>
    have he : sqrtUp (u*vu c)=v := by simpa [smax,ledgerVu_eq_vu c] using h
    have hu := hU u rfl
    have hu0 : 0≤u := by exact_mod_cast (hn.le.trans hu)
    have hvuR : (0:ℝ)≤vu c := by exact_mod_cast hvu.le
    have hW : (S c)^2≤((u*vu c:ℚ):ℝ) := by
      rw [hS2,Rat.cast_mul]
      exact hvup.trans (mul_le_mul_of_nonneg_right hu hvuR)
    rw [←he]
    exact ((Real.sqrt_sq hspos).symm.le.trans (Real.sqrt_le_sqrt hW)).trans
      (sqrtRound_sound (u*vu c) (mul_nonneg hu0 hvu.le)).2

lemma max3_nonneg (c : Cell) (hc : CellOK c) : 0≤Q3 c := by
  unfold Q3 maxMoment
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (Nat.cast_nonneg _)
  apply le_trans _ (le_max_left _ _)
  unfold cubicWeight
  rw [(tilt_probability i c.lam).1]
  have h := v_nonneg (c.lam*(2:ℝ)^i)
    (mul_nonneg hc.lpos.le (pow_nonneg (by norm_num : (0:ℝ)≤2) i))
  change 0≤variance (p (c.lam*(2:ℝ)^i)) at h
  positivity

lemma max4_nonneg (c : Cell) (_hc : CellOK c) : 0≤Q4 c := by
  unfold Q4 maxMoment
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (Nat.cast_nonneg _)
  apply le_trans _ (le_max_left _ _)
  unfold fourthWeight
  rw [(tilt_probability i c.lam).1]
  have h := c4_nonneg' (c.lam*(2:ℝ)^i)
  change 0≤fourthCost (variance (p (c.lam*(2:ℝ)^i))) at h
  positivity

structure Rates (c : Cell) (U : Option ℚ) : Prop where
  geom : ArcGeometry c U
  b4nonneg : 0≤b4 c U
  bxnonneg : 0≤bx c U
  kpos : 0<kap c U
  Annonneg : 0≤(L c U).An
  Apnonneg : 0≤(L c U).Ap
  fourth : Q4 c≤24*b4 c U*(R c.m c.lam)^4
  third : Q3 c≤6*b3 c U*(R c.m c.lam)^3
  cross : kap c U*Q3 c≤6*bx c U*c.lam*(R c.m c.lam)^4
  adverseFirst : E c.m c.lam (SignedSlabPayments.adverse c.m c.lam (kap c U))≤((L c U).An:ℝ)
  adverseSecond : E c.m c.lam (fun p => (SignedSlabPayments.adverse c.m c.lam (kap c U) p)^2)≤((L c U).Ap:ℝ)^2
  variance : E c.m c.lam (fun p => varShift (dep c) (ztilt c.lam) p/(V c.m c.lam))≤D0 c U
  signedMean : E c.m c.lam (fun p => ((c.lam*meanLoss (dep c) (ztilt c.lam) p-4)/
    (c.lam*R c.m c.lam))^2)≤(A0 c U)^2
  base : 0≤1-(3/2)*D0 c U-(13/5)*(A0 c U)^2
  pair_eq : (b3 c U)^2/2=((L c U).B3:ℝ)^2/(72*(vl c:ℝ)^3*(c.N:ℝ))
  base_eq : 1-(3/2)*D0 c U-(13/5)*(A0 c U)^2=((L c U).base:ℝ)

lemma actual_hD_rate (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (hU : ∀ u,U=some u→count c≤(u:ℝ)) (hvq : 0<vl c) :
    E c.m c.lam (fun p => varShift (dep c) (ztilt c.lam) p/(V c.m c.lam))≤D0 c U := by
  cases U with
  | none =>
    have h := LiteralVarianceTable.actual_hD_from_literal_table c.a c.b c.N none
      c.m c.pivot c.lam c.u hc.apos hc.bmax hc.alo hc.bhi hc.lpos hc.pivmin hc.piv
      hc.ulo hc.uhi hc.Nmin hc.Nlo (fun u h => by cases h) hvq
    unfold E D0 dep ztilt depth
    rw [show (L c none).D = LiteralVarianceTable.literalD c.a c.b c.N none from rfl]
    rw [vl_eq_VlowerTable c]
    simpa [normN] using h
  | some u0 =>
    have h := LiteralVarianceTable.actual_hD_from_literal_table c.a c.b c.N (some u0)
      c.m c.pivot c.lam c.u hc.apos hc.bmax hc.alo hc.bhi hc.lpos hc.pivmin hc.piv
      hc.ulo hc.uhi hc.Nmin hc.Nlo hU hvq
    unfold E D0 dep ztilt depth
    rw [show (L c (some u0)).D = LiteralVarianceTable.literalD c.a c.b c.N (some u0) from rfl]
    rw [vl_eq_VlowerTable c]
    simpa [normN] using h

/-- All remaining hypotheses of the concrete arc theorems are
obtained from one containing cell. Neither a moment nor a scalar
margin positivity hypothesis is added beyond the actual guard. -/
theorem actual_rates (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (hl8 : c.lam≤1/8) (hu : 1/2<c.u)
    (hU : ∀ u,U=some u→count c≤(u:ℝ) ∧ u≤400)
    (hguard : (L c U).guard) : Rates c U := by
  have hg := physical_geometry c hc U hguard (fun u hu => (hU u hu).1)
  obtain ⟨hvL,_,hbase,_,_,_⟩ := literal_guards c U hguard
  have hvq : 0<vl c := (by norm_num : (0:ℚ)<1).trans hvL
  have hvR : (0:ℝ)<vl c := by exact_mod_cast hvq
  have hn := count_pos c hc
  have hN := Npos c hc
  have hr := Real.sqrt_pos.2 hg.hv
  have hz : 0≤ztilt c.lam := (Real.exp_pos _).le
  have hs : 0<kap c U := deficitScale_pos U (count c) hn
  have hd : (0:ℝ)<countDen c U := by
    cases U with
    | none =>
      change (0:ℝ)<(sqrtDown c.N:ℝ)
      exact_mod_cast sqrtN_pos c hc
    | some u => exact hN
  have hnorm : (0:ℝ)<normN c U := by
    cases U with
    | none => norm_num [normN]
    | some u => exact hN
  have hsr : (sqrtDown c.N:ℝ)≤Real.sqrt (count c) :=
    (sqrtRound_sound c.N (by exact_mod_cast hN.le)).1.trans (Real.sqrt_le_sqrt hc.Nlo)
  have hkd : kap c U*(countDen c U:ℝ)≤count c := by
    cases U with
    | none =>
      change Real.sqrt (count c)*(sqrtDown c.N:ℝ)≤count c
      exact (mul_le_mul_of_nonneg_left hsr (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hn.le)
    | some u => simpa [kap,deficitScale,countDen] using hc.Nlo
  have hkn : (kap c U)^2*(normN c U:ℝ)≤count c := by
    cases U with
    | none => simp [kap,deficitScale,normN,Real.sq_sqrt hn.le]
    | some u => simpa [kap,deficitScale,normN] using hc.Nlo
  have hvl := actual_table_reference_lower c.a c.b c.N c.pivot c.m c.lam c.u
    hc.apos.le hc.bmax hc.alo hc.bhi hc.lpos hc.pivmin hc.piv hc.ulo hc.uhi hc.Nmin hc.Nlo
  let W := (c.lam*R c.m c.lam)^2
  have hW : count c*(vl c:ℝ)≤W := by
    dsimp [W,R]
    rw [mul_pow,Real.sq_sqrt hg.hv.le]
    exact hvl
  have hW0 := (mul_pos hn hvR).trans_le hW
  have hT := actual_max_table c hc
  have hT3 : c.lam^3*Q3 c≤count c*((L c U).B3:ℝ) := hT.1
  have hT4 : c.lam^4*Q4 c≤count c*((L c U).B4:ℝ) := hT.2
  have h3nn := max3_nonneg c hc
  have h4nn := max4_nonneg c hc
  have hB3 : 0≤((L c U).B3:ℝ) := by
    by_contra! h
    exact (not_lt_of_ge ((mul_nonneg (pow_nonneg hc.lpos.le _) h3nn).trans hT3))
      (mul_neg_of_pos_of_neg hn h)
  have hB4 : 0≤((L c U).B4:ℝ) := by
    by_contra! h
    exact (not_lt_of_ge ((mul_nonneg (pow_nonneg hc.lpos.le _) h4nn).trans hT4))
      (mul_neg_of_pos_of_neg hn h)
  have hB4n : 0≤b4 c U := by
    unfold b4
    exact div_nonneg hB4 (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hN.le)
  have hBxn : 0≤bx c U := by
    unfold bx
    exact div_nonneg hB3 (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hd.le)
  have hB3n : 0≤b3 c U := by
    unfold b3
    exact div_nonneg hB3 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hnormcost := normalize_costs (count c) (c.N:ℝ) (vl c:ℝ) W
    (c.lam^3*Q3 c) (c.lam^4*Q4 c) ((L c U).B3:ℝ) ((L c U).B4:ℝ)
    (kap c U) (countDen c U:ℝ) hN hc.Nlo hvR hW
    (mul_nonneg (pow_nonneg hc.lpos.le _) h3nn)
    (mul_nonneg (pow_nonneg hc.lpos.le _) h4nn) hB3 hB4 hT3 hT4 hs.le hd hkd
  have hp_eq : (b3 c U)^2/2=((L c U).B3:ℝ)^2/(72*(vl c:ℝ)^3*(c.N:ℝ)) := by
    unfold b3
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hfourth : Q4 c≤24*b4 c U*(R c.m c.lam)^4 := by
    have hh := hnormcost.1
    have he : c.lam^4*Q4 c/(24*W^2)=Q4 c/(24*(R c.m c.lam)^4) := by
      dsimp [W]; field_simp [hc.lpos.ne',hr.ne']
    rw [he] at hh
    have h := (div_le_iff₀ (by positivity : 0<24*(R c.m c.lam)^4)).1 hh
    change Q4 c≤b4 c U*(24*(R c.m c.lam)^4) at h
    nlinarith only [h]
  have hthird : Q3 c≤6*b3 c U*(R c.m c.lam)^3 := by
    have hh := hnormcost.2.1
    have he : (c.lam^3*Q3 c)^2/(72*W^3)=
        (Q3 c/(6*(R c.m c.lam)^3))^2/2 := by
      dsimp [W]; field_simp [hc.lpos.ne',hr.ne']
      ring
    rw [he,←hp_eq] at hh
    have ht : Q3 c/(6*(R c.m c.lam)^3)≤b3 c U := by
      by_contra! hn'
      have hprod := mul_pos (sub_pos.mpr hn')
        (show 0<Q3 c/(6*(R c.m c.lam)^3)+b3 c U by linarith only [hn',hB3n])
      nlinarith only [hh,hprod]
    have h := (div_le_iff₀ (by positivity : 0<6*(R c.m c.lam)^3)).1 ht
    nlinarith only [h]
  have hcross : kap c U*Q3 c≤6*bx c U*c.lam*(R c.m c.lam)^4 := by
    have hh := hnormcost.2.2
    have he : kap c U*(c.lam^3*Q3 c)/(6*W^2)=
        kap c U*Q3 c/(6*c.lam*(R c.m c.lam)^4) := by
      dsimp [W]; field_simp [hc.lpos.ne',hr.ne']
    rw [he] at hh
    have h := (div_le_iff₀ (mul_pos (mul_pos (by norm_num : 0<(6:ℝ)) hc.lpos) (pow_pos hr 4))).1 hh
    change kap c U*Q3 c≤bx c U*(6*c.lam*(R c.m c.lam)^4) at h
    nlinarith only [h]
  have hf := actual_min_dominator c.m c.pivot c.lam c.u c.a c.b c.N U
    hc.lpos hl8 hc.piv hu hc.uhi hc.apos hc.bmax hc.alo hc.bhi hc.Nmin hc.Nlo hU
  change actualNorm (dep c) c.m (ztilt c.lam)
      (fun p => c.lam*meanLoss (dep c) (ztilt c.lam) p-4)/kap c U≤((L c U).A:ℝ) ∧
    jointExpect (dep c) c.m c.m 0 (ztilt c.lam)
      (fun p => max 0 (c.lam*meanLoss (dep c) (ztilt c.lam) p-4))/kap c U≤((L c U).An:ℝ) ∧
    actualNorm (dep c) c.m (ztilt c.lam)
      (fun p => max 0 (c.lam*meanLoss (dep c) (ztilt c.lam) p-4))/kap c U≤((L c U).Ap:ℝ) at hf
  have hAn0R : 0≤((L c U).An:ℝ) :=
    (div_nonneg (joint_nonneg_all (dep c) c.m c.m 0 le_rfl (ztilt c.lam) hz _
      (fun _ => le_max_left _ _)) hs.le).trans hf.2.1
  have hAp0R : 0≤((L c U).Ap:ℝ) :=
    (div_nonneg (Real.sqrt_nonneg _) hs.le).trans hf.2.2
  have hAn : E c.m c.lam (SignedSlabPayments.adverse c.m c.lam (kap c U))≤((L c U).An:ℝ) := by
    unfold E SignedSlabPayments.adverse
    rw [actual_scaled_mean _ _ _ _ hz]
    exact hf.2.1
  have hAp := actual_scaled_square (dep c) c.m (ztilt c.lam) (kap c U)
    ((L c U).Ap:ℝ) hz hs _ hf.2.2
  have hA := actual_scaled_square (dep c) c.m (ztilt c.lam) (kap c U)
    ((L c U).A:ℝ) hz hs _ hf.1
  have heA : (A0 c U)^2=((L c U).A:ℝ)^2/((vl c:ℝ)*(normN c U:ℝ)) := by
    unfold A0
    rw [div_pow,Real.sq_sqrt (by positivity)]
  have hM : E c.m c.lam (fun p => ((c.lam*meanLoss (dep c) (ztilt c.lam) p-4)/
      (c.lam*R c.m c.lam))^2)≤(A0 c U)^2 := by
    have he : (fun p => ((c.lam*meanLoss (dep c) (ztilt c.lam) p-4)/
          (c.lam*R c.m c.lam))^2) =
        fun p => ((kap c U)^2/W)*((c.lam*meanLoss (dep c) (ztilt c.lam) p-4)/kap c U)^2 := by
      funext p
      dsimp [W]
      field_simp [hc.lpos.ne',hr.ne',hs.ne']
    rw [he]
    unfold E
    change jointExpect (dep c) c.m c.m 0 (ztilt c.lam) _ ≤ _
    rw [joint_scale (dep c) c.m c.m 0 le_rfl (ztilt c.lam) hz]
    rw [heA]
    calc
      _ ≤ ((kap c U)^2/W)*((L c U).A:ℝ)^2 :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ (1/((vl c:ℝ)*(normN c U:ℝ)))*((L c U).A:ℝ)^2 :=
        mul_le_mul_of_nonneg_right
          (normalized_mean_square_factor (count c) (vl c:ℝ) W (kap c U) (normN c U:ℝ)
            hn hvR hnorm hW hkn) (sq_nonneg _)
      _ = _ := by ring
  have hbeq : 1-(3/2)*D0 c U-(13/5)*(A0 c U)^2=((L c U).base:ℝ) := by
    rw [heA]
    unfold D0
    cases U <;> simp [L,literalLedger,marginLedger,normN,vl] <;>
      ring
  have hD' := actual_hD_rate c hc U (fun u hu => (hU u hu).1) hvq
  refine ⟨hg,hB4n,hBxn,hs,by exact_mod_cast hAn0R,by exact_mod_cast hAp0R,
    hfourth,hthird,hcross,hAn,hAp,hD',hM,?_,hp_eq,hbeq⟩
  rw [hbeq]
  exact_mod_cast hbase.le

end
#print axioms physical_geometry
#print axioms actual_rates

end Swarm.BBFM7.ActualCellRates
