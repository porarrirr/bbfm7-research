import Swarm.Contributions.BBFM7ActualCellRates
import Swarm.Contributions.BBFM7DirectedReplayAll
import Swarm.Contributions.BBFM7IntegratedChordSource
import Mathlib.Data.Rat.Cast.Lemmas

/-! Full literal-cell endpoint candidate. No externally supplied low
margin, moment, angular, quadrature, or scalar-budget assumption. -/

open Finset Set MeasureTheory Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.ActualCellMargin

open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open SourcePathKernel.JointMoments.AggregateLoss
open ActualSignedArc128 OuterUnconditionalCurvature
open SlabSourceBounds SlabQuadrature SignedSlabPayments SignedGaussianClosure
open SignedMarginAssembly LiteralHighTail128
open ConcreteAngularTable ConcreteAngularWitness ConcreteAngularIntegral
open ConcreteLowArcIntegral LiteralTableMoments LiteralLowArcTable LiteralRowTransport
open DirectedScalarReplay DirectedCoverageCross DirectedQuadratureSoundness
open LiteralMarginLedger CellMarginMoments CellMarginFold CellArcTransport ActualCellRates
open AdjointCarryTransport

noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

lemma ledger_err (c : Cell) (U : Option ℚ) :
    (L c U).err=DirectedScalarReplay.up ((L c U).B4*(L c U).e6/(24*vl c*vl c*c.N)+
      (L c U).B3*(L c U).B3*(L c U).e8/(72*(vl c)^3*c.N)+
      (L c U).B3*(L c U).ep/(6*vl c*vl c*countDen c U)) := by
  cases U <;> rfl

lemma ledger_G (c : Cell) (U : Option ℚ) :
    (L c U).G=down ((1253/1000)*(L c U).base) := rfl

def refTail (c : Cell) (U : Option ℚ) : ℚ :=
  DirectedScalarReplay.reward (groups (rows c) none) c.N (bcut*smin c) none
    (aminQ c U/2) 2 (vu c) 1

def refLattice (c : Cell) (U : Option ℚ) : ℚ :=
  DirectedScalarReplay.reward (groups (rows c) none) c.N 0 none
    (aminQ c U/2) 4 (vu c) 1

lemma ledger_ref (c : Cell) (U : Option ℚ) :
    (L c U).ref=DirectedScalarReplay.up (refTail c U+refLattice c U/(768*c.N*vl c)) := by
  rw [show (L c U).ref=DirectedScalarReplay.up (DirectedScalarReplay.reward (groups (rows c) none) c.N (bcut*smin c) none
      ((L c U).amin/2) 2 (vu c) 1+
      DirectedScalarReplay.reward (groups (rows c) none) c.N 0 none
        ((L c U).amin/2) 4 (vu c) 1/(768*c.N*vl c)) by cases U <;> rfl]
  rw [ledger_amin]
  rfl

theorem actual_cell_low_payment (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (r : Rates c U) :
    (V c.m c.lam)^((3:ℝ)/2)*(∫ t in (0:ℝ)..(9*c.lam/32),
      2*(1-Real.cos t)*E c.m c.lam
        (signedPathErrorS (depth c.m) c.m c.lam 4 t))≤((L c U).err:ℝ) := by
  have h := actual_low_fold c hc U r.geom (b4 c U) (b3 c U) (bx c U)
    (kap c U) r.b4nonneg r.bxnonneg r.kpos r.Annonneg r.Apnonneg
    r.fourth r.third r.cross r.adverseFirst r.adverseSecond
  rw [normalized_weighted_integral c.m c.lam 0 (9*c.lam/32) r.geom.hv,
    mul_zero]
  have he : (fun s => multiplier c.m c.lam s*E c.m c.lam
      (signedPathErrorS (depth c.m) c.m c.lam 4 (s/R c.m c.lam))) =
      (fun s => errorFourth c.m c.lam s+errorPair c.m c.lam s+errorCross c.m c.lam s) :=
    funext (normalized_error_split c.m c.lam)
  have hi4 := (fourth_cont c.m c.lam).intervalIntegrable (μ := MeasureTheory.volume) (0:ℝ)
    (R c.m c.lam*(9*c.lam/32))
  have hip := (pair_cont c.m c.lam).intervalIntegrable (μ := MeasureTheory.volume) (0:ℝ)
    (R c.m c.lam*(9*c.lam/32))
  have hix := (cross_cont c.m c.lam).intervalIntegrable (μ := MeasureTheory.volume) (0:ℝ)
    (R c.m c.lam*(9*c.lam/32))
  have hi4p := ((fourth_cont c.m c.lam).add (pair_cont c.m c.lam)).intervalIntegrable (μ := MeasureTheory.volume)
    (0:ℝ) (R c.m c.lam*(9*c.lam/32))
  have hout := intervalIntegral.integral_add hi4p hix
  have hin := intervalIntegral.integral_add hi4 hip
  have hsplit : (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),
      errorFourth c.m c.lam s+errorPair c.m c.lam s+errorCross c.m c.lam s)=
      (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorFourth c.m c.lam s)+
      (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorPair c.m c.lam s)+
      (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorCross c.m c.lam s) :=
    hout.trans (congrArg (fun x => x+∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),
      errorCross c.m c.lam s) hin)
  rw [he,hsplit]
  apply h.trans
  rw [r.pair_eq,ledger_err]
  let q : ℚ := (L c U).B4*(L c U).e6/(24*vl c*vl c*c.N)+
      (L c U).B3*(L c U).B3*(L c U).e8/(72*(vl c)^3*c.N)+
      (L c U).B3*(L c U).ep/(6*vl c*vl c*countDen c U)
  have hr : q≤DirectedScalarReplay.up q := le_up q
  have hr' : (q:ℝ)≤(DirectedScalarReplay.up q:ℝ) := Rat.cast_le.mpr hr
  have hqcost : b4 c U*((L c U).e6:ℝ)+
      ((L c U).B3:ℝ)^2/(72*(vl c:ℝ)^3*(c.N:ℝ))*((L c U).e8:ℝ)+
      bx c U*((L c U).ep:ℝ)=(q:ℝ) := by
    unfold b4 bx q
    push_cast
    ring
  exact hqcost.le.trans hr'

theorem actual_cell_tail_payment (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (r : Rates c U) (k : ℕ) (hl8 : c.lam≤1/8) :
    (V c.m c.lam)^((3:ℝ)/2)*(∫ t in (9*c.lam/32)..Real.pi,
      2*(1-Real.cos t)*|ExactFourier.phase (numB (2*c.m)) (ztilt c.lam) k t|)≤
      ((L c U).t2:ℝ) := by
  have hN : (128:ℝ)≤count c := (by exact_mod_cast hc.Nmin : (128:ℝ)≤c.N).trans hc.Nlo
  have hC := sqrtN_pos c hc
  have hCr : (0:ℝ)<sqrtDown c.N := by exact_mod_cast hC
  have hCle := (sqrtRound_sound c.N (by exact_mod_cast (Npos c hc).le)).1.trans
    (Real.sqrt_le_sqrt hc.Nlo)
  have hh := literal_high_integral_payment c.m k c.lam (smin c:ℝ)
    (sqrtDown c.N:ℝ) hc.lpos hl8 hN (by exact_mod_cast r.geom.smin0)
    r.geom.smin_le hCr hCle
  have hd25 : 0<sqrtDown c.N/25 := div_pos hC (by norm_num)
  have hd80 : 0<sqrtDown c.N/80 := div_pos hC (by norm_num)
  have ha2 : 0≤2*smin c := mul_nonneg (by norm_num) r.geom.smin0
  have ha8 : 0≤8*smin c := mul_nonneg (by norm_num) r.geom.smin0
  have ht1 := tailExp2_scalar_sound (sqrtDown c.N/25) (2*smin c) hd25 ha2
  have ht2 := tailExp2_scalar_sound (sqrtDown c.N/80) (8*smin c) hd80 ha8
  have ht : exponentialTail2 ((sqrtDown c.N:ℝ)/25) (2*(smin c:ℝ))+
      2*exponentialTail2 ((sqrtDown c.N:ℝ)/80) (8*(smin c:ℝ))≤(highPay c:ℝ) := by
    unfold exponentialTail2 highPay
    push_cast at ht1 ht2 ⊢
    linarith only [ht1,ht2]
  let f : ℝ → ℝ := fun t => 2*(1-Real.cos t)*
    |ExactFourier.phase (numB (2*c.m)) (ztilt c.lam) k t|
  have hf : Continuous f := by
    dsimp [f]
    exact (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
      (ExactFourier.phase_continuous (numB (2*c.m)) (ztilt c.lam) k).abs
  have hs : (∫ t in (9*c.lam/32)..(2*c.lam),f t)+
      (∫ t in (2*c.lam)..Real.pi,f t)=
      ∫ t in (9*c.lam/32)..Real.pi,f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (9*c.lam/32) (2*c.lam))
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (2*c.lam) Real.pi)
  change (V c.m c.lam)^((3:ℝ)/2)*(∫ t in (9*c.lam/32)..Real.pi,f t)≤_
  rw [←hs,mul_add]
  dsimp [f]
  rw [normalized_tail_substitution c.m k c.lam (9*c.lam/32) (2*c.lam) r.geom.hv,
    middleLedger_eq]
  push_cast
  exact add_le_add (actual_middle_fold c hc U r.geom k) (hh.trans ht)

theorem actual_cell_reference_payment (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (r : Rates c U) (k : ℕ) (hl8 : c.lam≤1/8) (hg : (L c U).guard)
    (hk : (k:ℝ)=refMean (depth c.m) c.m (ztilt c.lam)-4/c.lam) :
    ((L c U).G:ℝ)-((L c U).ref:ℝ)≤
      (V c.m c.lam)^((3:ℝ)/2)*(∫ t in (0:ℝ)..(9*c.lam/32),
        2*(1-Real.cos t)*mixGaussian (depth c.m) c.m (ztilt c.lam) t k) := by
  obtain ⟨hvL,ham,_,_,_,_⟩ := literal_guards c U hg
  have hamin : 16/25≤ConcreteAngularWitness.amin c U := ham
  have hvR : (0:ℝ)<vl c := by exact_mod_cast (by linarith only [hvL] : 0<vl c)
  have ha : 0≤bcut*smin c := mul_nonneg (by norm_num [bcut]) r.geom.smin0
  have has : ((bcut*smin c:ℚ):ℝ)≤R c.m c.lam*(9*c.lam/32) := by
    push_cast
    have h := mul_le_mul_of_nonneg_left r.geom.smin_le (show 0≤(9/32:ℝ) by norm_num)
    dsimp [S] at h
    norm_num [bcut]
    nlinarith only [h]
  obtain ⟨wt,hwt,hpayt⟩ := directed_gaussian_witness c hc U r.geom.hvu r.geom.hv
    hamin (bcut*smin c) none ha (by simp) 1
  obtain ⟨wd,hwd,hpayd⟩ := directed_gaussian_witness c hc U r.geom.hvu r.geom.hv
    hamin 0 none (by norm_num) (by simp) 2
  change rewardPayment wt ((bcut*smin c:ℚ):ℝ) (none : Option ℝ) 1≤(refTail c U:ℝ) at hpayt
  change rewardPayment wd ((0:ℚ):ℝ) ((none : Option ℚ).map (fun y => (y:ℝ))) 2≤(refLattice c U:ℝ) at hpayd
  have htr := truncated_gaussian_lower c.m k c.lam (R c.m c.lam*(9*c.lam/32))
    ((bcut*smin c:ℚ):ℝ) (D0 c U) (A0 c U) wt wd hc.lpos r.geom.hv
    hwt hwd (by exact_mod_cast ha) has hk r.variance r.signedMean r.base
  have hvl := actual_table_reference_lower c.a c.b c.N c.pivot c.m c.lam c.u
    hc.apos.le hc.bmax hc.alo hc.bhi hc.lpos hc.pivmin hc.piv hc.ulo hc.uhi hc.Nmin hc.Nlo
  have hcoef := lattice_coefficient (count c) (c.N:ℝ) (vl c:ℝ)
    (V c.m c.lam) c.lam (Npos c hc) hc.Nlo hvR r.geom.hv hc.lpos hl8 hvl
  have hzero := rewardPayment_sound wd 0 0 0 none 2 (by linarith [hwd.dampMin])
    hwd.extraNonneg hwd.fracNonneg hwd.fracLe
    (by norm_num) le_rfl le_rfl (by simp)
  rw [intervalIntegral.integral_same] at hzero
  have hNre : (0:ℝ)<c.N := Npos c hc
  have hcoeffnn : 0≤1/(768*(c.N:ℝ)*(vl c:ℝ)) :=
    div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤768) hNre.le) hvR.le)
  have hprod : (1/(12*V c.m c.lam))*rewardPayment wd 0 none 2≤
      (refLattice c U:ℝ)/(768*(c.N:ℝ)*(vl c:ℝ)) := by
    have h := mul_le_mul hcoef hpayd (by simpa using hzero) hcoeffnn
    have h' : (1/(12*V c.m c.lam))*rewardPayment wd 0 none 2≤
        (1/(768*(c.N:ℝ)*(vl c:ℝ)))*(refLattice c U:ℝ) := by
      simpa using h
    exact h'.trans_eq (by ring)
  have hG : ((L c U).G:ℝ)≤(1253/1000)*(1-(3/2)*D0 c U-(13/5)*(A0 c U)^2) := by
    rw [r.base_eq,ledger_G]
    have hd := down_le ((1253/1000)*(L c U).base)
    have hdcast : ((down ((1253/1000)*(L c U).base):ℚ):ℝ)≤
        (((1253/1000)*(L c U).base:ℚ):ℝ) := Rat.cast_le.mpr hd
    push_cast at hdcast
    exact hdcast
  have href : (refTail c U:ℝ)+(refLattice c U:ℝ)/(768*(c.N:ℝ)*(vl c:ℝ))≤((L c U).ref:ℝ) := by
    rw [ledger_ref]
    exact_mod_cast le_up (refTail c U+refLattice c U/(768*c.N*vl c))
  rw [normalized_weighted_integral c.m c.lam 0 (9*c.lam/32) r.geom.hv,mul_zero]
  change _≤∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),
    multiplier c.m c.lam s*mixAt c.m k c.lam s
  linarith only [htr,hG,hpayt,hprod,href]

/-- The actual signed gap uses the same physical ledger on any accepted
closed interval, not only the original elementary 1/256 cells. -/
theorem gap_of_signed_ledger (m k : ℕ) (lam : ℝ) (L0 : Ledger)
    (hpos : (9/500:ℚ)<L0.G-L0.err-L0.t2-L0.ref)
    (hG : (L0.G:ℝ)-(L0.ref:ℝ) ≤
      (V m lam)^((3:ℝ)/2)*(∫ t in (0:ℝ)..(9*lam/32),
        2*(1-Real.cos t)*mixGaussian (Nat.log 2 m+1) m (Real.exp (-lam)) t k))
    (hE : (V m lam)^((3:ℝ)/2)*(∫ t in (0:ℝ)..(9*lam/32),
        2*(1-Real.cos t)*jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
          (signedPathErrorS (Nat.log 2 m+1) m lam 4 t)) ≤ (L0.err:ℝ))
    (hT : (V m lam)^((3:ℝ)/2)*(∫ t in (9*lam/32)..Real.pi,
        2*(1-Real.cos t)*|ExactFourier.phase
          (numB (2*m)) (Real.exp (-lam)) k t|) ≤ (L0.t2:ℝ)) :
    (9/500:ℝ)<actualGap m k lam := by
  have hq := Rat.cast_strictMono (K:=ℝ) hpos
  push_cast at hq
  let P := (V m lam)^((3:ℝ)/2)
  let IG := ∫ t in (0:ℝ)..(9*lam/32),
    2*(1-Real.cos t)*mixGaussian (Nat.log 2 m+1) m (Real.exp (-lam)) t k
  let IE := ∫ t in (0:ℝ)..(9*lam/32),2*(1-Real.cos t)*
    jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
      (signedPathErrorS (Nat.log 2 m+1) m lam 4 t)
  let IT := ∫ t in (9*lam/32)..Real.pi,2*(1-Real.cos t)*
    |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k t|
  unfold actualGap
  change (9/500:ℝ) < P*(IG-IE-IT)
  have hdist : P*(IG-IE-IT)=P*IG-P*IE-P*IT := by ring
  rw [hdist]
  linarith only [hq,hG,hE,hT]

/-- The same actual physical interval theorem, with a smaller verified
cover. No accepted margin is an additional endpoint hypothesis. -/
theorem actual_small_tilt_gap (m k : ℕ) (lam : ℝ) (hl : 0<lam)
    (hl8 : lam≤1/8) (hn : 128≤(m:ℝ)*lam)
    (hk : (k:ℝ)=refMean (Nat.log 2 m+1) m (Real.exp (-lam))-4/lam) :
    (9/500:ℝ)<actualGap m k lam := by
  obtain ⟨b,i,pivot,hb,hi,hp0,hp1,ha,hbnd,hN,hU,_⟩ :=
    actual_deficit_all_cells m lam hl hl8 hn
  obtain ⟨j,hleft,hright⟩ := adaptive_cover b hb ⟨i,hi⟩
  obtain ⟨hmin,hmax⟩ := adaptive_bounds b hb j
  let c : Cell := ⟨(adaptiveLeft b j.val:ℚ)/256,
    (adaptiveRight b j.val:ℚ)/256,(band b).1,m,pivot,lam,lam*(2:ℝ)^pivot⟩
  let U := (band b).2
  have hpiv3 : 3≤pivot := by
    by_contra! h
    interval_cases pivot <;> norm_num at hp0 <;> linarith only [hp0,hl8]
  have hapos : 0<c.a := by
    have hpos : (0:ℚ)<(adaptiveLeft b j.val:ℚ) := by
      exact_mod_cast (show 0<adaptiveLeft b j.val by omega)
    dsimp [c]
    positivity
  have hbmax : c.b≤1 := by
    have hm : (adaptiveRight b j.val:ℚ)≤256 := by exact_mod_cast hmax
    dsimp [c]
    linarith only [hm]
  have ha' : (c.a:ℝ)≤c.u := by
    have h : (adaptiveLeft b j.val:ℝ)≤128+(i:ℝ) := by exact_mod_cast hleft
    dsimp [c]
    push_cast at ha ⊢
    linarith only [ha,h]
  have hb' : c.u≤(c.b:ℝ) := by
    have h : (129:ℝ)+(i:ℝ)≤(adaptiveRight b j.val:ℝ) := by exact_mod_cast hright
    dsimp [c]
    push_cast at hbnd ⊢
    linarith only [hbnd,h]
  have hNmin : 128≤c.N := by
    dsimp [c]
    interval_cases b <;> norm_num [band]
  have hc : CellOK c := ⟨hapos,hbmax,ha',hb',hl,hpiv3,rfl,hp0.le,hp1,hNmin,hN⟩
  have hacc := all_adaptive_cells_accepted b hb j
  have hm : (9/500:ℚ)<margin c.a c.b c.N U := of_decide_eq_true hacc
  have hledger : (L c U).guard ∧
      (9/500:ℚ)<(L c U).G-(L c U).err-(L c U).t2-(L c U).ref := by
    rw [←literalLedger_value c.a c.b c.N U] at hm
    unfold Ledger.value at hm
    split at hm
    · rename_i hg
      exact ⟨hg,hm.trans_le (down_le _)⟩
    · norm_num at hm
  have rr := actual_rates c hc U hl8 hp0 hU hledger.1
  exact gap_of_signed_ledger m k lam (L c U) hledger.2
    (actual_cell_reference_payment c hc U rr k hl8 hledger.1 hk)
    (actual_cell_low_payment c hc U rr)
    (actual_cell_tail_payment c hc U rr k hl8)

/-- Exact hlow_margin required by the already existing source theorem. -/
theorem hlow_margin_small_tilt (m k : ℕ) (lam : ℝ) (hl : 0<lam)
    (hl8 : lam≤1/8) (hn : 128≤(m:ℝ)*lam)
    (hk : (k:ℝ)=refMean (Nat.log 2 m+1) m (Real.exp (-lam))-4/lam) :
    (∫ t in (0:ℝ)..(9*lam/32),2*(1-Real.cos t)*
        jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
          (signedPathErrorS (Nat.log 2 m+1) m lam 4 t))+
    (∫ t in (9*lam/32)..Real.pi,2*(1-Real.cos t)*
        |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k t|)≤
    ∫ t in (0:ℝ)..(9*lam/32),2*(1-Real.cos t)*
      mixGaussian (Nat.log 2 m+1) m (Real.exp (-lam)) t k := by
  have h := actual_small_tilt_gap m k lam hl hl8 hn hk
  have hmpos : 0 < (m:ℝ) := by
    by_contra hm
    push Not at hm
    have hnon := mul_nonpos_of_nonpos_of_nonneg hm hl.le
    linarith only [hnon,hn]
  have hV : 0 < V m lam := lt_of_lt_of_le
    (by positivity : 0 < (23/20:ℝ)*(m:ℝ)/lam)
    (variance_small_lower_eighth m lam hl hl8 hn)
  unfold actualGap at h
  have hp := pos_of_mul_pos_right ((by norm_num : (0:ℝ)<9/500).trans h)
    (Real.rpow_nonneg hV.le _)
  linarith only [hp]

/-- No curvature margin or unverified moment is a theorem parameter. -/
theorem actual_small_tilt_log_concavity (m k : ℕ) (lam : ℝ)
    (hl : 0<lam) (hl8 : lam≤1/8) (hn : 128≤(m:ℝ)*lam) (hk1 : 1≤k)
    (hk : (k:ℝ)=refMean (Nat.log 2 m+1) m (Real.exp (-lam))-4/lam) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤(numB (2*m)).coeff k^2 :=
  IntegratedChordSource.actual_finite_window_lc_of_margin m k lam hl hl8 hk1 hk
    (hlow_margin_small_tilt m k lam hl hl8 hn hk)

end

#print axioms actual_cell_low_payment
#print axioms actual_cell_tail_payment
#print axioms actual_cell_reference_payment
#print axioms actual_small_tilt_gap
#print axioms hlow_margin_small_tilt
#print axioms actual_small_tilt_log_concavity

end Swarm.BBFM7.ActualCellMargin
