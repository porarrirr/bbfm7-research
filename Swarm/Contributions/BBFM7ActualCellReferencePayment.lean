import Swarm.Contributions.BBFM7ActualCellRates

/-! Split payment transports for the literal-cell endpoint. Keeping the
large exact-ledger proofs in separate kernel compilation units bounds
their peak elaboration memory; no proof obligation is weakened. -/

open Finset Set MeasureTheory Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.ActualCellMargin

open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open ActualSignedArc128 OuterUnconditionalCurvature
open SlabSourceBounds SlabQuadrature SignedSlabPayments SignedGaussianClosure
open SignedMarginAssembly LiteralHighTail128
open ConcreteAngularTable ConcreteAngularWitness ConcreteAngularIntegral
open ConcreteLowArcIntegral LiteralTableMoments LiteralLowArcTable LiteralRowTransport
open DirectedScalarReplay DirectedCoverageCross DirectedQuadratureSoundness
open LiteralMarginLedger CellMarginMoments CellMarginFold CellArcTransport ActualCellRates
open AdjointCarryTransport

noncomputable section
set_option maxHeartbeats 8000000

lemma ledger_G (c : Cell) (U : Option ℚ) :
    (L c U).G=down ((1253/1000)*(L c U).base) := rfl

def refTail (c : Cell) (U : Option ℚ) : ℚ :=
  DirectedScalarReplay.reward (groups (rows c) none) c.N (bcut*smin c) none
    ((L c U).amin/2) 2 (vu c) 1

def refLattice (c : Cell) (U : Option ℚ) : ℚ :=
  DirectedScalarReplay.reward (groups (rows c) none) c.N 0 none
    ((L c U).amin/2) 4 (vu c) 1

lemma ledger_ref (c : Cell) (U : Option ℚ) :
    (L c U).ref=up (refTail c U+refLattice c U/(768*c.N*vl c)) := by
  cases U <;> rfl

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
  change rewardPayment wt ((bcut*smin c:ℚ):ℝ) none 1≤
    (DirectedScalarReplay.reward (groups (rows c) none) c.N (bcut*smin c) none
      (aminQ c U/2) 2 (vu c) 1:ℝ) at hpayt
  rw [←ledger_amin c U] at hpayt
  change rewardPayment wt ((bcut*smin c:ℚ):ℝ) none 1≤(refTail c U:ℝ) at hpayt
  have hpayd0 : rewardPayment wd 0 none 2≤
      (DirectedScalarReplay.reward (groups (rows c) none) c.N 0 none
        (aminQ c U/2) 4 (vu c) 1:ℝ) := by
    unfold aminQ
    simpa using hpayd
  rw [←ledger_amin c U] at hpayd0
  change rewardPayment wd 0 none 2≤(refLattice c U:ℝ) at hpayd0
  replace hpayd := hpayd0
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
  have hprod : (1/(12*V c.m c.lam))*rewardPayment wd 0 none 2≤
      (refLattice c U:ℝ)/(768*(c.N:ℝ)*(vl c:ℝ)) := by
    have hcoef0 : 0≤1/(768*(c.N:ℝ)*(vl c:ℝ)) :=
      div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (Npos c hc).le) hvR.le)
    have h := mul_le_mul hcoef hpayd hzero hcoef0
    calc
      _ ≤ (1/(768*(c.N:ℝ)*(vl c:ℝ)))*(refLattice c U:ℝ) := h
      _ = _ := by ring
  have hG : ((L c U).G:ℝ)≤(1253/1000)*(1-(3/2)*D0 c U-(13/5)*(A0 c U)^2) := by
    rw [r.base_eq,ledger_G]
    have hd := down_le ((1253/1000)*(L c U).base)
    have hr : ((down ((1253/1000)*(L c U).base):ℚ):ℝ)≤
        (((1253/1000)*(L c U).base:ℚ):ℝ) := by exact_mod_cast hd
    simpa using hr
  have href : (refTail c U:ℝ)+(refLattice c U:ℝ)/(768*(c.N:ℝ)*(vl c:ℝ))≤((L c U).ref:ℝ) := by
    rw [ledger_ref]
    have hu := le_up (refTail c U+refLattice c U/(768*c.N*vl c))
    have hr : ((refTail c U+refLattice c U/(768*c.N*vl c):ℚ):ℝ)≤
        (up (refTail c U+refLattice c U/(768*c.N*vl c)):ℝ) := by exact_mod_cast hu
    simpa using hr
  rw [normalized_weighted_integral c.m c.lam 0 (9*c.lam/32) r.geom.hv,mul_zero]
  change _≤∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),
    multiplier c.m c.lam s*mixAt c.m k c.lam s
  linarith only [htr,hG,hpayt,hprod,href]

#print axioms actual_cell_reference_payment

end

end Swarm.BBFM7.ActualCellMargin
