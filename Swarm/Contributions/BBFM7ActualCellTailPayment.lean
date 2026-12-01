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
  have ht1 := tailExp2_scalar_sound (sqrtDown c.N/25) (2*smin c)
    (div_pos hC (by norm_num)) (mul_nonneg (by norm_num) r.geom.smin0)
  have ht2 := tailExp2_scalar_sound (sqrtDown c.N/80) (8*smin c)
    (div_pos hC (by norm_num)) (mul_nonneg (by norm_num) r.geom.smin0)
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
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (9*c.lam/32) (2*c.lam))
    (hf.intervalIntegrable (μ := volume) (2*c.lam) Real.pi)
  change (V c.m c.lam)^((3:ℝ)/2)*(∫ t in (9*c.lam/32)..Real.pi,f t)≤_
  rw [←hs,mul_add]
  dsimp [f]
  rw [normalized_tail_substitution c.m k c.lam (9*c.lam/32) (2*c.lam) r.geom.hv,
    middleLedger_eq]
  push_cast
  exact add_le_add (actual_middle_fold c hc U r.geom k) (hh.trans ht)

#print axioms actual_cell_tail_payment

end

end Swarm.BBFM7.ActualCellMargin
