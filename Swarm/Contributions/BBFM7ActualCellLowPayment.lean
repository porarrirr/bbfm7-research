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

lemma ledger_err (c : Cell) (U : Option ℚ) :
    (L c U).err=up ((L c U).B4*(L c U).e6/(24*vl c*vl c*c.N)+
      (L c U).B3*(L c U).B3*(L c U).e8/(72*(vl c)^3*c.N)+
      (L c U).B3*(L c U).ep/(6*vl c*vl c*countDen c U)) := by
  cases U <;> rfl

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
  rw [he]
  have haddOuter :
      ∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),
        errorFourth c.m c.lam s+errorPair c.m c.lam s+errorCross c.m c.lam s =
      (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),
        errorFourth c.m c.lam s+errorPair c.m c.lam s)+
      ∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorCross c.m c.lam s := by
    simpa only [Pi.add_apply] using intervalIntegral.integral_add
      (((fourth_cont c.m c.lam).add (pair_cont c.m c.lam)).intervalIntegrable _ _)
      ((cross_cont c.m c.lam).intervalIntegrable _ _)
  have haddInner :
      ∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),
        errorFourth c.m c.lam s+errorPair c.m c.lam s =
      (∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorFourth c.m c.lam s)+
      ∫ s in (0:ℝ)..(R c.m c.lam*(9*c.lam/32)),errorPair c.m c.lam s := by
    simpa only [Pi.add_apply] using intervalIntegral.integral_add
      ((fourth_cont c.m c.lam).intervalIntegrable _ _)
      ((pair_cont c.m c.lam).intervalIntegrable _ _)
  rw [haddOuter,haddInner]
  apply h.trans
  rw [r.pair_eq]
  let q : ℚ := (L c U).B4*(L c U).e6/(24*vl c*vl c*c.N)+
      (L c U).B3*(L c U).B3*(L c U).e8/(72*(vl c)^3*c.N)+
      (L c U).B3*(L c U).ep/(6*vl c*vl c*countDen c U)
  have hq : (q:ℝ)≤((L c U).err:ℝ) := by
    rw [ledger_err]
    exact_mod_cast le_up q
  apply le_trans _ hq
  apply le_of_eq
  dsimp [q, b4, bx]
  push_cast
  ring

#print axioms actual_cell_low_payment

end

end Swarm.BBFM7.ActualCellMargin
