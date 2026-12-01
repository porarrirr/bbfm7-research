import Swarm.Contributions.BBFM7ActualCellLowPayment
import Swarm.Contributions.BBFM7ActualCellTailPayment
import Swarm.Contributions.BBFM7ActualCellReferencePayment
import Swarm.Contributions.BBFM7DirectedReplayAll
import Swarm.Contributions.BBFM7IntegratedChordSource

/-! Full literal-cell endpoint candidate. No externally supplied low
margin, moment, angular, quadrature, or scalar-budget assumption. -/

open Finset Set MeasureTheory Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.ActualCellMargin

open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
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

/-- The literal accepted-cell theorem on the whole small-tilt region.
The only index constraint is the shift-four saddle identity. -/
theorem actual_small_tilt_gap (m k : ℕ) (lam : ℝ) (hl : 0<lam)
    (hl8 : lam≤1/8) (hn : 128≤(m:ℝ)*lam)
    (hk : (k:ℝ)=refMean (Nat.log 2 m+1) m (Real.exp (-lam))-4/lam) :
    (9/500:ℝ)<actualGap m k lam := by
  obtain ⟨b,i,pivot,hb,hi,hp0,hp1,ha,hbnd,hN,hU,_⟩ :=
    actual_deficit_all_cells m lam hl hl8 hn
  let c : Cell := ⟨(128+(i:ℚ))/256,(129+(i:ℚ))/256,
    (band b).1,m,pivot,lam,lam*(2:ℝ)^pivot⟩
  let U := (band b).2
  have hpiv3 : 3≤pivot := by
    by_contra! h
    interval_cases pivot <;> norm_num at hp0 <;> linarith only [hp0,hl8]
  have hapos : 0<c.a := by dsimp [c]; positivity
  have hbmax : c.b≤1 := by
    have h : (i:ℚ)≤127 := by exact_mod_cast (show i≤127 by omega)
    dsimp [c]
    linarith only [h]
  have hNmin : 128≤c.N := by
    dsimp [c]
    interval_cases b <;> norm_num [band]
  have hc : CellOK c := ⟨hapos,hbmax,ha,hbnd,hl,hpiv3,rfl,hp0.le,hp1,hNmin,hN⟩
  have hacc : cellAccepted b i=true := all_cells_accepted ⟨b,hb⟩ ⟨i,hi⟩
  have hg : (L c U).guard :=
    (accepted_literalLedger b i c.a c.b c.N U rfl rfl rfl rfl hacc).1
  have rr := actual_rates c hc U hl8 hp0 hU hg
  have hG := actual_cell_reference_payment c hc U rr k hl8 hg hk
  have hE := actual_cell_low_payment c hc U rr
  have hT := actual_cell_tail_payment c hc U rr k hl8
  exact actual_gap_from_literalLedger m k b i lam c.a c.b c.N U
    rfl rfl rfl rfl hacc hG hE hT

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
  have hmpos : 0<(m:ℝ) := by
    by_contra hm
    push Not at hm
    have hnon := mul_nonpos_of_nonpos_of_nonneg hm hl.le
    linarith only [hnon,hn]
  have hV : 0<V m lam := lt_of_lt_of_le
    (by positivity : 0<(23/20:ℝ)*(m:ℝ)/lam)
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

#print axioms actual_small_tilt_gap
#print axioms hlow_margin_small_tilt
#print axioms actual_small_tilt_log_concavity

end Swarm.BBFM7.ActualCellMargin
