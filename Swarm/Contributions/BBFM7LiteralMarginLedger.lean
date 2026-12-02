import Swarm.Contributions.BBFM7DirectedRewardFold
import Swarm.Contributions.BBFM7DirectedSlabGeometry
import Swarm.Contributions.BBFM7AggregateLoss
import Swarm.Contributions.BBFM7OuterUnconditionalCurvature
import Swarm.Contributions.BBFM7ExactFourierInversion
import Swarm.Contributions.BBFM7ReferenceVariance
import Swarm.Contributions.BBFM7ActualSignedArc128

/-! The exact #422 executable margin ledger. The executable evaluator is
unchanged; the projections below expose its independently rounded
payments. No new cell grid, numerical oracle or choice of a minimizing
physical angular row. -/

namespace Swarm.BBFM7.LiteralMarginLedger

open DirectedScalarReplay
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open SourcePathKernel.JointMoments.AggregateLoss
open OuterReferenceMoments OuterDependentMoments OuterUnconditionalCurvature
open ActualSignedArc128 ReferenceVariance
open RetainedFourier RetainedFourier.SignedError
open Set MeasureTheory Polynomial BinaryResearch
open scoped Interval

def literalLedger (a b N : ℚ) (U : Option ℚ) : DirectedScalarReplay.Ledger :=
  marginLedger a b N U

/-- The ledger is definitionally the original evaluator, not an
externally reconstructed scalar certificate. -/
theorem literalLedger_value (a b N : ℚ) (U : Option ℚ) :
    (literalLedger a b N U).value = margin a b N U := rfl

def cellLedger (b i : ℕ) : Ledger :=
  literalLedger ((128+(i:ℚ))/256) ((129+(i:ℚ))/256)
    (band b).1 (band b).2

theorem cellLedger_value (b i : ℕ) :
    (cellLedger b i).value = cellMargin b i := by
  unfold cellLedger cellMargin
  exact literalLedger_value _ _ _ _

/-- Acceptance entails the actual guard and strict *unrounded*
signed budget, with no appeal to Python. -/
theorem accepted_ledger (b i : ℕ) (h : cellAccepted b i = true) :
    (cellLedger b i).guard ∧
    (9/500:ℚ) < (cellLedger b i).G-(cellLedger b i).err-
      (cellLedger b i).t2-(cellLedger b i).ref := by
  have hpos : (9/500:ℚ) < cellMargin b i := of_decide_eq_true h
  rw [← cellLedger_value] at hpos
  unfold Ledger.value at hpos
  split at hpos
  · rename_i hg
    exact ⟨hg,hpos.trans_le (down_le _)⟩
  · norm_num at hpos

noncomputable section

/-- The actual reference less both actual errors, in the units of
the exact checker. The final soundness target is a lower bound by
cellMargin on this quantity, not by an unrelated Gaussian score. -/
def actualGap (m k : ℕ) (lam : ℝ) : ℝ :=
  let d := Nat.log 2 m+1
  let z := Real.exp (-lam)
  (V m lam)^((3:ℝ)/2) *
    ((∫ t in (0:ℝ)..(9*lam/32),
        2*(1-Real.cos t)*mixGaussian d m z t k) -
     (∫ t in (0:ℝ)..(9*lam/32),2*(1-Real.cos t)*
        jointExpect d m m 0 z (signedPathErrorS d m lam 4 t)) -
     (∫ t in (9*lam/32)..Real.pi,2*(1-Real.cos t)*
        |ExactFourier.phase (numB (2*m)) z k t|))

/-- Final arithmetic: once the three outward physical integral
transports have been established, no hbudget, assumed positive
curvature, or extra numerical comparison is needed. This is an
assembly lemma, NOT an assertion that those transports are verified. -/
theorem actual_gap_from_ledger (m k b i : ℕ) (lam : ℝ)
    (hc : cellAccepted b i = true)
    (hG : ((cellLedger b i).G:ℝ)-((cellLedger b i).ref:ℝ) ≤
      (V m lam)^((3:ℝ)/2)*(∫ t in (0:ℝ)..(9*lam/32),
        2*(1-Real.cos t)*mixGaussian (Nat.log 2 m+1) m (Real.exp (-lam)) t k))
    (hE : (V m lam)^((3:ℝ)/2)*(∫ t in (0:ℝ)..(9*lam/32),
        2*(1-Real.cos t)*jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
          (signedPathErrorS (Nat.log 2 m+1) m lam 4 t)) ≤ ((cellLedger b i).err:ℝ))
    (hT : (V m lam)^((3:ℝ)/2)*(∫ t in (9*lam/32)..Real.pi,
        2*(1-Real.cos t)*|ExactFourier.phase
          (numB (2*m)) (Real.exp (-lam)) k t|) ≤ ((cellLedger b i).t2:ℝ)) :
    (9/500:ℝ) < actualGap m k lam := by
  have h := (accepted_ledger b i hc).2
  have hr : (((9/500:ℚ):ℝ) < (((cellLedger b i).G-(cellLedger b i).err-
      (cellLedger b i).t2-(cellLedger b i).ref : ℚ):ℝ)) := Rat.cast_lt.mpr h
  have h' : (9/500:ℝ) < ((cellLedger b i).G:ℝ)-((cellLedger b i).err:ℝ)-
      ((cellLedger b i).t2:ℝ)-((cellLedger b i).ref:ℝ) := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] using hr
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
  linarith only [h',hG,hE,hT]

end

#print axioms literalLedger_value
#print axioms accepted_ledger
#print axioms actual_gap_from_ledger

end Swarm.BBFM7.LiteralMarginLedger
