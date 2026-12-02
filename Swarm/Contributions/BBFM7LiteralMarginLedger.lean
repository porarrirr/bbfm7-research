import Swarm.Contributions.BBFM7DirectedRewardFold
import Swarm.Contributions.BBFM7DirectedSlabGeometry

/-! The exact #422 executable margin ledger. The executable evaluator is
unchanged; the projections below expose its independently rounded
payments. No new cell grid, numerical oracle or choice of a minimizing
physical angular row. -/

namespace Swarm.BBFM7.LiteralMarginLedger

open DirectedScalarReplay
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open OuterReferenceMoments OuterDependentMoments OuterUnconditionalCurvature
open ActualSignedArc128 ReferenceVariance
open RetainedFourier RetainedFourier.SignedError
open Set MeasureTheory Polynomial BinaryResearch
open scoped Interval

abbrev literalLedger (a b N : ℚ) (U : Option ℚ) : Ledger :=
  marginLedger a b N U

/-- The ledger is definitionally the original evaluator, not an
externally reconstructed scalar certificate. -/

theorem literalLedger_value (a b N : ℚ) (U : Option ℚ) :
    (literalLedger a b N U).value = margin a b N U := by
  rfl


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

/-- Acceptance transported to any presentation of the same literal ledger.
The equalities are propositional, so downstream analytic proofs do not need to
unfold the large evaluator merely to identify the same cell. -/
theorem accepted_literalLedger (b i : ℕ) (aq bq N : ℚ) (U : Option ℚ)
    (ha : aq=((128+(i:ℚ))/256)) (hb : bq=((129+(i:ℚ))/256))
    (hN : N=(band b).1) (hU : U=(band b).2)
    (h : cellAccepted b i = true) :
    (literalLedger aq bq N U).guard ∧
    (9/500:ℚ) < (literalLedger aq bq N U).G-(literalLedger aq bq N U).err-
      (literalLedger aq bq N U).t2-(literalLedger aq bq N U).ref := by
  subst aq
  subst bq
  subst N
  subst U
  exact accepted_ledger b i h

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
  have h' : (9/500:ℝ) < ((cellLedger b i).G:ℝ)-((cellLedger b i).err:ℝ)-
      ((cellLedger b i).t2:ℝ)-((cellLedger b i).ref:ℝ) := by
    have hR := (Rat.cast_lt (K := ℝ)).2 h
    push_cast at hR
    exact hR
  unfold actualGap
  rw [mul_sub,mul_sub]
  linarith only [h',hG,hE,hT]

/-- Final assembly transported to any presentation of the same literal ledger. -/
theorem actual_gap_from_literalLedger (m k b i : ℕ) (lam : ℝ)
    (aq bq N : ℚ) (U : Option ℚ)
    (ha : aq=((128+(i:ℚ))/256)) (hb : bq=((129+(i:ℚ))/256))
    (hN : N=(band b).1) (hU : U=(band b).2)
    (hc : cellAccepted b i = true)
    (hG : ((literalLedger aq bq N U).G:ℝ)-((literalLedger aq bq N U).ref:ℝ) ≤
      (V m lam)^((3:ℝ)/2)*(∫ t in (0:ℝ)..(9*lam/32),
        2*(1-Real.cos t)*mixGaussian (Nat.log 2 m+1) m (Real.exp (-lam)) t k))
    (hE : (V m lam)^((3:ℝ)/2)*(∫ t in (0:ℝ)..(9*lam/32),
        2*(1-Real.cos t)*jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
          (signedPathErrorS (Nat.log 2 m+1) m lam 4 t)) ≤
      ((literalLedger aq bq N U).err:ℝ))
    (hT : (V m lam)^((3:ℝ)/2)*(∫ t in (9*lam/32)..Real.pi,
        2*(1-Real.cos t)*|ExactFourier.phase
          (numB (2*m)) (Real.exp (-lam)) k t|) ≤
      ((literalLedger aq bq N U).t2:ℝ)) :
    (9/500:ℝ) < actualGap m k lam := by
  subst aq
  subst bq
  subst N
  subst U
  exact actual_gap_from_ledger m k b i lam hc hG hE hT

end

#print axioms literalLedger_value
#print axioms accepted_ledger
#print axioms actual_gap_from_ledger

end Swarm.BBFM7.LiteralMarginLedger
