import Swarm.Contributions.BBFM7DirectedRewardFold
import Swarm.Contributions.BBFM7DirectedSlabGeometry

/-! The exact #422 executable margin ledger. The executable evaluator is
unchanged; the projections below expose its independently rounded
payments. No new cell grid, numerical oracle or choice of a minimizing
physical angular row. -/

namespace Swarm.BBFM7.LiteralMarginLedger

open DirectedScalarReplay
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open OuterReferenceMoments OuterDependentMoments OuterUnconditionalCurvature
open ActualSignedArc128 ReferenceVariance
open RetainedFourier RetainedFourier.SignedError
open Set MeasureTheory Polynomial BinaryResearch
open scoped Interval

structure Ledger where
  vl : ℚ
  vu : ℚ
  amin : ℚ
  B3 : ℚ
  B4 : ℚ
  D : ℚ
  A : ℚ
  An : ℚ
  Ap : ℚ
  base : ℚ
  G : ℚ
  e6 : ℚ
  e8 : ℚ
  ep : ℚ
  err : ℚ
  t2 : ℚ
  ref : ℚ
  guard : Prop
  guardDecidable : Decidable guard

def literalLedger (a b N : ℚ) (U : Option ℚ) : Ledger :=
  let rs := (List.range 19).map (row a b)
  let vl := sumQ ((rs.filter (fun r => r.j≥9)).map
    (fun r => down (2*r.tl*r.vl*(1-r.tu/N))))
  let vu := sumQ (rs.map (fun r => DirectedScalarReplay.up (2*r.tu*r.vh)))+1/8192+1/10^8
  let g0 := groups rs none
  let amin := match U with
    | none => down (2*damp g0 N 0 vu)
    | some _ => down (sumQ (g0.map (fun x =>
        down (x.row.tl*min x.o x.g*(1-x.row.tu/N))))/vu)
  let B3 := sumQ (rs.map Row.b3)+1/10^6
  let B4 := sumQ (rs.map Row.b4)+1/10^6
  let D := sumQ (rs.map (fun r =>
    let cap := match U with
      | none => 1/r.tl
      | some u => u/r.tl
    let cap := if r.pl>0 then min cap
      (match U with | none => (3/2)/(r.pl*N) | some _ => (3/2)/r.pl) else cap
    DirectedScalarReplay.up (r.vd*cap)))+
      (match U with | none => (1/10^5)/N | some _ => 1/10^5)
  let ds := (List.range 4).map (fun i => dominator rs N (i+1) 4 U)
  let (A,An,Ap) := ds.foldl (fun (a,n,p) (x,y,z) => (min a x,min n y,min p z))
    (dominator rs N 1 4 U)
  let normN := match U with | none => 1 | some _ => N
  let base := 1-(3/2)*D/(vl*normN)-(13/5)*A*A/(vl*normN)
  let G := down ((1253/1000)*base)
  let B : ℚ := 9/32
  let smin := sqrtDown (N*vl)
  let smax := U.map (fun u => sqrtUp (u*vu))
  let s0 := B*smin
  let (e6,e8,ep) := (List.range 9).foldl (fun (e6,e8,ep) i =>
    let al := B*(i:ℚ)/8
    let bu := min B (B*((i+1:ℕ):ℚ)/8)
    let gs := groups rs (some bu)
    let d := damp gs N 2 vu
    let aa := al*smin
    let bb := if i<8 then some (bu*smin) else smax.map (B*·)
    let cc := moment d aa bb 6
    let w6 := reward gs N aa bb d 6 vu 1
    let w8 := reward gs N aa bb d 8 vu 1
    let w26 := reward gs N aa bb d 6 vu 2
    (e6+w6,e8+w8,ep+DirectedScalarReplay.up (min (An*cc) (Ap*sqrtUp (cc*w26))))) (0,0,0)
  let gb := groups rs (some B)
  let d := damp gb N 2 vu
  let bb := smax.map (B*·)
  let e6 := min e6 (reward gb N 0 bb d 6 vu 1)
  let e8 := min e8 (reward gb N 0 bb d 8 vu 1)
  let ep := min ep (DirectedScalarReplay.up (An*moment d 0 bb 6))
  let err := DirectedScalarReplay.up (B4*e6/(24*vl*vl*N)+B3*B3*e8/(72*vl^3*N)+
    B3*ep/(6*vl*vl*(match U with | none => sqrtDown N | some _ => N)))
  let slabs := B::((List.range 33).map (fun i => (i:ℚ)/16)).filter (fun s => s>B)
  let t2 := sumQ ((slabs.zip (slabs.drop 1++[2])).map (fun (al,bu) =>
    let gs := groups rs (some bu)
    let dd := damp gs N 0 vu
    let aa := al*smin
    let bb := if al<2 then some (bu*smin) else smax.map (2*·)
    reward gs N aa bb dd 2 vu 1))
  let t2 := t2+tailExp2 (sqrtDown N/25) (2*smin)+2*tailExp2 (sqrtDown N/80) (8*smin)
  let ref := DirectedScalarReplay.up (reward g0 N s0 none (amin/2) 2 vu 1+
    reward g0 N 0 none (amin/2) 4 vu 1/(768*N*vl))
  let ok := 1<vl ∧ vu<25/16 ∧ 16/25≤amin ∧ 0<base ∧ 0<d ∧
     (List.range 9).all (fun i => decide (0<damp
        (groups rs (some (min B (B*((i+1:ℕ):ℚ)/8)))) N 2 vu)) ∧
     slabs.all (fun s => decide (0<damp (groups rs
        (some (if s=B then 5/16 else min 2 (s+1/16)))) N 0 vu))
  { vl := vl, vu := vu, amin := amin, B3 := B3, B4 := B4,
    D := D, A := A, An := An, Ap := Ap, base := base, G := G,
    e6 := e6, e8 := e8, ep := ep, err := err, t2 := t2, ref := ref,
    guard := ok, guardDecidable := inferInstance }

def Ledger.value (L : Ledger) : ℚ :=
  @ite ℚ L.guard L.guardDecidable (down (L.G-L.err-L.t2-L.ref)) (-100)

/-- The ledger is definitionally the original evaluator, not an
externally reconstructed scalar certificate. -/
theorem literalLedger_value (a b N : ℚ) (U : Option ℚ) :
    (literalLedger a b N U).value = margin a b N U := by
  unfold literalLedger Ledger.value margin
  dsimp only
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
        AggregateLoss.jointExpect d m m 0 z (signedPathErrorS d m lam 4 t)) -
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
        2*(1-Real.cos t)*AggregateLoss.jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
          (signedPathErrorS (Nat.log 2 m+1) m lam 4 t)) ≤ ((cellLedger b i).err:ℝ))
    (hT : (V m lam)^((3:ℝ)/2)*(∫ t in (9*lam/32)..Real.pi,
        2*(1-Real.cos t)*|ExactFourier.phase
          (numB (2*m)) (Real.exp (-lam)) k t|) ≤ ((cellLedger b i).t2:ℝ)) :
    (9/500:ℝ) < actualGap m k lam := by
  have h := (accepted_ledger b i hc).2
  have h' : (9/500:ℝ) < ((cellLedger b i).G:ℝ)-((cellLedger b i).err:ℝ)-
      ((cellLedger b i).t2:ℝ)-((cellLedger b i).ref:ℝ) := by
    have h2 := (Rat.cast_lt (K := ℝ)).mpr h
    push_cast at h2
    exact h2
  unfold actualGap
  rw [mul_sub (V m lam ^ ((3:ℝ)/2)),mul_sub (V m lam ^ ((3:ℝ)/2))]
  linarith only [h',hG,hE,hT]

end

#print axioms literalLedger_value
#print axioms accepted_ledger
#print axioms actual_gap_from_ledger

end Swarm.BBFM7.LiteralMarginLedger
