import Swarm.Contributions.BBFM7ConcreteDeficitEndpoint

/-! The three actual signed-deficit inequalities hold simultaneously
for the componentwise minimum used literally in #422 margin.
Different components may choose different cuts. -/

namespace Swarm.BBFM7.ConcreteDeficitMinimum

open DirectedScalarReplay LiteralCarryAdjoint ConcreteDeficitEndpoint
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open SourceDeficitPayment LiteralCarryResidual

noncomputable section

def Covers (x y z : ℝ) (q : ℚ × ℚ × ℚ) : Prop :=
  x≤(q.1:ℝ) ∧ y≤(q.2.1:ℝ) ∧ z≤(q.2.2:ℝ)

def minTriple : (ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ)
  | (a,n,p),(x,y,z) => (min a x,min n y,min p z)

private lemma le_cast_min (x : ℝ) (a b : ℚ) (ha : x≤(a:ℝ)) (hb : x≤(b:ℝ)) :
    x≤((min a b:ℚ):ℝ) := by
  rcases le_total a b with h|h
  · simpa [min_eq_left h] using ha
  · simpa [min_eq_right h] using hb

lemma covers_min (x y z : ℝ) (q r : ℚ × ℚ × ℚ)
    (hq : Covers x y z q) (hr : Covers x y z r) :
    Covers x y z (minTriple q r) := by
  rcases q with ⟨a,n,p⟩
  rcases r with ⟨b,m,w⟩
  exact ⟨le_cast_min _ _ _ hq.1 hr.1,
    le_cast_min _ _ _ hq.2.1 hr.2.1,le_cast_min _ _ _ hq.2.2 hr.2.2⟩

theorem covers_fold (x y z : ℝ) (qs : List (ℚ × ℚ × ℚ)) (q : ℚ × ℚ × ℚ)
    (hq : Covers x y z q) (hqs : ∀ r∈qs,Covers x y z r) :
    Covers x y z (qs.foldl minTriple q) := by
  induction qs generalizing q with
  | nil => exact hq
  | cons r rs ih =>
    exact ih (minTriple q r) (covers_min x y z q r hq (hqs r (by simp)))
      (fun t ht => hqs t (by simp [ht]))

def bestDeficit (rs : List Row) (N : ℚ) (U : Option ℚ) : ℚ × ℚ × ℚ :=
  ((List.range 4).map (fun i => dominator rs N (i+1) 4 U)).foldl
    minTriple (dominator rs N 1 4 U)

theorem bestDeficit_literal (rs : List Row) (N : ℚ) (U : Option ℚ) :
    bestDeficit rs N U =
      ((List.range 4).map (fun i => dominator rs N (i+1) 4 U)).foldl
        (fun (a,n,p) (x,y,z) => (min a x,min n y,min p z)) (dominator rs N 1 4 U) := rfl

theorem bestDeficit_covers (rs : List Row) (N : ℚ) (U : Option ℚ)
    (x y z : ℝ)
    (h : ∀ c,1≤c → c≤4 → Covers x y z (dominator rs N c 4 U)) :
    Covers x y z (bestDeficit rs N U) := by
  unfold bestDeficit
  apply covers_fold x y z _ _ (h 1 (by omega) (by omega))
  intro r hr
  rcases List.mem_map.mp hr with ⟨i,hi,rfl⟩
  have hi' : i<4 := by simpa using hi
  exact h (i+1) (by omega) (by omega)

theorem actual_finite_best_deficit (m pivot : ℕ) (lam u : ℝ)
    (a b N U : ℚ)
    (hl : 0<lam) (hN : 128≤(m:ℝ)*lam)
    (hp : scaleAt lam pivot=u) (hu0 : 1/2≤u) (hu1 : u≤1)
    (ha : 0<a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ)) (hb : b≤1)
    (hU : (m:ℝ)*lam≤(U:ℝ)) (hU4 : (U:ℝ)≤400) :
    let z := Real.exp (-lam)
    let D := depth m
    Covers (actualNorm D m z (fun l => lam*meanLoss D z l-4))
      (jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4)))
      (actualNorm D m z (fun l => max 0 (lam*meanLoss D z l-4)))
      (bestDeficit (table a b) N (some U)) := by
  dsimp only
  apply bestDeficit_covers
  intro cut hc1 hc4
  exact actual_finite_cell_deficit m pivot cut lam u a b N U
    hl hN hp hu0 hu1 ha hau hub hb hU hU4 hc1 hc4

theorem actual_unbounded_best_deficit (m pivot : ℕ) (lam u : ℝ)
    (a b N : ℚ)
    (hl : 0<lam) (hN : 128≤(m:ℝ)*lam)
    (hp : scaleAt lam pivot=u) (hu0 : 1/2≤u) (hu1 : u≤1)
    (ha : 0<a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ)) (hb : b≤1)
    (hNl : 128≤N) (hNu : (N:ℝ)≤(m:ℝ)*lam) :
    let z := Real.exp (-lam)
    let D := depth m
    let t := Real.sqrt ((m:ℝ)*lam)
    Covers (actualNorm D m z (fun l => lam*meanLoss D z l-4)/t)
      (jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4))/t)
      (actualNorm D m z (fun l => max 0 (lam*meanLoss D z l-4))/t)
      (bestDeficit (table a b) N none) := by
  dsimp only
  apply bestDeficit_covers
  intro cut hc1 hc4
  exact actual_unbounded_cell_deficit m pivot cut lam u a b N
    hl hN hp hu0 hu1 ha hau hub hb hNl hNu hc1 hc4

#print axioms bestDeficit_literal
#print axioms actual_finite_best_deficit
#print axioms actual_unbounded_best_deficit

end
end Swarm.BBFM7.ConcreteDeficitMinimum
