import Swarm.Contributions.BBFM7JointAngularTilt

/-! Exact mass, first and second moments after joint angular tilting.
The formulas are valid for arbitrary signed B and positive or signed
algebraic r; positivity is needed only for the probabilistic use.
All prefix states can be computed by a single cumulative sum per level. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.TiltedMomentJet
open AdaptivePhase JointLiteralPayoff JointAngularTilt
open SourcePathKernel.JointMoments.AggregateLoss
open LiteralDyadicPaths

noncomputable section

structure Jet where
  mass : ℝ
  first : ℝ
  second : ℝ

def moments (r B : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → Jet
  | 0, _, _, _, _ => ⟨1,0,0⟩
  | d+1, m, lo, a, w =>
    let child := fun j => moments r B d (m/2) 0 ((lo+j)/2) (2*w)
    let c := fun j => B w*((m-(lo+j):ℕ):ℝ)
    let W := fun j => r w^(m-(lo+j))
    ⟨∑ j ∈ range (a+1-lo), W j*(child j).mass,
     ∑ j ∈ range (a+1-lo), W j*((child j).first+c j*(child j).mass),
     ∑ j ∈ range (a+1-lo), W j*((child j).second+
       2*c j*(child j).first+(c j)^2*(child j).mass)⟩

def quadratic (J : Jet) (x A L Q : ℝ) : ℝ :=
  (A+L*x+Q*x^2)*J.mass+(L+2*Q*x)*J.first+Q*J.second

/-- Shifted quadratic evaluation of the literal weighted path
recursion. This avoids enumerating joint paths in the adverse-phase
quadratic or signed-square budget. -/
theorem actual_quadratic (r B : ℕ → ℝ)
    (d m lo a w : ℕ) (x A L Q : ℝ) :
    actualLagPay r B (fun u => A+L*u+Q*u^2) d m lo a w x =
      quadratic (moments r B d m lo a w) x A L Q := by
  induction d generalizing m lo a w x with
  | zero => simp [actualLagPay,moments,quadratic]
  | succ d ih =>
    rw [actualLagPay]
    simp only [quadratic,moments,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    unfold quadratic
    ring

theorem moment_mass (r B : ℕ → ℝ) (d m lo a w : ℕ) :
    (moments r B d m lo a w).mass = cutMass r d m lo a w := by
  have h := actual_quadratic r B d m lo a w 0 1 0 0
  simpa [quadratic,actualLagPay_const_one] using h.symm

theorem centered_square (r B : ℕ → ℝ) (d m lo a w : ℕ) (x S : ℝ) :
    actualLagPay r B (fun u => (u-S)^2) d m lo a w x =
      (moments r B d m lo a w).second+
        2*(x-S)*(moments r B d m lo a w).first+
        (x-S)^2*(moments r B d m lo a w).mass := by
  have he : (fun u : ℝ => (u-S)^2) =
      (fun u => S^2+(-2*S)*u+1*u^2) := by
    funext u
    ring
  rw [he,actual_quadratic,quadratic]
  ring

/-- The complete angular-weighted adverse phase budget on the actual
normalized path law, in terms of one mass/first/second moment recursion. -/
theorem weighted_adverse_jet (z : ℝ) (hz : 0 ≤ z)
    (d m a b w : ℕ) (hd : m < 2^d) (ha : a ≤ m) (hb : b ≤ a)
    (C B : ℕ → ℝ) (x y S t : ℝ) (ht : 0 < t) :
    let J := moments (tiltWeights (tiltRatio z) C) B d m b a w
    (4*t)*jointExpect d m a b (z^w) (fun l =>
      Real.exp (lagTotal C d w l y)*max 0 (lagTotal B d w l x-S)) ≤
      Real.exp y*(J.second+2*(x-S+t)*J.first+
        (x-S+t)^2*J.mass)/cutMass (tiltRatio z) d m b a w := by
  dsimp only
  have h := weighted_adverse z hz d m a b w hd ha hb C B x y S t ht
  rw [centered_square] at h
  convert h using 1 <;> ring

end
end Swarm.BBFM7.TiltedMomentJet
