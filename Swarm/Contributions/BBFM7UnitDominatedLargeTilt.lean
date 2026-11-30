import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Supporting scalar inequalities for the argument in
research/BBFM7/notes/unit-dominated-large-tilt-and-sharp-edge.md.
These are not the source-level curvature theorem. The analytic estimates and
their rational interval certificate still need kernel formalization.
-/
namespace Swarm.BBFM7.UnitDominatedLargeTilt

theorem geometric_second_unit (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/9) :
    (1-2*p*(1-p))*(2-2*p*(1-p)) ≤ 2*(1-p)^2 := by
  have h1 : 0 ≤ 1-4*p := by linarith
  have h2 : 0 ≤ 2-p := by linarith
  have h3 := mul_nonneg (sq_nonneg p) h2
  have h4 : 0 ≤ 1-4*p+2*p^2*(2-p) := by nlinarith only [h1,h3]
  have h5 := mul_nonneg hp h4
  nlinarith only [h5]

theorem edge_scalar (u t : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (ht : 0 ≤ t) (ht' : 4*t ≤ u) :
    0 ≤ 1-4*t/3 ∧ 1-u ≤ (1-u/4)*(1-4*t/3)^2 := by
  have hx : 0 ≤ 1-u/4 := by linarith
  have hsq := mul_nonneg hx (sq_nonneg (4*t/3))
  have hcross := mul_nonneg hu ht
  constructor
  · linarith
  · nlinarith only [hsq,hcross,ht',hu]

theorem ratio_from_errors (g B D : ℝ) (hg : 6/5 ≤ g)
    (hB : B ≤ g+1/5) (hD : g-111/100 ≤ D) : (9/140)*B ≤ D := by
  linarith

theorem real_gap_to_turan (a b c t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hgap : a+c ≤ (2-9/140*t)*b) :
    t/16*b^2 ≤ b^2-a*c := by
  have hU : 0 ≤ (2-9/140*t)*b := mul_nonneg (by linarith) hb
  have hprod := mul_nonneg (sub_nonneg.mpr hgap)
    (add_nonneg hU (add_nonneg ha hc))
  have hcoef : (2-9/140*t)^2 ≤ 4-t/4 := by
    have hts := mul_nonneg ht (sub_nonneg.mpr ht1)
    nlinarith only [hts,ht]
  have hs := mul_le_mul_of_nonneg_right hcoef (sq_nonneg b)
  nlinarith only [hprod,hs,sq_nonneg (a-c)]

#print axioms geometric_second_unit
#print axioms edge_scalar
#print axioms ratio_from_errors
#print axioms real_gap_to_turan

end Swarm.BBFM7.UnitDominatedLargeTilt
