import Swarm.Contributions.BBFM7CentralBoundedGuard

/-!
Composition lemmas for a cached evaluator. These do not assert that any
particular cached entry or closed replay is accepted.
-/

open Polynomial BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.CentralFusedReference
open Swarm.BBFM7.CentralBoundedPacked
open Swarm.BBFM7.CentralBoundedGuard

namespace Swarm.BBFM7.CentralFusedSound

theorem actualRowStep_sound (w p N d m : ℕ) (z : ℝ)
    (hz : 0 ≤ z) (hm : m+1 < 2^(d+1))
    (hw : 0 < w) (hp : p ≤ w)
    (a b c f l r e : Entry)
    (ha : Valid w p a (scaledJump (d+1) m z))
    (hb : Valid w p b (scaledRow (d+1) m z))
    (hc : Valid w p c ((bern z)^(2*(m+1))))
    (hf : Valid w p f ((scaledRow d ((m+1)/2) (z^2)).comp (X^2)))
    (hl : mulChecked w p N a b = some l)
    (hr : mulChecked w p N c f = some r)
    (he : addChecked w l r = some e) :
    Valid w p e (scaledRow (d+1) (m+1) z) := by
  rw [scaledRow_step d m z hz hm]
  exact addChecked_sound w p l r e _ _ hw
    (mulChecked_sound w p N a b l _ _ hw hp ha hb hl)
    (mulChecked_sound w p N c f r _ _ hw hp hc hf hr) he

/-- A successful guard of a valid scaled prefix is already in the
unnormalized curvature form required by the central analytic theorem. -/
theorem actualPrefixGuard_henv (w p d M a D B R xi : ℕ) (z : ℝ)
    (ha : a ≤ M) (hz : 0 ≤ z) (e : Entry)
    (hv : Valid w p e (scaledPrefix d M a z))
    (hs : ∀ k, D < k → (scaledPrefix d M a z).coeff k = 0)
    (hc : guardCheck w e D B R xi = true) (j : ℤ) :
    polyMass (tiltedPoly (prefixNumerator M a) z)*((B:ℝ)/2^60)*
      ((R:ℝ)-((j:ℝ)-(xi:ℝ))^2) ≤
      second (coeffZ (tiltedPoly (prefixNumerator M a) z)) j := by
  apply scaledPrefix_henv d M a ha z ((B:ℝ)/2^60) R xi hz j
  simpa only [polyMass] using guardCheck_henv w p e D B R xi
    (scaledPrefix d M a z) hv hs hc j

end Swarm.BBFM7.CentralFusedSound

#print axioms Swarm.BBFM7.CentralFusedSound.actualRowStep_sound
#print axioms Swarm.BBFM7.CentralFusedSound.actualPrefixGuard_henv
