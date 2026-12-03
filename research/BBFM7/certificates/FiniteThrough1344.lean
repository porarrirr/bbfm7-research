import FiniteThrough1280
import BBFM7Resume1281To1344Result
import BBFM7Resume2047To2047Prefix1248

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

theorem sourceFiniteThrough1344 (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 1344)
    (hk : 1 ≤ k) (hregion : m < 512 ∨ k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases hlo : m ≤ 1280
  · exact sourceFiniteThrough1280 m k hm hlo hk hregion
  exact source1281To1344 p2047To2047Rep1248 m k (by omega) hhi hk
    (hregion.resolve_left (by omega))

theorem finiteInteriorThrough1344 (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 1344)
    (hk : 2 ≤ k) (_hinterior : k + 1 < BinaryResearch.center (2*m))
    (hregion : m < 512 ∨ k < Swarm.BBFM7.TerminalCutAudit.finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  sourceFiniteThrough1344 m k hm hhi (by omega) (by rwa [assemblyCutoff_eq])

#print axioms finiteInteriorThrough1344
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
