import FiniteThrough1152CutoffAudit
import BBFM7ResumeFill1153To1280Result

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

theorem sourceFiniteThrough1280 (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 1280)
    (hk : 1 ≤ k) (hregion : m < 512 ∨ k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases hlo : m ≤ 1152
  · exact sourceFiniteThrough1152 m k hm hlo hk hregion
  exact p1153To1280FillSource m k (by omega) hhi hk (hregion.resolve_left (by omega))

theorem finiteInteriorThrough1280 (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 1280)
    (hk : 2 ≤ k) (_hinterior : k + 1 < BinaryResearch.center (2*m))
    (hregion : m < 512 ∨ k < Swarm.BBFM7.TerminalCutAudit.finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  sourceFiniteThrough1280 m k hm hhi (by omega) (by rwa [assemblyCutoff_eq])

#print axioms finiteInteriorThrough1280
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
