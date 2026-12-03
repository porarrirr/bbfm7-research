import FiniteThrough1152
import Swarm.Contributions.BBFM7TerminalCutAudit

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

theorem assemblyCutoff_eq : finiteCut = Swarm.BBFM7.TerminalCutAudit.finiteCut := rfl

theorem finiteInteriorThrough1152 (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 1152)
    (hk : 2 ≤ k) (_hinterior : k + 1 < BinaryResearch.center (2*m))
    (hregion : m < 512 ∨ k < Swarm.BBFM7.TerminalCutAudit.finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  sourceFiniteThrough1152 m k hm hhi (by omega) (by rwa [assemblyCutoff_eq])

#print axioms finiteInteriorThrough1152
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
