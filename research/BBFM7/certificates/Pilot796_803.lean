import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot796_803_certificate : rangeBelow finiteCut 795 803 3207 2502 10 = true := by
  decide +kernel
theorem Pilot796_803_source (m k : ℕ) (hlo : 796 ≤ m) (hhi : m ≤ 803)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot796_803_certificate m k (by omega) hhi hk hcut
#print axioms Pilot796_803_source
end Swarm.BBFM7.LazyCarry.BitReplay
