import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot756_763_certificate : rangeBelow finiteCut 755 763 3043 2323 10 = true := by
  decide +kernel
theorem Pilot756_763_source (m k : ℕ) (hlo : 756 ≤ m) (hhi : m ≤ 763)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot756_763_certificate m k (by omega) hhi hk hcut
#print axioms Pilot756_763_source
end Swarm.BBFM7.LazyCarry.BitReplay
