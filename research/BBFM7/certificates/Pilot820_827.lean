import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot820_827_certificate : rangeBelow finiteCut 819 827 3300 2609 10 = true := by
  decide +kernel
theorem Pilot820_827_source (m k : ℕ) (hlo : 820 ≤ m) (hhi : m ≤ 827)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot820_827_certificate m k (by omega) hhi hk hcut
#print axioms Pilot820_827_source
end Swarm.BBFM7.LazyCarry.BitReplay
