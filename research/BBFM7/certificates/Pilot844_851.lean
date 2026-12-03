import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot844_851_certificate : rangeBelow finiteCut 843 851 3398 2720 10 = true := by
  decide +kernel
theorem Pilot844_851_source (m k : ℕ) (hlo : 844 ≤ m) (hhi : m ≤ 851)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot844_851_certificate m k (by omega) hhi hk hcut
#print axioms Pilot844_851_source
end Swarm.BBFM7.LazyCarry.BitReplay
