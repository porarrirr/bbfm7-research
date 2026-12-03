import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot860_867_certificate : rangeBelow finiteCut 859 867 3462 2794 10 = true := by
  decide +kernel
theorem Pilot860_867_source (m k : ℕ) (hlo : 860 ≤ m) (hhi : m ≤ 867)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot860_867_certificate m k (by omega) hhi hk hcut
#print axioms Pilot860_867_source
end Swarm.BBFM7.LazyCarry.BitReplay
