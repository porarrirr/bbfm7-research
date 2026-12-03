import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot876_883_certificate : rangeBelow finiteCut 875 883 3524 2865 10 = true := by
  decide +kernel
theorem Pilot876_883_source (m k : ℕ) (hlo : 876 ≤ m) (hhi : m ≤ 883)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot876_883_certificate m k (by omega) hhi hk hcut
#print axioms Pilot876_883_source
end Swarm.BBFM7.LazyCarry.BitReplay
