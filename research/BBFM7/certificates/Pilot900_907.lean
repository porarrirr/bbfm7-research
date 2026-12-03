import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot900_907_certificate : rangeBelow finiteCut 899 907 3622 2976 10 = true := by
  decide +kernel
theorem Pilot900_907_source (m k : ℕ) (hlo : 900 ≤ m) (hhi : m ≤ 907)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot900_907_certificate m k (by omega) hhi hk hcut
#print axioms Pilot900_907_source
end Swarm.BBFM7.LazyCarry.BitReplay
