import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot828_835_certificate : rangeBelow finiteCut 827 835 3335 2649 10 = true := by
  decide +kernel
theorem Pilot828_835_source (m k : ℕ) (hlo : 828 ≤ m) (hhi : m ≤ 835)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot828_835_certificate m k (by omega) hhi hk hcut
#print axioms Pilot828_835_source
end Swarm.BBFM7.LazyCarry.BitReplay
