import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot868_875_certificate : rangeBelow finiteCut 867 875 3492 2828 10 = true := by
  decide +kernel
theorem Pilot868_875_source (m k : ℕ) (hlo : 868 ≤ m) (hhi : m ≤ 875)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot868_875_certificate m k (by omega) hhi hk hcut
#print axioms Pilot868_875_source
end Swarm.BBFM7.LazyCarry.BitReplay
