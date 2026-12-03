import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot772_779_certificate : rangeBelow finiteCut 771 779 3111 2394 10 = true := by
  decide +kernel
theorem Pilot772_779_source (m k : ℕ) (hlo : 772 ≤ m) (hhi : m ≤ 779)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot772_779_certificate m k (by omega) hhi hk hcut
#print axioms Pilot772_779_source
end Swarm.BBFM7.LazyCarry.BitReplay
