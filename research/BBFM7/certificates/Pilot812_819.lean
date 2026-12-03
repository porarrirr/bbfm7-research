import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot812_819_certificate : rangeBelow finiteCut 811 819 3270 2574 10 = true := by
  decide +kernel
theorem Pilot812_819_source (m k : ℕ) (hlo : 812 ≤ m) (hhi : m ≤ 819)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot812_819_certificate m k (by omega) hhi hk hcut
#print axioms Pilot812_819_source
end Swarm.BBFM7.LazyCarry.BitReplay
