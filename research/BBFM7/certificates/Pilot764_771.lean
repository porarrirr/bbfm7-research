import Swarm.Contributions.BBFM7LazyCarryCutReplay
namespace Swarm.BBFM7.LazyCarry.BitReplay
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Pilot764_771_certificate : rangeBelow finiteCut 763 771 3080 2360 10 = true := by
  decide +kernel
theorem Pilot764_771_source (m k : ℕ) (hlo : 764 ≤ m) (hhi : m ≤ 771)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k :=
  rangeBelow_sound (by decide) Pilot764_771_certificate m k (by omega) hhi hk hcut
#print axioms Pilot764_771_source
end Swarm.BBFM7.LazyCarry.BitReplay
