import BBFM7Resume1152To1152Compare1152
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem source1152To1152 (m k : ℕ) (hlo : 1152 ≤ m) (hhi : m ≤ 1152)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  exact p1152To1152Source1152 m k (by omega) hhi hk hcut

theorem sourceAt1152 (k : ℕ) (hk : 1 ≤ k) (hcut : k < finiteCut 1152) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*1152)) k :=
  source1152To1152 1152 k (by decide) (by decide) hk hcut

#print axioms sourceAt1152
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
