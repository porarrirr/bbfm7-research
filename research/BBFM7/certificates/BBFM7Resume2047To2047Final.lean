import BBFM7Resume2047To2047Chain
import BBFM7Resume2047TailCheck
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem sourceAt2047 (k : ℕ) (hk : 1 ≤ k) (hcut : k < finiteCut 2047) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*2047)) k :=
  strict_block_sound p2047To2047Rep2046 (by decide) p2047To2047Cert2047
    2047 k (by decide) (by decide) hk hcut
#print axioms sourceAt2047
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
