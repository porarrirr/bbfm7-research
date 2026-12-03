import LowerThrough915
import BBFM7ResumeFill916To947Result
import BBFM7ResumeFill948To1023Result
import ResumeThrough1152

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

/-- Full coefficient comparisons below 512 and strict-cutoff comparisons
from row 512 through row 1152. -/
theorem sourceFiniteThrough1152 (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 1152)
    (hk : 1 ≤ k) (hregion : m < 512 ∨ k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases hlower : m ≤ 915
  · exact sourceThrough915 m k hm hlower hk hregion
  have hcut := hregion.resolve_left (by omega)
  by_cases h947 : m ≤ 947
  · exact p916To947FillSource m k (by omega) h947 hk hcut
  by_cases h1023 : m ≤ 1023
  · exact p948To1023FillSource m k (by omega) h1023 hk hcut
  exact source1024To1152 m k (by omega) hhi hk hcut

#print axioms sourceFiniteThrough1152
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
