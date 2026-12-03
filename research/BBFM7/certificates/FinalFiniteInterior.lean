import FiniteThrough1344
import BBFM7Projected1345To1536Result
import BBFM7Projected1537To1728Result
import BBFM7Projected1729To1920Result
import BBFM7Projected1921To2046Result
import BBFM7Resume2047To2047Final
import Swarm.Contributions.BBFM7FinalCoverageAssembly

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

theorem finiteInteriorLC : Swarm.BBFM7.FinalCoverageAssembly.FiniteInteriorLC := by
  intro m k hm hhi hk hInterior hregion
  by_cases h1344 : m ≤ 1344
  · exact finiteInteriorThrough1344 m k hm h1344 hk hInterior hregion
  have hc : k < finiteCut m := by
    rw [assemblyCutoff_eq]
    exact hregion.resolve_left (by omega)
  have hk1 : 1 ≤ k := by omega
  by_cases h1536 : m ≤ 1536
  · exact source1345To1536Projected p2047To2047Rep1344 m k (by omega) h1536 hk1 hc
  by_cases h1728 : m ≤ 1728
  · exact source1537To1728Projected p2047To2047Rep1536 m k (by omega) h1728 hk1 hc
  by_cases h1920 : m ≤ 1920
  · exact source1729To1920Projected p2047To2047Rep1728 m k (by omega) h1920 hk1 hc
  by_cases h2046 : m ≤ 2046
  · exact source1921To2046Projected p2047To2047Rep1920 m k (by omega) h2046 hk1 hc
  have he : m = 2047 := by omega
  subst m
  exact sourceAt2047 k hk1 hc

#print axioms finiteInteriorLC

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
