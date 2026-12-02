import Swarm.Contributions.BBFM7FinalCoverageAssembly
import Swarm.Contributions.BBFM7ModerateUnconditionalLC

namespace Swarm.BBFM7.FinalCoverageAssembly

theorem moderateInteriorLC : ModerateInteriorLC := by
  intro m k z hm hk _ hzl hzu hshift
  have hcoordinate : (k : ℝ) = OuterEndpoints.moderateShift m z :=
    hshift.trans (ModerateCurvatureIntegral.moderateShift_eq_refMean_sub m z).symm
  exact ModerateUnconditionalLC.moderate_unconditional_lc m k z hm hzl hzu
    (by omega) hcoordinate

/-- The registered conjecture follows from the reduced finite base and the
small-tilt comparisons with effective count below 20,000. -/
theorem revisedConjecture7_of_finite_small
    (hfinite : FiniteInteriorLC) (hsmall : SmallInteriorLC) :
    BBFM.RevisedConjecture7 :=
  revisedConjecture7_of_regions hfinite moderateInteriorLC hsmall

end Swarm.BBFM7.FinalCoverageAssembly

#print axioms Swarm.BBFM7.FinalCoverageAssembly.revisedConjecture7_of_finite_small
