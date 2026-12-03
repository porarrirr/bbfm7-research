import Swarm.Contributions.BBFM7FinalCoverageWithModerate
import Swarm.Contributions.BBFM7ActualCellRateSeam
import FinalFiniteInterior

namespace Swarm.Results.BBFM7

theorem proof : BBFM.RevisedConjecture7 :=
  Swarm.BBFM7.FinalCoverageAssembly.revisedConjecture7_of_finite_small
    Swarm.BBFM7.LazyCarry.BitReplay.Resume.finiteInteriorLC
    Swarm.BBFM7.ActualCellRateSeam.smallInteriorLC

end Swarm.Results.BBFM7
