import Swarm.Contributions.BBFM7DeterministicModerateBand0
import Swarm.Contributions.BBFM7DeterministicModerateBand1
import Swarm.Contributions.BBFM7DeterministicModerateBand2
import Swarm.Contributions.BBFM7DeterministicModerateBand3

namespace Swarm.BBFM7.DeterministicModerate

theorem allAccepted :
    cells.all (accept 2048 (some 2560)) = true ∧
    cells.all (accept 2560 (some 4096)) = true ∧
    cells.all (accept 4096 (some 6144)) = true ∧
    cells.all (accept 6144 none) = true :=
  ⟨band0_accepted,band1_accepted,band2_accepted,band3_accepted⟩

#print axioms allAccepted

end Swarm.BBFM7.DeterministicModerate
