import Swarm.Contributions.BBFM7DirectedReplayPivots

namespace Swarm.BBFM7.DirectedScalarReplay

/-- Original band statement, using the exact shared pivot-row witnesses. -/
theorem band1_accepted (i : Fin 128) : cellAccepted 1 i.val = true :=
  pivot_accepted i ⟨1, by decide⟩

end Swarm.BBFM7.DirectedScalarReplay
