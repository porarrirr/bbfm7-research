import Swarm.Contributions.BBFM7DirectedReplayPivots

namespace Swarm.BBFM7.DirectedScalarReplay

/-- Original band statement, using the exact shared pivot-row witnesses. -/
theorem band0_accepted (i : Fin 128) : cellAccepted 0 i.val = true :=
  pivot_accepted i ⟨0, by decide⟩

end Swarm.BBFM7.DirectedScalarReplay
