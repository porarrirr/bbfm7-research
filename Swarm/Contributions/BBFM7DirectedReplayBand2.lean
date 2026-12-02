import Swarm.Contributions.BBFM7DirectedReplayPivots

namespace Swarm.BBFM7.DirectedScalarReplay

/-- Original band statement, using the exact shared pivot-row witnesses. -/
theorem band2_accepted (i : Fin 128) : cellAccepted 2 i.val = true :=
  pivot_accepted i ⟨2, by decide⟩

end Swarm.BBFM7.DirectedScalarReplay
