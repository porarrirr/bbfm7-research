import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity0
import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity1
import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity2
import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity3
import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity4
import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity5
import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity6
import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity7
import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity8
import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity9

namespace Swarm.BBFM7.AdaptiveScalarCapIdentity
set_option linter.auxLemma false

theorem cap_match (i : Fin 10) : CapMatch i := by
  fin_cases i
  · exact match_0
  · exact match_1
  · exact match_2
  · exact match_3
  · exact match_4
  · exact match_5
  · exact match_6
  · exact match_7
  · exact match_8
  · exact match_9

end Swarm.BBFM7.AdaptiveScalarCapIdentity

#print axioms Swarm.BBFM7.AdaptiveScalarCapIdentity.cap_match
