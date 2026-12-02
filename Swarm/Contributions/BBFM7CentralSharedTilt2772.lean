import Swarm.Contributions.BBFM7CentralSharedWitnesses3
import Swarm.Contributions.BBFM7CentralSharedReplayBounded
import Swarm.Contributions.BBFM7CentralSharedReplayJoin

namespace Swarm.BBFM7.CentralSharedReplay

open CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem replay224 : checkTiltRange 672 2772 354 224 253 witnesses2772 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay254 : checkTiltRange 672 2772 354 254 268 witnesses2772 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay269 : checkTiltRange 672 2772 354 269 283 witnesses2772 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay284 : checkTiltRange 672 2772 354 284 298 witnesses2772 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay299 : checkTiltRange 672 2772 354 299 313 witnesses2772 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay314 : checkTiltRange 672 2772 354 314 328 witnesses2772 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

private theorem replay329 : checkTiltRange 672 2772 354 329 354 witnesses2772 = true := by
  apply checkTiltRange_of_boundedRange
  decide +kernel

theorem tilt2772_ok : checkTiltRange 672 2772 354 224 354 witnesses2772 = true :=
  checkTiltRange_join
    (checkTiltRange_join
      (replay224)
      (checkTiltRange_join
        (replay254)
        (replay269)))
    (checkTiltRange_join
      (checkTiltRange_join
        (replay284)
        (replay299))
      (checkTiltRange_join
        (replay314)
        (replay329)))

#print axioms tilt2772_ok

end Swarm.BBFM7.CentralSharedReplay
