import Swarm.Contributions.BBFM7CentralSharedSchedule

namespace Swarm.BBFM7.CentralSharedReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem geometry320_ok : geometryBlock 320 4 = true := by
  decide +kernel

private theorem geometry324_ok : geometryBlock 324 4 = true := by
  decide +kernel

private theorem geometry328_ok : geometryBlock 328 4 = true := by
  decide +kernel

private theorem geometry332_ok : geometryBlock 332 4 = true := by
  decide +kernel

private theorem geometry336_ok : geometryBlock 336 4 = true := by
  decide +kernel

private theorem geometry340_ok : geometryBlock 340 4 = true := by
  decide +kernel

private theorem geometry344_ok : geometryBlock 344 4 = true := by
  decide +kernel

private theorem geometry348_ok : geometryBlock 348 4 = true := by
  decide +kernel

private theorem geometry352_ok : geometryBlock 352 4 = true := by
  decide +kernel

private theorem geometry356_ok : geometryBlock 356 4 = true := by
  decide +kernel

private theorem geometry360_ok : geometryBlock 360 4 = true := by
  decide +kernel

private theorem geometry364_ok : geometryBlock 364 4 = true := by
  decide +kernel

private theorem geometry368_ok : geometryBlock 368 4 = true := by
  decide +kernel

private theorem geometry372_ok : geometryBlock 372 4 = true := by
  decide +kernel

private theorem geometry376_ok : geometryBlock 376 4 = true := by
  decide +kernel

private theorem geometry380_ok : geometryBlock 380 4 = true := by
  decide +kernel

theorem geometry320_block : geometryBlock 320 64 = true :=
  geometryBlock_append
    (geometryBlock_append
      (geometryBlock_append
        (geometryBlock_append
          (geometry320_ok)
          (geometry324_ok))
        (geometryBlock_append
          (geometry328_ok)
          (geometry332_ok)))
      (geometryBlock_append
        (geometryBlock_append
          (geometry336_ok)
          (geometry340_ok))
        (geometryBlock_append
          (geometry344_ok)
          (geometry348_ok))))
    (geometryBlock_append
      (geometryBlock_append
        (geometryBlock_append
          (geometry352_ok)
          (geometry356_ok))
        (geometryBlock_append
          (geometry360_ok)
          (geometry364_ok)))
      (geometryBlock_append
        (geometryBlock_append
          (geometry368_ok)
          (geometry372_ok))
        (geometryBlock_append
          (geometry376_ok)
          (geometry380_ok))))

end Swarm.BBFM7.CentralSharedReplay
