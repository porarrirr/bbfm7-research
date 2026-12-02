import Swarm.Contributions.BBFM7CentralSharedSchedule

namespace Swarm.BBFM7.CentralSharedReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem geometry448_ok : geometryBlock 448 4 = true := by
  decide +kernel

private theorem geometry452_ok : geometryBlock 452 4 = true := by
  decide +kernel

private theorem geometry456_ok : geometryBlock 456 4 = true := by
  decide +kernel

private theorem geometry460_ok : geometryBlock 460 4 = true := by
  decide +kernel

private theorem geometry464_ok : geometryBlock 464 4 = true := by
  decide +kernel

private theorem geometry468_ok : geometryBlock 468 4 = true := by
  decide +kernel

private theorem geometry472_ok : geometryBlock 472 4 = true := by
  decide +kernel

private theorem geometry476_ok : geometryBlock 476 4 = true := by
  decide +kernel

private theorem geometry480_ok : geometryBlock 480 4 = true := by
  decide +kernel

private theorem geometry484_ok : geometryBlock 484 4 = true := by
  decide +kernel

private theorem geometry488_ok : geometryBlock 488 4 = true := by
  decide +kernel

private theorem geometry492_ok : geometryBlock 492 4 = true := by
  decide +kernel

private theorem geometry496_ok : geometryBlock 496 4 = true := by
  decide +kernel

private theorem geometry500_ok : geometryBlock 500 4 = true := by
  decide +kernel

private theorem geometry504_ok : geometryBlock 504 4 = true := by
  decide +kernel

private theorem geometry508_ok : geometryBlock 508 4 = true := by
  decide +kernel

theorem geometry448_block : geometryBlock 448 64 = true :=
  geometryBlock_append
    (geometryBlock_append
      (geometryBlock_append
        (geometryBlock_append
          (geometry448_ok)
          (geometry452_ok))
        (geometryBlock_append
          (geometry456_ok)
          (geometry460_ok)))
      (geometryBlock_append
        (geometryBlock_append
          (geometry464_ok)
          (geometry468_ok))
        (geometryBlock_append
          (geometry472_ok)
          (geometry476_ok))))
    (geometryBlock_append
      (geometryBlock_append
        (geometryBlock_append
          (geometry480_ok)
          (geometry484_ok))
        (geometryBlock_append
          (geometry488_ok)
          (geometry492_ok)))
      (geometryBlock_append
        (geometryBlock_append
          (geometry496_ok)
          (geometry500_ok))
        (geometryBlock_append
          (geometry504_ok)
          (geometry508_ok))))

end Swarm.BBFM7.CentralSharedReplay
