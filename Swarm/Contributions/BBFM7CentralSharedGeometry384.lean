import Swarm.Contributions.BBFM7CentralSharedSchedule

namespace Swarm.BBFM7.CentralSharedReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem geometry384_ok : geometryBlock 384 4 = true := by
  decide +kernel

private theorem geometry388_ok : geometryBlock 388 4 = true := by
  decide +kernel

private theorem geometry392_ok : geometryBlock 392 4 = true := by
  decide +kernel

private theorem geometry396_ok : geometryBlock 396 4 = true := by
  decide +kernel

private theorem geometry400_ok : geometryBlock 400 4 = true := by
  decide +kernel

private theorem geometry404_ok : geometryBlock 404 4 = true := by
  decide +kernel

private theorem geometry408_ok : geometryBlock 408 4 = true := by
  decide +kernel

private theorem geometry412_ok : geometryBlock 412 4 = true := by
  decide +kernel

private theorem geometry416_ok : geometryBlock 416 4 = true := by
  decide +kernel

private theorem geometry420_ok : geometryBlock 420 4 = true := by
  decide +kernel

private theorem geometry424_ok : geometryBlock 424 4 = true := by
  decide +kernel

private theorem geometry428_ok : geometryBlock 428 4 = true := by
  decide +kernel

private theorem geometry432_ok : geometryBlock 432 4 = true := by
  decide +kernel

private theorem geometry436_ok : geometryBlock 436 4 = true := by
  decide +kernel

private theorem geometry440_ok : geometryBlock 440 4 = true := by
  decide +kernel

private theorem geometry444_ok : geometryBlock 444 4 = true := by
  decide +kernel

theorem geometry384_block : geometryBlock 384 64 = true :=
  geometryBlock_append
    (geometryBlock_append
      (geometryBlock_append
        (geometryBlock_append
          (geometry384_ok)
          (geometry388_ok))
        (geometryBlock_append
          (geometry392_ok)
          (geometry396_ok)))
      (geometryBlock_append
        (geometryBlock_append
          (geometry400_ok)
          (geometry404_ok))
        (geometryBlock_append
          (geometry408_ok)
          (geometry412_ok))))
    (geometryBlock_append
      (geometryBlock_append
        (geometryBlock_append
          (geometry416_ok)
          (geometry420_ok))
        (geometryBlock_append
          (geometry424_ok)
          (geometry428_ok)))
      (geometryBlock_append
        (geometryBlock_append
          (geometry432_ok)
          (geometry436_ok))
        (geometryBlock_append
          (geometry440_ok)
          (geometry444_ok))))

end Swarm.BBFM7.CentralSharedReplay
