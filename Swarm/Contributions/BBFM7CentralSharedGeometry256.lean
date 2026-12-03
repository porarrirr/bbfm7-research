import Swarm.Contributions.BBFM7CentralSharedSchedule

namespace Swarm.BBFM7.CentralSharedReplay

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem geometry256_ok : geometryBlock 256 4 = true := by
  decide +kernel

private theorem geometry260_ok : geometryBlock 260 4 = true := by
  decide +kernel

private theorem geometry264_ok : geometryBlock 264 4 = true := by
  decide +kernel

private theorem geometry268_ok : geometryBlock 268 4 = true := by
  decide +kernel

private theorem geometry272_ok : geometryBlock 272 4 = true := by
  decide +kernel

private theorem geometry276_ok : geometryBlock 276 4 = true := by
  decide +kernel

private theorem geometry280_ok : geometryBlock 280 4 = true := by
  decide +kernel

private theorem geometry284_ok : geometryBlock 284 4 = true := by
  decide +kernel

private theorem geometry288_ok : geometryBlock 288 4 = true := by
  decide +kernel

private theorem geometry292_ok : geometryBlock 292 4 = true := by
  decide +kernel

private theorem geometry296_ok : geometryBlock 296 4 = true := by
  decide +kernel

private theorem geometry300_ok : geometryBlock 300 4 = true := by
  decide +kernel

private theorem geometry304_ok : geometryBlock 304 4 = true := by
  decide +kernel

private theorem geometry308_ok : geometryBlock 308 4 = true := by
  decide +kernel

private theorem geometry312_ok : geometryBlock 312 4 = true := by
  decide +kernel

private theorem geometry316_ok : geometryBlock 316 4 = true := by
  decide +kernel

theorem geometry256_block : geometryBlock 256 64 = true :=
  geometryBlock_append
    (geometryBlock_append
      (geometryBlock_append
        (geometryBlock_append
          (geometry256_ok)
          (geometry260_ok))
        (geometryBlock_append
          (geometry264_ok)
          (geometry268_ok)))
      (geometryBlock_append
        (geometryBlock_append
          (geometry272_ok)
          (geometry276_ok))
        (geometryBlock_append
          (geometry280_ok)
          (geometry284_ok))))
    (geometryBlock_append
      (geometryBlock_append
        (geometryBlock_append
          (geometry288_ok)
          (geometry292_ok))
        (geometryBlock_append
          (geometry296_ok)
          (geometry300_ok)))
      (geometryBlock_append
        (geometryBlock_append
          (geometry304_ok)
          (geometry308_ok))
        (geometryBlock_append
          (geometry312_ok)
          (geometry316_ok))))

end Swarm.BBFM7.CentralSharedReplay
