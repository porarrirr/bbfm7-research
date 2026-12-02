import Swarm.Contributions.BBFM7SingleGeometricReplayBand0
import Swarm.Contributions.BBFM7SingleGeometricReplayBand1
import Swarm.Contributions.BBFM7SingleGeometricReplayBand2
import Swarm.Contributions.BBFM7SingleGeometricReplayBand3
import Swarm.Contributions.BBFM7SingleGeometricReplayCover

namespace Swarm.BBFM7.SingleGeometricReplay

theorem allAccepted :
    cells.all (accept 2048 (some 2560)) = true ∧
    cells.all (accept 2560 (some 4096)) = true ∧
    cells.all (accept 4096 (some 6144)) = true ∧
    cells.all (accept 6144 none) = true :=
  ⟨band0_accepted,band1_accepted,band2_accepted,band3_accepted⟩

#print axioms allAccepted
#print axioms tilt_cover
#print axioms row_band_cover

end Swarm.BBFM7.SingleGeometricReplay
