import Swarm.Contributions.BBFM7CentralSharedGeometry
import Swarm.Contributions.BBFM7CentralSharedTilt4096
import Swarm.Contributions.BBFM7CentralSharedTilt4093
import Swarm.Contributions.BBFM7CentralSharedTilt4077
import Swarm.Contributions.BBFM7CentralSharedTilt4047
import Swarm.Contributions.BBFM7CentralSharedTilt4009
import Swarm.Contributions.BBFM7CentralSharedTilt3964
import Swarm.Contributions.BBFM7CentralSharedTilt3913
import Swarm.Contributions.BBFM7CentralSharedTilt3857
import Swarm.Contributions.BBFM7CentralSharedTilt3796
import Swarm.Contributions.BBFM7CentralSharedTilt3731
import Swarm.Contributions.BBFM7CentralSharedTilt3663
import Swarm.Contributions.BBFM7CentralSharedTilt3593
import Swarm.Contributions.BBFM7CentralSharedTilt3521
import Swarm.Contributions.BBFM7CentralSharedTilt3448
import Swarm.Contributions.BBFM7CentralSharedTilt3374
import Swarm.Contributions.BBFM7CentralSharedTilt3300
import Swarm.Contributions.BBFM7CentralSharedTilt3226
import Swarm.Contributions.BBFM7CentralSharedTilt3153
import Swarm.Contributions.BBFM7CentralSharedTilt3080
import Swarm.Contributions.BBFM7CentralSharedTilt3005
import Swarm.Contributions.BBFM7CentralSharedTilt2928
import Swarm.Contributions.BBFM7CentralSharedTilt2850
import Swarm.Contributions.BBFM7CentralSharedTilt2772
import Swarm.Contributions.BBFM7CentralSharedTilt2694
import Swarm.Contributions.BBFM7CentralSharedTilt2618
import Swarm.Contributions.BBFM7CentralSharedTilt2544

namespace Swarm.BBFM7.CentralSharedReplay

open Polynomial BinaryResearch CentralPathLaw CentralSparseRows CentralWitnessData

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem checkedColumn {W n top : ℕ} {ws : Array Witness}
    (hc : checkTiltRange W n top 224 top ws = true) : ColumnAccepted ws := by
  have hmeta : top < 512 ∧ 224 ≤ top ∧ top ≤ top ∧ ws.size = top - 255 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  exact columnAccepted_of_range W n top ws hmeta.2.2.2 hc

/-- Each witness in the transposed schedule has all 33 exact prefix
guards verified. -/
theorem sharedColumnsAccepted : ∀ ws ∈ sharedColumns, ColumnAccepted ws := by
  simp only [sharedColumns, sharedIndexedColumns, List.map_cons, List.map_nil,
    List.forall_mem_cons]
  exact ⟨
    checkedColumn tilt4096_ok,
    checkedColumn tilt4093_ok,
    checkedColumn tilt4077_ok,
    checkedColumn tilt4047_ok,
    checkedColumn tilt4009_ok,
    checkedColumn tilt3964_ok,
    checkedColumn tilt3913_ok,
    checkedColumn tilt3857_ok,
    checkedColumn tilt3796_ok,
    checkedColumn tilt3731_ok,
    checkedColumn tilt3663_ok,
    checkedColumn tilt3593_ok,
    checkedColumn tilt3521_ok,
    checkedColumn tilt3448_ok,
    checkedColumn tilt3374_ok,
    checkedColumn tilt3300_ok,
    checkedColumn tilt3226_ok,
    checkedColumn tilt3153_ok,
    checkedColumn tilt3080_ok,
    checkedColumn tilt3005_ok,
    checkedColumn tilt2928_ok,
    checkedColumn tilt2850_ok,
    checkedColumn tilt2772_ok,
    checkedColumn tilt2694_ok,
    checkedColumn tilt2618_ok,
    checkedColumn tilt2544_ok,
    checkedColumn tilt2471_ok,
    List.forall_mem_nil _⟩

theorem actual_central_band
    (m q d k : ℕ) (hm : 512 ≤ m) (hq : q ≤ 2) (hd : m < 2 ^ d)
    (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128 : ℝ) / (m : ℝ))) -
      5 * (m : ℝ) / 128 ≤ (k : ℝ))
    (hkhi : (k : ℝ) ≤ (BinaryResearch.center (2 * m) : ℝ) - (q : ℝ) / 2) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ) ^ 2 <
      (2 : ℝ) ^ 28 * (m : ℝ) ^ 2 *
        ((F.coeff k : ℝ) ^ 2 - (F.coeff (k - 1) : ℝ) * (F.coeff (k + 1) : ℝ)) ∧
    F.coeff (k - 1) * F.coeff (k + 1) < F.coeff k ^ 2 :=
  actual_band_of_columns sharedColumns sharedRowCheck sharedColumnsAccepted m q d k hm hq hd hk hklo hkhi

/-- Actual central-band strict coefficient log-concavity. -/
theorem actual_numB_central_lc
    (m d k : ℕ) (hm : 512 ≤ m) (hd : m < 2 ^ d) (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128 : ℝ) / (m : ℝ))) -
      5 * (m : ℝ) / 128 ≤ (k : ℝ))
    (hkhi : (k : ℝ) ≤ (BinaryResearch.center (2 * m) : ℝ)) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) <
      (numB (2 * m)).coeff k ^ 2 :=
  actual_numB_central_lc_of_sharedColumns sharedColumnsAccepted m d k hm hd hk hklo hkhi

#print axioms sharedColumnsAccepted
#print axioms actual_central_band
#print axioms actual_numB_central_lc

end Swarm.BBFM7.CentralSharedReplay
