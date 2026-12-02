import Swarm.Contributions.BBFM7CentralRollingKernelBlock00
import Swarm.Contributions.BBFM7CentralRollingKernelBlock01
import Swarm.Contributions.BBFM7CentralRollingKernelBlock02
import Swarm.Contributions.BBFM7CentralRollingKernelBlock03
import Swarm.Contributions.BBFM7CentralRollingKernelBlock04
import Swarm.Contributions.BBFM7CentralRollingKernelBlock05
import Swarm.Contributions.BBFM7CentralRollingKernelBlock06
import Swarm.Contributions.BBFM7CentralRollingKernelBlock07
import Swarm.Contributions.BBFM7CentralRollingKernelBlock08
import Swarm.Contributions.BBFM7CentralRollingKernelBlock09
import Swarm.Contributions.BBFM7CentralRollingKernelBlock10
import Swarm.Contributions.BBFM7CentralRollingKernelBlock11
import Swarm.Contributions.BBFM7CentralRollingKernelBlock12
import Swarm.Contributions.BBFM7CentralRollingKernelBlock13
import Swarm.Contributions.BBFM7CentralRollingKernelBlock14
import Swarm.Contributions.BBFM7CentralRollingKernelBlock15
import Swarm.Contributions.BBFM7CentralRollingKernelBlock16
import Swarm.Contributions.BBFM7CentralRollingKernelBlock17
import Swarm.Contributions.BBFM7CentralRollingKernelBlock18
import Swarm.Contributions.BBFM7CentralRollingKernelBlock19
import Swarm.Contributions.BBFM7CentralRollingKernelBlock20
import Swarm.Contributions.BBFM7CentralRollingKernelBlock21
import Swarm.Contributions.BBFM7CentralRollingKernelBlock22
import Swarm.Contributions.BBFM7CentralRollingKernelBlock23
import Swarm.Contributions.BBFM7CentralRollingKernelBlock24
import Swarm.Contributions.BBFM7CentralRollingKernelBlock25
import Swarm.Contributions.BBFM7CentralRollingKernelBlock26
import Swarm.Contributions.BBFM7CentralRollingKernelBlock27
import Swarm.Contributions.BBFM7CentralRollingKernelBlock28
import Swarm.Contributions.BBFM7CentralRollingKernelBlock29
import Swarm.Contributions.BBFM7CentralRollingKernelBlock30
import Swarm.Contributions.BBFM7CentralRollingKernelBlock31

/-!
The exact 1270 tilt groups exhaust the literal 6469 witnesses. All
coefficient decisions above are ordinary closed kernel decisions; this
file composes them with the source semantics and the verified band theorem.
-/

open Polynomial BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.CentralConcreteBand
open Swarm.BBFM7.CentralRollingClosure

namespace Swarm.BBFM7.CentralRollingKernel

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def concreteSchedule : List (ℕ × List Task) :=
  block00 ++
  block01 ++
  block02 ++
  block03 ++
  block04 ++
  block05 ++
  block06 ++
  block07 ++
  block08 ++
  block09 ++
  block10 ++
  block11 ++
  block12 ++
  block13 ++
  block14 ++
  block15 ++
  block16 ++
  block17 ++
  block18 ++
  block19 ++
  block20 ++
  block21 ++
  block22 ++
  block23 ++
  block24 ++
  block25 ++
  block26 ++
  block27 ++
  block28 ++
  block29 ++
  block30 ++
  block31

theorem schedule_eq : schedule 13 0 allTasks = concreteSchedule := by
  decide +kernel

theorem rollingFull_true : rollingFull = true := by
  unfold rollingFull
  rw [schedule_eq]
  simp only [concreteSchedule, List.all_append, block00_accepted, block01_accepted, block02_accepted, block03_accepted, block04_accepted, block05_accepted, block06_accepted, block07_accepted, block08_accepted, block09_accepted, block10_accepted, block11_accepted, block12_accepted, block13_accepted, block14_accepted, block15_accepted, block16_accepted, block17_accepted, block18_accepted, block19_accepted, block20_accepted, block21_accepted, block22_accepted, block23_accepted, block24_accepted, block25_accepted, block26_accepted, block27_accepted, block28_accepted, block29_accepted, block30_accepted, block31_accepted, Bool.true_and]

/-- No finite-acceptance or abstract soundness hypothesis remains. -/
theorem fullReplay_true : fullReplay = true :=
  fullReplay_of_rolling rollingFull_true

/-- Whole literal central band, all rows and all three source families. -/
theorem actual_central_band (m q d k : ℕ) (hm : 512 ≤ m) (hq : q ≤ 2)
    (hd : m < 2^d) (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128:ℝ)/(m:ℝ))) -
      5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)-(q:ℝ)/2) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ)^2 <
      (2:ℝ)^28*(m:ℝ)^2*((F.coeff k : ℝ)^2-
        (F.coeff (k-1):ℝ)*(F.coeff (k+1):ℝ)) ∧
    F.coeff (k-1)*F.coeff (k+1) < F.coeff k^2 :=
  actual_central_band_concrete fullReplay_true m q d k hm hq hd hk hklo hkhi

/-- Original numerator endpoint over the entire concrete central band.
The acceptance proof is supplied by the complete literal rolling replay. -/
theorem actual_numB_central_lc (m d k : ℕ) (hm : 512 ≤ m)
    (hd : m < 2^d) (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128:ℝ)/(m:ℝ))) -
      5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) <
      (numB (2*m)).coeff k^2 :=
  actual_numB_central_lc_concrete fullReplay_true m d k hm hd hk hklo hkhi

#print axioms actual_numB_central_lc

#print axioms rollingFull_true
#print axioms fullReplay_true
#print axioms actual_central_band

end Swarm.BBFM7.CentralRollingKernel
