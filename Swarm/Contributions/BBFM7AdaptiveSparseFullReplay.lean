import Swarm.Contributions.BBFM7AdaptiveSparseBlock00
import Swarm.Contributions.BBFM7AdaptiveSparseBlock01
import Swarm.Contributions.BBFM7AdaptiveSparseBlock02
import Swarm.Contributions.BBFM7AdaptiveSparseBlock03
import Swarm.Contributions.BBFM7AdaptiveSparseBlock04
import Swarm.Contributions.BBFM7AdaptiveSparseBlock05
import Swarm.Contributions.BBFM7AdaptiveSparseBlock06
import Swarm.Contributions.BBFM7AdaptiveSparseBlock07
import Swarm.Contributions.BBFM7AdaptiveSparseBlock08
import Swarm.Contributions.BBFM7AdaptiveSparseBlock09
import Swarm.Contributions.BBFM7AdaptiveSparseBlock10
import Swarm.Contributions.BBFM7AdaptiveSparseBlock11
import Swarm.Contributions.BBFM7AdaptiveSparseBlock12
import Swarm.Contributions.BBFM7AdaptiveSparseBlock13
import Swarm.Contributions.BBFM7AdaptiveSparseBlock14
import Swarm.Contributions.BBFM7AdaptiveSparseBlock15
import Swarm.Contributions.BBFM7AdaptiveSparseBlock16
import Swarm.Contributions.BBFM7AdaptiveSparseBlock17
import Swarm.Contributions.BBFM7AdaptiveSparseBlock18
import Swarm.Contributions.BBFM7AdaptiveSparseBlock19
import Swarm.Contributions.BBFM7AdaptiveSparseBlock20
import Swarm.Contributions.BBFM7AdaptiveSparseBlock21
import Swarm.Contributions.BBFM7AdaptiveSparseBlock22
import Swarm.Contributions.BBFM7AdaptiveSparseBlock23
import Swarm.Contributions.BBFM7AdaptiveSparseBlock24
import Swarm.Contributions.BBFM7AdaptiveSparseBlock25
import Swarm.Contributions.BBFM7AdaptiveSparseBlock26
import Swarm.Contributions.BBFM7AdaptiveSparseBlock27
import Swarm.Contributions.BBFM7AdaptiveSparseBlock28
import Swarm.Contributions.BBFM7AdaptiveSparseBlock29
import Swarm.Contributions.BBFM7AdaptiveSparseBlock30
import Swarm.Contributions.BBFM7AdaptiveSparseBlock31
import Swarm.Contributions.BBFM7AdaptiveSparseBlock32
import Swarm.Contributions.BBFM7AdaptiveSparseBlock33
import Swarm.Contributions.BBFM7AdaptiveSparseBlock34
import Swarm.Contributions.BBFM7AdaptiveSparseBlock35
import Swarm.Contributions.BBFM7AdaptiveSparseBlock36
import Swarm.Contributions.BBFM7AdaptiveSparseBlock37
import Swarm.Contributions.BBFM7AdaptiveSparseBlock38
import Swarm.Contributions.BBFM7AdaptiveSparseBlock39

open Polynomial BinaryResearch
open Swarm.BBFM7.CentralAdaptiveAssembly
open Swarm.BBFM7.CentralPathLaw

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def groups : List Group := groups00 ++ groups01 ++ groups02 ++ groups03 ++ groups04 ++ groups05 ++ groups06 ++ groups07 ++ groups08 ++ groups09 ++ groups10 ++ groups11 ++ groups12 ++ groups13 ++ groups14 ++ groups15 ++ groups16 ++ groups17 ++ groups18 ++ groups19 ++ groups20 ++ groups21 ++ groups22 ++ groups23 ++ groups24 ++ groups25 ++ groups26 ++ groups27 ++ groups28 ++ groups29 ++ groups30 ++ groups31 ++ groups32 ++ groups33 ++ groups34 ++ groups35 ++ groups36 ++ groups37 ++ groups38 ++ groups39

/-- The schedule is checked against the original concrete witnesses.
This is independent of the expensive coefficient decisions. -/
theorem schedule_eq : groups = schedule 13 0 allTasks := by decide +kernel

theorem groups_ok : groups.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups, List.all_append, Bool.true_and, groups00_ok, groups01_ok, groups02_ok, groups03_ok, groups04_ok, groups05_ok, groups06_ok, groups07_ok, groups08_ok, groups09_ok, groups10_ok, groups11_ok, groups12_ok, groups13_ok, groups14_ok, groups15_ok, groups16_ok, groups17_ok, groups18_ok, groups19_ok, groups20_ok, groups21_ok, groups22_ok, groups23_ok, groups24_ok, groups25_ok, groups26_ok, groups27_ok, groups28_ok, groups29_ok, groups30_ok, groups31_ok, groups32_ok, groups33_ok, groups34_ok, groups35_ok, groups36_ok, groups37_ok, groups38_ok, groups39_ok]

theorem adaptiveFullReplay_true : adaptiveFullReplay = true :=
  replay_of_groups groups schedule_eq groups_ok

/-- Actual central-region strict Turan inequality; there is no
external or Boolean-acceptance premise. -/
theorem actual_numB_central_lc
    (m d k : ℕ) (hm : 512 ≤ m) (hd : m < 2^d) (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128:ℝ)/(m:ℝ))) -
      5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) <
      (numB (2*m)).coeff k^2 :=
  actual_numB_central_lc_adaptive adaptiveFullReplay_true m d k hm hd hk hklo hkhi

#print axioms adaptiveFullReplay_true
#print axioms actual_numB_central_lc
end Swarm.BBFM7.AdaptiveSparseSchedule
