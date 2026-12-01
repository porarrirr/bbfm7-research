import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 02, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt2637 : ℕ × List Task := (2637, [(300,26)])

theorem tilt2637_accepted : groupCheck tilt2637 = true := by
  decide +kernel

def tilt2641 : ℕ × List Task := (2641, [(301,26)])

theorem tilt2641_accepted : groupCheck tilt2641 = true := by
  decide +kernel

def tilt2642 : ℕ × List Task := (2642, [(256,26)])

theorem tilt2642_accepted : groupCheck tilt2642 = true := by
  decide +kernel

def tilt2644 : ℕ × List Task := (2644, [(257,26)])

theorem tilt2644_accepted : groupCheck tilt2644 = true := by
  decide +kernel

def tilt2645 : ℕ × List Task := (2645, [(259,26), (302,26)])

theorem tilt2645_accepted : groupCheck tilt2645 = true := by
  decide +kernel

def tilt2646 : ℕ × List Task := (2646, [(258,26), (261,26)])

theorem tilt2646_accepted : groupCheck tilt2646 = true := by
  decide +kernel

def tilt2647 : ℕ × List Task := (2647, [(260,26), (262,26)])

theorem tilt2647_accepted : groupCheck tilt2647 = true := by
  decide +kernel

def tilt2649 : ℕ × List Task := (2649, [(303,26)])

theorem tilt2649_accepted : groupCheck tilt2649 = true := by
  decide +kernel

def tilt2650 : ℕ × List Task := (2650, [(264,26)])

theorem tilt2650_accepted : groupCheck tilt2650 = true := by
  decide +kernel

def tilt2651 : ℕ × List Task := (2651, [(263,26), (265,26)])

theorem tilt2651_accepted : groupCheck tilt2651 = true := by
  decide +kernel

def tilt2652 : ℕ × List Task := (2652, [(266,26)])

theorem tilt2652_accepted : groupCheck tilt2652 = true := by
  decide +kernel

def tilt2653 : ℕ × List Task := (2653, [(267,26), (268,26), (292,26), (304,25)])

theorem tilt2653_accepted : groupCheck tilt2653 = true := by
  decide +kernel

def tilt2656 : ℕ × List Task := (2656, [(269,26)])

theorem tilt2656_accepted : groupCheck tilt2656 = true := by
  decide +kernel

def tilt2657 : ℕ × List Task := (2657, [(270,26), (271,26), (272,26), (273,26), (294,26), (305,26)])

theorem tilt2657_accepted : groupCheck tilt2657 = true := by
  decide +kernel

def tilt2659 : ℕ × List Task := (2659, [(274,26)])

theorem tilt2659_accepted : groupCheck tilt2659 = true := by
  decide +kernel

def tilt2660 : ℕ × List Task := (2660, [(306,26)])

theorem tilt2660_accepted : groupCheck tilt2660 = true := by
  decide +kernel

def tilt2661 : ℕ × List Task := (2661, [(275,26), (277,26)])

theorem tilt2661_accepted : groupCheck tilt2661 = true := by
  decide +kernel

def tilt2662 : ℕ × List Task := (2662, [(276,26), (278,26)])

theorem tilt2662_accepted : groupCheck tilt2662 = true := by
  decide +kernel

def tilt2663 : ℕ × List Task := (2663, [(279,26), (280,26)])

theorem tilt2663_accepted : groupCheck tilt2663 = true := by
  decide +kernel

def tilt2664 : ℕ × List Task := (2664, [(281,26), (307,26)])

theorem tilt2664_accepted : groupCheck tilt2664 = true := by
  decide +kernel

def tilt2666 : ℕ × List Task := (2666, [(286,26)])

theorem tilt2666_accepted : groupCheck tilt2666 = true := by
  decide +kernel

def tilt2667 : ℕ × List Task := (2667, [(282,26)])

theorem tilt2667_accepted : groupCheck tilt2667 = true := by
  decide +kernel

def tilt2668 : ℕ × List Task := (2668, [(285,26), (287,26), (308,26)])

theorem tilt2668_accepted : groupCheck tilt2668 = true := by
  decide +kernel

def tilt2669 : ℕ × List Task := (2669, [(283,26), (284,26)])

theorem tilt2669_accepted : groupCheck tilt2669 = true := by
  decide +kernel

def tilt2671 : ℕ × List Task := (2671, [(309,26)])

theorem tilt2671_accepted : groupCheck tilt2671 = true := by
  decide +kernel

def tilt2672 : ℕ × List Task := (2672, [(288,25), (289,25), (290,25), (291,25)])

theorem tilt2672_accepted : groupCheck tilt2672 = true := by
  decide +kernel

def tilt2673 : ℕ × List Task := (2673, [(293,25)])

theorem tilt2673_accepted : groupCheck tilt2673 = true := by
  decide +kernel

def tilt2675 : ℕ × List Task := (2675, [(310,26)])

theorem tilt2675_accepted : groupCheck tilt2675 = true := by
  decide +kernel

def tilt2677 : ℕ × List Task := (2677, [(295,25)])

theorem tilt2677_accepted : groupCheck tilt2677 = true := by
  decide +kernel

def tilt2679 : ℕ × List Task := (2679, [(299,25), (311,25)])

theorem tilt2679_accepted : groupCheck tilt2679 = true := by
  decide +kernel

def tilt2680 : ℕ × List Task := (2680, [(296,25)])

theorem tilt2680_accepted : groupCheck tilt2680 = true := by
  decide +kernel

def tilt2682 : ℕ × List Task := (2682, [(312,25)])

theorem tilt2682_accepted : groupCheck tilt2682 = true := by
  decide +kernel

def tilt2686 : ℕ × List Task := (2686, [(302,25), (313,25)])

theorem tilt2686_accepted : groupCheck tilt2686 = true := by
  decide +kernel

def tilt2688 : ℕ × List Task := (2688, [(256,25)])

theorem tilt2688_accepted : groupCheck tilt2688 = true := by
  decide +kernel

def tilt2690 : ℕ × List Task := (2690, [(257,25), (314,25)])

theorem tilt2690_accepted : groupCheck tilt2690 = true := by
  decide +kernel

def tilt2691 : ℕ × List Task := (2691, [(259,25)])

theorem tilt2691_accepted : groupCheck tilt2691 = true := by
  decide +kernel

def tilt2692 : ℕ × List Task := (2692, [(258,25), (261,25)])

theorem tilt2692_accepted : groupCheck tilt2692 = true := by
  decide +kernel

def tilt2693 : ℕ × List Task := (2693, [(260,25), (262,25), (315,25)])

theorem tilt2693_accepted : groupCheck tilt2693 = true := by
  decide +kernel

def tilt2696 : ℕ × List Task := (2696, [(264,25)])

theorem tilt2696_accepted : groupCheck tilt2696 = true := by
  decide +kernel

def tilt2697 : ℕ × List Task := (2697, [(263,25), (265,25), (292,25), (316,25)])

theorem tilt2697_accepted : groupCheck tilt2697 = true := by
  decide +kernel

def block02 : List (ℕ × List Task) := [tilt2637, tilt2641, tilt2642, tilt2644, tilt2645, tilt2646, tilt2647, tilt2649, tilt2650, tilt2651, tilt2652, tilt2653, tilt2656, tilt2657, tilt2659, tilt2660, tilt2661, tilt2662, tilt2663, tilt2664, tilt2666, tilt2667, tilt2668, tilt2669, tilt2671, tilt2672, tilt2673, tilt2675, tilt2677, tilt2679, tilt2680, tilt2682, tilt2686, tilt2688, tilt2690, tilt2691, tilt2692, tilt2693, tilt2696, tilt2697]

theorem block02_accepted : block02.all groupCheck = true := by
  simp only [block02, List.all_cons, List.all_nil, tilt2637_accepted, tilt2641_accepted, tilt2642_accepted, tilt2644_accepted, tilt2645_accepted, tilt2646_accepted, tilt2647_accepted, tilt2649_accepted, tilt2650_accepted, tilt2651_accepted, tilt2652_accepted, tilt2653_accepted, tilt2656_accepted, tilt2657_accepted, tilt2659_accepted, tilt2660_accepted, tilt2661_accepted, tilt2662_accepted, tilt2663_accepted, tilt2664_accepted, tilt2666_accepted, tilt2667_accepted, tilt2668_accepted, tilt2669_accepted, tilt2671_accepted, tilt2672_accepted, tilt2673_accepted, tilt2675_accepted, tilt2677_accepted, tilt2679_accepted, tilt2680_accepted, tilt2682_accepted, tilt2686_accepted, tilt2688_accepted, tilt2690_accepted, tilt2691_accepted, tilt2692_accepted, tilt2693_accepted, tilt2696_accepted, tilt2697_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
