import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 03, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt2698 : ℕ × List Task := (2698, [(266,25)])

theorem tilt2698_accepted : groupCheck tilt2698 = true := by
  decide +kernel

def tilt2699 : ℕ × List Task := (2699, [(267,25), (268,25)])

theorem tilt2699_accepted : groupCheck tilt2699 = true := by
  decide +kernel

def tilt2700 : ℕ × List Task := (2700, [(294,25), (297,25), (317,25)])

theorem tilt2700_accepted : groupCheck tilt2700 = true := by
  decide +kernel

def tilt2702 : ℕ × List Task := (2702, [(269,25), (298,25)])

theorem tilt2702_accepted : groupCheck tilt2702 = true := by
  decide +kernel

def tilt2703 : ℕ × List Task := (2703, [(270,25), (271,25), (272,25), (273,25)])

theorem tilt2703_accepted : groupCheck tilt2703 = true := by
  decide +kernel

def tilt2704 : ℕ × List Task := (2704, [(300,25), (318,25)])

theorem tilt2704_accepted : groupCheck tilt2704 = true := by
  decide +kernel

def tilt2705 : ℕ × List Task := (2705, [(274,25)])

theorem tilt2705_accepted : groupCheck tilt2705 = true := by
  decide +kernel

def tilt2706 : ℕ × List Task := (2706, [(275,25), (301,25)])

theorem tilt2706_accepted : groupCheck tilt2706 = true := by
  decide +kernel

def tilt2707 : ℕ × List Task := (2707, [(277,25), (305,25), (306,25)])

theorem tilt2707_accepted : groupCheck tilt2707 = true := by
  decide +kernel

def tilt2708 : ℕ × List Task := (2708, [(276,25), (278,25), (280,25), (303,25), (319,25)])

theorem tilt2708_accepted : groupCheck tilt2708 = true := by
  decide +kernel

def tilt2709 : ℕ × List Task := (2709, [(279,25)])

theorem tilt2709_accepted : groupCheck tilt2709 = true := by
  decide +kernel

def tilt2710 : ℕ × List Task := (2710, [(281,25)])

theorem tilt2710_accepted : groupCheck tilt2710 = true := by
  decide +kernel

def tilt2711 : ℕ × List Task := (2711, [(320,25)])

theorem tilt2711_accepted : groupCheck tilt2711 = true := by
  decide +kernel

def tilt2712 : ℕ × List Task := (2712, [(286,25), (307,25)])

theorem tilt2712_accepted : groupCheck tilt2712 = true := by
  decide +kernel

def tilt2713 : ℕ × List Task := (2713, [(282,25)])

theorem tilt2713_accepted : groupCheck tilt2713 = true := by
  decide +kernel

def tilt2714 : ℕ × List Task := (2714, [(283,25), (284,25), (285,25), (287,25), (308,25)])

theorem tilt2714_accepted : groupCheck tilt2714 = true := by
  decide +kernel

def tilt2715 : ℕ × List Task := (2715, [(309,25), (321,25)])

theorem tilt2715_accepted : groupCheck tilt2715 = true := by
  decide +kernel

def tilt2717 : ℕ × List Task := (2717, [(289,24)])

theorem tilt2717_accepted : groupCheck tilt2717 = true := by
  decide +kernel

def tilt2718 : ℕ × List Task := (2718, [(288,24), (290,24), (291,24), (293,24), (310,25), (322,25)])

theorem tilt2718_accepted : groupCheck tilt2718 = true := by
  decide +kernel

def tilt2721 : ℕ × List Task := (2721, [(323,25)])

theorem tilt2721_accepted : groupCheck tilt2721 = true := by
  decide +kernel

def tilt2723 : ℕ × List Task := (2723, [(295,24)])

theorem tilt2723_accepted : groupCheck tilt2723 = true := by
  decide +kernel

def tilt2724 : ℕ × List Task := (2724, [(299,24)])

theorem tilt2724_accepted : groupCheck tilt2724 = true := by
  decide +kernel

def tilt2725 : ℕ × List Task := (2725, [(324,25)])

theorem tilt2725_accepted : groupCheck tilt2725 = true := by
  decide +kernel

def tilt2726 : ℕ × List Task := (2726, [(296,24)])

theorem tilt2726_accepted : groupCheck tilt2726 = true := by
  decide +kernel

def tilt2727 : ℕ × List Task := (2727, [(302,24)])

theorem tilt2727_accepted : groupCheck tilt2727 = true := by
  decide +kernel

def tilt2728 : ℕ × List Task := (2728, [(325,25)])

theorem tilt2728_accepted : groupCheck tilt2728 = true := by
  decide +kernel

def tilt2729 : ℕ × List Task := (2729, [(304,24)])

theorem tilt2729_accepted : groupCheck tilt2729 = true := by
  decide +kernel

def tilt2732 : ℕ × List Task := (2732, [(326,25)])

theorem tilt2732_accepted : groupCheck tilt2732 = true := by
  decide +kernel

def tilt2735 : ℕ × List Task := (2735, [(311,24), (313,24), (327,25)])

theorem tilt2735_accepted : groupCheck tilt2735 = true := by
  decide +kernel

def tilt2737 : ℕ × List Task := (2737, [(256,24)])

theorem tilt2737_accepted : groupCheck tilt2737 = true := by
  decide +kernel

def tilt2738 : ℕ × List Task := (2738, [(328,26)])

theorem tilt2738_accepted : groupCheck tilt2738 = true := by
  decide +kernel

def tilt2739 : ℕ × List Task := (2739, [(257,24)])

theorem tilt2739_accepted : groupCheck tilt2739 = true := by
  decide +kernel

def tilt2740 : ℕ × List Task := (2740, [(259,24)])

theorem tilt2740_accepted : groupCheck tilt2740 = true := by
  decide +kernel

def tilt2741 : ℕ × List Task := (2741, [(258,24), (261,24)])

theorem tilt2741_accepted : groupCheck tilt2741 = true := by
  decide +kernel

def tilt2742 : ℕ × List Task := (2742, [(260,24), (262,24), (329,25)])

theorem tilt2742_accepted : groupCheck tilt2742 = true := by
  decide +kernel

def tilt2744 : ℕ × List Task := (2744, [(292,24)])

theorem tilt2744_accepted : groupCheck tilt2744 = true := by
  decide +kernel

def tilt2745 : ℕ × List Task := (2745, [(264,24), (330,25)])

theorem tilt2745_accepted : groupCheck tilt2745 = true := by
  decide +kernel

def tilt2746 : ℕ × List Task := (2746, [(263,24), (265,24), (318,24)])

theorem tilt2746_accepted : groupCheck tilt2746 = true := by
  decide +kernel

def tilt2747 : ℕ × List Task := (2747, [(266,24), (294,24), (297,24)])

theorem tilt2747_accepted : groupCheck tilt2747 = true := by
  decide +kernel

def tilt2748 : ℕ × List Task := (2748, [(267,24), (268,24), (331,24)])

theorem tilt2748_accepted : groupCheck tilt2748 = true := by
  decide +kernel

def block03 : List (ℕ × List Task) := [tilt2698, tilt2699, tilt2700, tilt2702, tilt2703, tilt2704, tilt2705, tilt2706, tilt2707, tilt2708, tilt2709, tilt2710, tilt2711, tilt2712, tilt2713, tilt2714, tilt2715, tilt2717, tilt2718, tilt2721, tilt2723, tilt2724, tilt2725, tilt2726, tilt2727, tilt2728, tilt2729, tilt2732, tilt2735, tilt2737, tilt2738, tilt2739, tilt2740, tilt2741, tilt2742, tilt2744, tilt2745, tilt2746, tilt2747, tilt2748]

theorem block03_accepted : block03.all groupCheck = true := by
  simp only [block03, List.all_cons, List.all_nil, tilt2698_accepted, tilt2699_accepted, tilt2700_accepted, tilt2702_accepted, tilt2703_accepted, tilt2704_accepted, tilt2705_accepted, tilt2706_accepted, tilt2707_accepted, tilt2708_accepted, tilt2709_accepted, tilt2710_accepted, tilt2711_accepted, tilt2712_accepted, tilt2713_accepted, tilt2714_accepted, tilt2715_accepted, tilt2717_accepted, tilt2718_accepted, tilt2721_accepted, tilt2723_accepted, tilt2724_accepted, tilt2725_accepted, tilt2726_accepted, tilt2727_accepted, tilt2728_accepted, tilt2729_accepted, tilt2732_accepted, tilt2735_accepted, tilt2737_accepted, tilt2738_accepted, tilt2739_accepted, tilt2740_accepted, tilt2741_accepted, tilt2742_accepted, tilt2744_accepted, tilt2745_accepted, tilt2746_accepted, tilt2747_accepted, tilt2748_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
