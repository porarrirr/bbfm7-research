import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2707 : Group := (2707, [(277,25), (305,25), (306,25)])

theorem g2707_ok : groupCheck g2707.1 g2707.2 = true := by decide +kernel

def g2708 : Group := (2708, [(276,25), (278,25), (280,25), (303,25), (319,25)])

theorem g2708_ok : groupCheck g2708.1 g2708.2 = true := by decide +kernel

def g2709 : Group := (2709, [(279,25)])

theorem g2709_ok : groupCheck g2709.1 g2709.2 = true := by decide +kernel

def g2710 : Group := (2710, [(281,25)])

theorem g2710_ok : groupCheck g2710.1 g2710.2 = true := by decide +kernel

def g2711 : Group := (2711, [(320,25)])

theorem g2711_ok : groupCheck g2711.1 g2711.2 = true := by decide +kernel

def g2712 : Group := (2712, [(286,25), (307,25)])

theorem g2712_ok : groupCheck g2712.1 g2712.2 = true := by decide +kernel

def g2713 : Group := (2713, [(282,25)])

theorem g2713_ok : groupCheck g2713.1 g2713.2 = true := by decide +kernel

def g2714 : Group := (2714, [(283,25), (284,25), (285,25), (287,25), (308,25)])

theorem g2714_ok : groupCheck g2714.1 g2714.2 = true := by decide +kernel

def g2715 : Group := (2715, [(309,25), (321,25)])

theorem g2715_ok : groupCheck g2715.1 g2715.2 = true := by decide +kernel

def g2717 : Group := (2717, [(289,24)])

theorem g2717_ok : groupCheck g2717.1 g2717.2 = true := by decide +kernel

def g2718 : Group := (2718, [(288,24), (290,24), (291,24), (293,24), (310,25), (322,25)])

theorem g2718_ok : groupCheck g2718.1 g2718.2 = true := by decide +kernel

def g2721 : Group := (2721, [(323,25)])

theorem g2721_ok : groupCheck g2721.1 g2721.2 = true := by decide +kernel

def g2723 : Group := (2723, [(295,24)])

theorem g2723_ok : groupCheck g2723.1 g2723.2 = true := by decide +kernel

def g2724 : Group := (2724, [(299,24)])

theorem g2724_ok : groupCheck g2724.1 g2724.2 = true := by decide +kernel

def g2725 : Group := (2725, [(324,25)])

theorem g2725_ok : groupCheck g2725.1 g2725.2 = true := by decide +kernel

def g2726 : Group := (2726, [(296,24)])

theorem g2726_ok : groupCheck g2726.1 g2726.2 = true := by decide +kernel

def g2727 : Group := (2727, [(302,24)])

theorem g2727_ok : groupCheck g2727.1 g2727.2 = true := by decide +kernel

def g2728 : Group := (2728, [(325,25)])

theorem g2728_ok : groupCheck g2728.1 g2728.2 = true := by decide +kernel

def g2729 : Group := (2729, [(304,24)])

theorem g2729_ok : groupCheck g2729.1 g2729.2 = true := by decide +kernel

def g2732 : Group := (2732, [(326,25)])

theorem g2732_ok : groupCheck g2732.1 g2732.2 = true := by decide +kernel

def g2735 : Group := (2735, [(311,24), (313,24), (327,25)])

theorem g2735_ok : groupCheck g2735.1 g2735.2 = true := by decide +kernel

def g2737 : Group := (2737, [(256,24)])

theorem g2737_ok : groupCheck g2737.1 g2737.2 = true := by decide +kernel

def g2738 : Group := (2738, [(328,26)])

theorem g2738_ok : groupCheck g2738.1 g2738.2 = true := by decide +kernel

def g2739 : Group := (2739, [(257,24)])

theorem g2739_ok : groupCheck g2739.1 g2739.2 = true := by decide +kernel

def g2740 : Group := (2740, [(259,24)])

theorem g2740_ok : groupCheck g2740.1 g2740.2 = true := by decide +kernel

def g2741 : Group := (2741, [(258,24), (261,24)])

theorem g2741_ok : groupCheck g2741.1 g2741.2 = true := by decide +kernel

def g2742 : Group := (2742, [(260,24), (262,24), (329,25)])

theorem g2742_ok : groupCheck g2742.1 g2742.2 = true := by decide +kernel

def g2744 : Group := (2744, [(292,24)])

theorem g2744_ok : groupCheck g2744.1 g2744.2 = true := by decide +kernel

def g2745 : Group := (2745, [(264,24), (330,25)])

theorem g2745_ok : groupCheck g2745.1 g2745.2 = true := by decide +kernel

def g2746 : Group := (2746, [(263,24), (265,24), (318,24)])

theorem g2746_ok : groupCheck g2746.1 g2746.2 = true := by decide +kernel

def g2747 : Group := (2747, [(266,24), (294,24), (297,24)])

theorem g2747_ok : groupCheck g2747.1 g2747.2 = true := by decide +kernel

def g2748 : Group := (2748, [(267,24), (268,24), (331,24)])

theorem g2748_ok : groupCheck g2748.1 g2748.2 = true := by decide +kernel

def groups04 : List Group := [g2707, g2708, g2709, g2710, g2711, g2712, g2713, g2714, g2715, g2717, g2718, g2721, g2723, g2724, g2725, g2726, g2727, g2728, g2729, g2732, g2735, g2737, g2738, g2739, g2740, g2741, g2742, g2744, g2745, g2746, g2747, g2748]

theorem groups04_ok : groups04.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups04, List.all_cons, List.all_nil, Bool.true_and,
    g2707_ok, g2708_ok, g2709_ok, g2710_ok, g2711_ok, g2712_ok, g2713_ok, g2714_ok, g2715_ok, g2717_ok, g2718_ok, g2721_ok, g2723_ok, g2724_ok, g2725_ok, g2726_ok, g2727_ok, g2728_ok, g2729_ok, g2732_ok, g2735_ok, g2737_ok, g2738_ok, g2739_ok, g2740_ok, g2741_ok, g2742_ok, g2744_ok, g2745_ok, g2746_ok, g2747_ok, g2748_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
