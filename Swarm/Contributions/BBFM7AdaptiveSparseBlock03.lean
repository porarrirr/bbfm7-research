import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2661 : Group := (2661, [(275,26), (277,26)])

theorem g2661_ok : groupCheck g2661.1 g2661.2 = true := by decide +kernel

def g2662 : Group := (2662, [(276,26), (278,26)])

theorem g2662_ok : groupCheck g2662.1 g2662.2 = true := by decide +kernel

def g2663 : Group := (2663, [(279,26), (280,26)])

theorem g2663_ok : groupCheck g2663.1 g2663.2 = true := by decide +kernel

def g2664 : Group := (2664, [(281,26), (307,26)])

theorem g2664_ok : groupCheck g2664.1 g2664.2 = true := by decide +kernel

def g2666 : Group := (2666, [(286,26)])

theorem g2666_ok : groupCheck g2666.1 g2666.2 = true := by decide +kernel

def g2667 : Group := (2667, [(282,26)])

theorem g2667_ok : groupCheck g2667.1 g2667.2 = true := by decide +kernel

def g2668 : Group := (2668, [(285,26), (287,26), (308,26)])

theorem g2668_ok : groupCheck g2668.1 g2668.2 = true := by decide +kernel

def g2669 : Group := (2669, [(283,26), (284,26)])

theorem g2669_ok : groupCheck g2669.1 g2669.2 = true := by decide +kernel

def g2671 : Group := (2671, [(309,26)])

theorem g2671_ok : groupCheck g2671.1 g2671.2 = true := by decide +kernel

def g2672 : Group := (2672, [(288,25), (289,25), (290,25), (291,25)])

theorem g2672_ok : groupCheck g2672.1 g2672.2 = true := by decide +kernel

def g2673 : Group := (2673, [(293,25)])

theorem g2673_ok : groupCheck g2673.1 g2673.2 = true := by decide +kernel

def g2675 : Group := (2675, [(310,26)])

theorem g2675_ok : groupCheck g2675.1 g2675.2 = true := by decide +kernel

def g2677 : Group := (2677, [(295,25)])

theorem g2677_ok : groupCheck g2677.1 g2677.2 = true := by decide +kernel

def g2679 : Group := (2679, [(299,25), (311,25)])

theorem g2679_ok : groupCheck g2679.1 g2679.2 = true := by decide +kernel

def g2680 : Group := (2680, [(296,25)])

theorem g2680_ok : groupCheck g2680.1 g2680.2 = true := by decide +kernel

def g2682 : Group := (2682, [(312,25)])

theorem g2682_ok : groupCheck g2682.1 g2682.2 = true := by decide +kernel

def g2686 : Group := (2686, [(302,25), (313,25)])

theorem g2686_ok : groupCheck g2686.1 g2686.2 = true := by decide +kernel

def g2688 : Group := (2688, [(256,25)])

theorem g2688_ok : groupCheck g2688.1 g2688.2 = true := by decide +kernel

def g2690 : Group := (2690, [(257,25), (314,25)])

theorem g2690_ok : groupCheck g2690.1 g2690.2 = true := by decide +kernel

def g2691 : Group := (2691, [(259,25)])

theorem g2691_ok : groupCheck g2691.1 g2691.2 = true := by decide +kernel

def g2692 : Group := (2692, [(258,25), (261,25)])

theorem g2692_ok : groupCheck g2692.1 g2692.2 = true := by decide +kernel

def g2693 : Group := (2693, [(260,25), (262,25), (315,25)])

theorem g2693_ok : groupCheck g2693.1 g2693.2 = true := by decide +kernel

def g2696 : Group := (2696, [(264,25)])

theorem g2696_ok : groupCheck g2696.1 g2696.2 = true := by decide +kernel

def g2697 : Group := (2697, [(263,25), (265,25), (292,25), (316,25)])

theorem g2697_ok : groupCheck g2697.1 g2697.2 = true := by decide +kernel

def g2698 : Group := (2698, [(266,25)])

theorem g2698_ok : groupCheck g2698.1 g2698.2 = true := by decide +kernel

def g2699 : Group := (2699, [(267,25), (268,25)])

theorem g2699_ok : groupCheck g2699.1 g2699.2 = true := by decide +kernel

def g2700 : Group := (2700, [(294,25), (297,25), (317,25)])

theorem g2700_ok : groupCheck g2700.1 g2700.2 = true := by decide +kernel

def g2702 : Group := (2702, [(269,25), (298,25)])

theorem g2702_ok : groupCheck g2702.1 g2702.2 = true := by decide +kernel

def g2703 : Group := (2703, [(270,25), (271,25), (272,25), (273,25)])

theorem g2703_ok : groupCheck g2703.1 g2703.2 = true := by decide +kernel

def g2704 : Group := (2704, [(300,25), (318,25)])

theorem g2704_ok : groupCheck g2704.1 g2704.2 = true := by decide +kernel

def g2705 : Group := (2705, [(274,25)])

theorem g2705_ok : groupCheck g2705.1 g2705.2 = true := by decide +kernel

def g2706 : Group := (2706, [(275,25), (301,25)])

theorem g2706_ok : groupCheck g2706.1 g2706.2 = true := by decide +kernel

def groups03 : List Group := [g2661, g2662, g2663, g2664, g2666, g2667, g2668, g2669, g2671, g2672, g2673, g2675, g2677, g2679, g2680, g2682, g2686, g2688, g2690, g2691, g2692, g2693, g2696, g2697, g2698, g2699, g2700, g2702, g2703, g2704, g2705, g2706]

theorem groups03_ok : groups03.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups03, List.all_cons, List.all_nil, Bool.true_and,
    g2661_ok, g2662_ok, g2663_ok, g2664_ok, g2666_ok, g2667_ok, g2668_ok, g2669_ok, g2671_ok, g2672_ok, g2673_ok, g2675_ok, g2677_ok, g2679_ok, g2680_ok, g2682_ok, g2686_ok, g2688_ok, g2690_ok, g2691_ok, g2692_ok, g2693_ok, g2696_ok, g2697_ok, g2698_ok, g2699_ok, g2700_ok, g2702_ok, g2703_ok, g2704_ok, g2705_ok, g2706_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
