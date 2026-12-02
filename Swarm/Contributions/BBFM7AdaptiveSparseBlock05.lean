import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2749 : Group := (2749, [(298,24), (319,24)])

theorem g2749_ok : groupCheck g2749.1 g2749.2 = true := by decide +kernel

def g2751 : Group := (2751, [(269,24), (300,24)])

theorem g2751_ok : groupCheck g2751.1 g2751.2 = true := by decide +kernel

def g2752 : Group := (2752, [(270,24), (271,24), (272,24), (273,24), (332,25)])

theorem g2752_ok : groupCheck g2752.1 g2752.2 = true := by decide +kernel

def g2753 : Group := (2753, [(301,24)])

theorem g2753_ok : groupCheck g2753.1 g2753.2 = true := by decide +kernel

def g2754 : Group := (2754, [(274,24), (305,24), (306,24)])

theorem g2754_ok : groupCheck g2754.1 g2754.2 = true := by decide +kernel

def g2755 : Group := (2755, [(275,24), (303,24), (333,24)])

theorem g2755_ok : groupCheck g2755.1 g2755.2 = true := by decide +kernel

def g2756 : Group := (2756, [(277,24)])

theorem g2756_ok : groupCheck g2756.1 g2756.2 = true := by decide +kernel

def g2757 : Group := (2757, [(276,24), (278,24), (280,24)])

theorem g2757_ok : groupCheck g2757.1 g2757.2 = true := by decide +kernel

def g2758 : Group := (2758, [(279,24), (309,24), (334,24)])

theorem g2758_ok : groupCheck g2758.1 g2758.2 = true := by decide +kernel

def g2759 : Group := (2759, [(281,24), (307,24), (314,24)])

theorem g2759_ok : groupCheck g2759.1 g2759.2 = true := by decide +kernel

def g2760 : Group := (2760, [(308,24), (310,24)])

theorem g2760_ok : groupCheck g2760.1 g2760.2 = true := by decide +kernel

def g2761 : Group := (2761, [(286,24), (312,24)])

theorem g2761_ok : groupCheck g2761.1 g2761.2 = true := by decide +kernel

def g2762 : Group := (2762, [(282,24), (335,24)])

theorem g2762_ok : groupCheck g2762.1 g2762.2 = true := by decide +kernel

def g2763 : Group := (2763, [(283,24), (284,24), (285,24), (287,24)])

theorem g2763_ok : groupCheck g2763.1 g2763.2 = true := by decide +kernel

def g2764 : Group := (2764, [(315,24), (316,24), (317,24)])

theorem g2764_ok : groupCheck g2764.1 g2764.2 = true := by decide +kernel

def g2765 : Group := (2765, [(336,25)])

theorem g2765_ok : groupCheck g2765.1 g2765.2 = true := by decide +kernel

def g2766 : Group := (2766, [(289,23)])

theorem g2766_ok : groupCheck g2766.1 g2766.2 = true := by decide +kernel

def g2767 : Group := (2767, [(288,23), (290,23), (291,23), (293,23), (320,24)])

theorem g2767_ok : groupCheck g2767.1 g2767.2 = true := by decide +kernel

def g2768 : Group := (2768, [(321,24), (337,25)])

theorem g2768_ok : groupCheck g2768.1 g2768.2 = true := by decide +kernel

def g2769 : Group := (2769, [(322,24)])

theorem g2769_ok : groupCheck g2769.1 g2769.2 = true := by decide +kernel

def g2770 : Group := (2770, [(323,24)])

theorem g2770_ok : groupCheck g2770.1 g2770.2 = true := by decide +kernel

def g2771 : Group := (2771, [(338,25)])

theorem g2771_ok : groupCheck g2771.1 g2771.2 = true := by decide +kernel

def g2772 : Group := (2772, [(295,23)])

theorem g2772_ok : groupCheck g2772.1 g2772.2 = true := by decide +kernel

def g2773 : Group := (2773, [(299,23), (324,24)])

theorem g2773_ok : groupCheck g2773.1 g2773.2 = true := by decide +kernel

def g2774 : Group := (2774, [(325,24), (339,24)])

theorem g2774_ok : groupCheck g2774.1 g2774.2 = true := by decide +kernel

def g2775 : Group := (2775, [(296,23)])

theorem g2775_ok : groupCheck g2775.1 g2775.2 = true := by decide +kernel

def g2776 : Group := (2776, [(302,23), (326,24)])

theorem g2776_ok : groupCheck g2776.1 g2776.2 = true := by decide +kernel

def g2778 : Group := (2778, [(304,23), (340,25)])

theorem g2778_ok : groupCheck g2778.1 g2778.2 = true := by decide +kernel

def g2779 : Group := (2779, [(327,24), (328,25)])

theorem g2779_ok : groupCheck g2779.1 g2779.2 = true := by decide +kernel

def g2781 : Group := (2781, [(341,24)])

theorem g2781_ok : groupCheck g2781.1 g2781.2 = true := by decide +kernel

def g2783 : Group := (2783, [(329,24)])

theorem g2783_ok : groupCheck g2783.1 g2783.2 = true := by decide +kernel

def g2784 : Group := (2784, [(311,23), (313,23), (342,24)])

theorem g2784_ok : groupCheck g2784.1 g2784.2 = true := by decide +kernel

def groups05 : List Group := [g2749, g2751, g2752, g2753, g2754, g2755, g2756, g2757, g2758, g2759, g2760, g2761, g2762, g2763, g2764, g2765, g2766, g2767, g2768, g2769, g2770, g2771, g2772, g2773, g2774, g2775, g2776, g2778, g2779, g2781, g2783, g2784]

theorem groups05_ok : groups05.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups05, List.all_cons, List.all_nil, Bool.true_and,
    g2749_ok, g2751_ok, g2752_ok, g2753_ok, g2754_ok, g2755_ok, g2756_ok, g2757_ok, g2758_ok, g2759_ok, g2760_ok, g2761_ok, g2762_ok, g2763_ok, g2764_ok, g2765_ok, g2766_ok, g2767_ok, g2768_ok, g2769_ok, g2770_ok, g2771_ok, g2772_ok, g2773_ok, g2774_ok, g2775_ok, g2776_ok, g2778_ok, g2779_ok, g2781_ok, g2783_ok, g2784_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
