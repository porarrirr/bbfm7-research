import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 04, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt2749 : ℕ × List Task := (2749, [(298,24), (319,24)])

theorem tilt2749_accepted : groupCheck tilt2749 = true := by
  decide +kernel

def tilt2751 : ℕ × List Task := (2751, [(269,24), (300,24)])

theorem tilt2751_accepted : groupCheck tilt2751 = true := by
  decide +kernel

def tilt2752 : ℕ × List Task := (2752, [(270,24), (271,24), (272,24), (273,24), (332,25)])

theorem tilt2752_accepted : groupCheck tilt2752 = true := by
  decide +kernel

def tilt2753 : ℕ × List Task := (2753, [(301,24)])

theorem tilt2753_accepted : groupCheck tilt2753 = true := by
  decide +kernel

def tilt2754 : ℕ × List Task := (2754, [(274,24), (305,24), (306,24)])

theorem tilt2754_accepted : groupCheck tilt2754 = true := by
  decide +kernel

def tilt2755 : ℕ × List Task := (2755, [(275,24), (303,24), (333,24)])

theorem tilt2755_accepted : groupCheck tilt2755 = true := by
  decide +kernel

def tilt2756 : ℕ × List Task := (2756, [(277,24)])

theorem tilt2756_accepted : groupCheck tilt2756 = true := by
  decide +kernel

def tilt2757 : ℕ × List Task := (2757, [(276,24), (278,24), (280,24)])

theorem tilt2757_accepted : groupCheck tilt2757 = true := by
  decide +kernel

def tilt2758 : ℕ × List Task := (2758, [(279,24), (309,24), (334,24)])

theorem tilt2758_accepted : groupCheck tilt2758 = true := by
  decide +kernel

def tilt2759 : ℕ × List Task := (2759, [(281,24), (307,24), (314,24)])

theorem tilt2759_accepted : groupCheck tilt2759 = true := by
  decide +kernel

def tilt2760 : ℕ × List Task := (2760, [(308,24), (310,24)])

theorem tilt2760_accepted : groupCheck tilt2760 = true := by
  decide +kernel

def tilt2761 : ℕ × List Task := (2761, [(286,24), (312,24)])

theorem tilt2761_accepted : groupCheck tilt2761 = true := by
  decide +kernel

def tilt2762 : ℕ × List Task := (2762, [(282,24), (335,24)])

theorem tilt2762_accepted : groupCheck tilt2762 = true := by
  decide +kernel

def tilt2763 : ℕ × List Task := (2763, [(283,24), (284,24), (285,24), (287,24)])

theorem tilt2763_accepted : groupCheck tilt2763 = true := by
  decide +kernel

def tilt2764 : ℕ × List Task := (2764, [(315,24), (316,24), (317,24)])

theorem tilt2764_accepted : groupCheck tilt2764 = true := by
  decide +kernel

def tilt2765 : ℕ × List Task := (2765, [(336,25)])

theorem tilt2765_accepted : groupCheck tilt2765 = true := by
  decide +kernel

def tilt2766 : ℕ × List Task := (2766, [(289,23)])

theorem tilt2766_accepted : groupCheck tilt2766 = true := by
  decide +kernel

def tilt2767 : ℕ × List Task := (2767, [(288,23), (290,23), (291,23), (293,23), (320,24)])

theorem tilt2767_accepted : groupCheck tilt2767 = true := by
  decide +kernel

def tilt2768 : ℕ × List Task := (2768, [(321,24), (337,25)])

theorem tilt2768_accepted : groupCheck tilt2768 = true := by
  decide +kernel

def tilt2769 : ℕ × List Task := (2769, [(322,24)])

theorem tilt2769_accepted : groupCheck tilt2769 = true := by
  decide +kernel

def tilt2770 : ℕ × List Task := (2770, [(323,24)])

theorem tilt2770_accepted : groupCheck tilt2770 = true := by
  decide +kernel

def tilt2771 : ℕ × List Task := (2771, [(338,25)])

theorem tilt2771_accepted : groupCheck tilt2771 = true := by
  decide +kernel

def tilt2772 : ℕ × List Task := (2772, [(295,23)])

theorem tilt2772_accepted : groupCheck tilt2772 = true := by
  decide +kernel

def tilt2773 : ℕ × List Task := (2773, [(299,23), (324,24)])

theorem tilt2773_accepted : groupCheck tilt2773 = true := by
  decide +kernel

def tilt2774 : ℕ × List Task := (2774, [(325,24), (339,24)])

theorem tilt2774_accepted : groupCheck tilt2774 = true := by
  decide +kernel

def tilt2775 : ℕ × List Task := (2775, [(296,23)])

theorem tilt2775_accepted : groupCheck tilt2775 = true := by
  decide +kernel

def tilt2776 : ℕ × List Task := (2776, [(302,23), (326,24)])

theorem tilt2776_accepted : groupCheck tilt2776 = true := by
  decide +kernel

def tilt2778 : ℕ × List Task := (2778, [(304,23), (340,25)])

theorem tilt2778_accepted : groupCheck tilt2778 = true := by
  decide +kernel

def tilt2779 : ℕ × List Task := (2779, [(327,24), (328,25)])

theorem tilt2779_accepted : groupCheck tilt2779 = true := by
  decide +kernel

def tilt2781 : ℕ × List Task := (2781, [(341,24)])

theorem tilt2781_accepted : groupCheck tilt2781 = true := by
  decide +kernel

def tilt2783 : ℕ × List Task := (2783, [(329,24)])

theorem tilt2783_accepted : groupCheck tilt2783 = true := by
  decide +kernel

def tilt2784 : ℕ × List Task := (2784, [(311,23), (313,23), (342,24)])

theorem tilt2784_accepted : groupCheck tilt2784 = true := by
  decide +kernel

def tilt2786 : ℕ × List Task := (2786, [(330,24)])

theorem tilt2786_accepted : groupCheck tilt2786 = true := by
  decide +kernel

def tilt2787 : ℕ × List Task := (2787, [(343,24)])

theorem tilt2787_accepted : groupCheck tilt2787 = true := by
  decide +kernel

def tilt2788 : ℕ × List Task := (2788, [(318,23)])

theorem tilt2788_accepted : groupCheck tilt2788 = true := by
  decide +kernel

def tilt2789 : ℕ × List Task := (2789, [(319,23)])

theorem tilt2789_accepted : groupCheck tilt2789 = true := by
  decide +kernel

def tilt2790 : ℕ × List Task := (2790, [(256,23), (344,25)])

theorem tilt2790_accepted : groupCheck tilt2790 = true := by
  decide +kernel

def tilt2792 : ℕ × List Task := (2792, [(257,23)])

theorem tilt2792_accepted : groupCheck tilt2792 = true := by
  decide +kernel

def tilt2793 : ℕ × List Task := (2793, [(259,23), (345,24)])

theorem tilt2793_accepted : groupCheck tilt2793 = true := by
  decide +kernel

def tilt2794 : ℕ × List Task := (2794, [(258,23), (261,23)])

theorem tilt2794_accepted : groupCheck tilt2794 = true := by
  decide +kernel

def block04 : List (ℕ × List Task) := [tilt2749, tilt2751, tilt2752, tilt2753, tilt2754, tilt2755, tilt2756, tilt2757, tilt2758, tilt2759, tilt2760, tilt2761, tilt2762, tilt2763, tilt2764, tilt2765, tilt2766, tilt2767, tilt2768, tilt2769, tilt2770, tilt2771, tilt2772, tilt2773, tilt2774, tilt2775, tilt2776, tilt2778, tilt2779, tilt2781, tilt2783, tilt2784, tilt2786, tilt2787, tilt2788, tilt2789, tilt2790, tilt2792, tilt2793, tilt2794]

theorem block04_accepted : block04.all groupCheck = true := by
  simp only [block04, List.all_cons, List.all_nil, tilt2749_accepted, tilt2751_accepted, tilt2752_accepted, tilt2753_accepted, tilt2754_accepted, tilt2755_accepted, tilt2756_accepted, tilt2757_accepted, tilt2758_accepted, tilt2759_accepted, tilt2760_accepted, tilt2761_accepted, tilt2762_accepted, tilt2763_accepted, tilt2764_accepted, tilt2765_accepted, tilt2766_accepted, tilt2767_accepted, tilt2768_accepted, tilt2769_accepted, tilt2770_accepted, tilt2771_accepted, tilt2772_accepted, tilt2773_accepted, tilt2774_accepted, tilt2775_accepted, tilt2776_accepted, tilt2778_accepted, tilt2779_accepted, tilt2781_accepted, tilt2783_accepted, tilt2784_accepted, tilt2786_accepted, tilt2787_accepted, tilt2788_accepted, tilt2789_accepted, tilt2790_accepted, tilt2792_accepted, tilt2793_accepted, tilt2794_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
