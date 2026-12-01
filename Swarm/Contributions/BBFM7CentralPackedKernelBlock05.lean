import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 05, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt2795 : ℕ × List Task := (2795, [(260,23), (262,23), (292,23)])

theorem tilt2795_accepted : groupCheck tilt2795 = true := by
  decide +kernel

def tilt2796 : ℕ × List Task := (2796, [(346,24)])

theorem tilt2796_accepted : groupCheck tilt2796 = true := by
  decide +kernel

def tilt2797 : ℕ × List Task := (2797, [(297,23)])

theorem tilt2797_accepted : groupCheck tilt2797 = true := by
  decide +kernel

def tilt2798 : ℕ × List Task := (2798, [(264,23), (294,23)])

theorem tilt2798_accepted : groupCheck tilt2798 = true := by
  decide +kernel

def tilt2799 : ℕ × List Task := (2799, [(263,23), (265,23), (347,24)])

theorem tilt2799_accepted : groupCheck tilt2799 = true := by
  decide +kernel

def tilt2800 : ℕ × List Task := (2800, [(266,23), (298,23)])

theorem tilt2800_accepted : groupCheck tilt2800 = true := by
  decide +kernel

def tilt2801 : ℕ × List Task := (2801, [(267,23), (268,23), (300,23)])

theorem tilt2801_accepted : groupCheck tilt2801 = true := by
  decide +kernel

def tilt2803 : ℕ × List Task := (2803, [(301,23), (348,24)])

theorem tilt2803_accepted : groupCheck tilt2803 = true := by
  decide +kernel

def tilt2804 : ℕ × List Task := (2804, [(269,23), (305,23)])

theorem tilt2804_accepted : groupCheck tilt2804 = true := by
  decide +kernel

def tilt2805 : ℕ × List Task := (2805, [(270,23), (271,23), (272,23), (273,23), (303,23), (306,23)])

theorem tilt2805_accepted : groupCheck tilt2805 = true := by
  decide +kernel

def tilt2806 : ℕ × List Task := (2806, [(349,24)])

theorem tilt2806_accepted : groupCheck tilt2806 = true := by
  decide +kernel

def tilt2807 : ℕ × List Task := (2807, [(274,23)])

theorem tilt2807_accepted : groupCheck tilt2807 = true := by
  decide +kernel

def tilt2808 : ℕ × List Task := (2808, [(275,23), (309,23)])

theorem tilt2808_accepted : groupCheck tilt2808 = true := by
  decide +kernel

def tilt2809 : ℕ × List Task := (2809, [(276,23), (277,23), (278,23), (307,23), (314,23), (350,24)])

theorem tilt2809_accepted : groupCheck tilt2809 = true := by
  decide +kernel

def tilt2810 : ℕ × List Task := (2810, [(280,23), (308,23), (310,23)])

theorem tilt2810_accepted : groupCheck tilt2810 = true := by
  decide +kernel

def tilt2811 : ℕ × List Task := (2811, [(279,23), (312,23)])

theorem tilt2811_accepted : groupCheck tilt2811 = true := by
  decide +kernel

def tilt2812 : ℕ × List Task := (2812, [(281,23), (351,24)])

theorem tilt2812_accepted : groupCheck tilt2812 = true := by
  decide +kernel

def tilt2814 : ℕ × List Task := (2814, [(286,23), (315,23), (316,23), (317,23)])

theorem tilt2814_accepted : groupCheck tilt2814 = true := by
  decide +kernel

def tilt2815 : ℕ × List Task := (2815, [(282,23), (283,23), (284,23), (285,23), (352,24)])

theorem tilt2815_accepted : groupCheck tilt2815 = true := by
  decide +kernel

def tilt2816 : ℕ × List Task := (2816, [(287,23)])

theorem tilt2816_accepted : groupCheck tilt2816 = true := by
  decide +kernel

def tilt2817 : ℕ × List Task := (2817, [(320,23)])

theorem tilt2817_accepted : groupCheck tilt2817 = true := by
  decide +kernel

def tilt2818 : ℕ × List Task := (2818, [(321,23), (353,24)])

theorem tilt2818_accepted : groupCheck tilt2818 = true := by
  decide +kernel

def tilt2819 : ℕ × List Task := (2819, [(288,22), (289,22), (290,22), (291,22), (293,22), (322,23), (323,23), (328,24)])

theorem tilt2819_accepted : groupCheck tilt2819 = true := by
  decide +kernel

def tilt2820 : ℕ × List Task := (2820, [(325,23), (326,23)])

theorem tilt2820_accepted : groupCheck tilt2820 = true := by
  decide +kernel

def tilt2821 : ℕ × List Task := (2821, [(324,23), (332,24), (354,24)])

theorem tilt2821_accepted : groupCheck tilt2821 = true := by
  decide +kernel

def tilt2823 : ℕ × List Task := (2823, [(327,23), (337,24)])

theorem tilt2823_accepted : groupCheck tilt2823 = true := by
  decide +kernel

def tilt2824 : ℕ × List Task := (2824, [(295,22), (329,23), (355,24)])

theorem tilt2824_accepted : groupCheck tilt2824 = true := by
  decide +kernel

def tilt2825 : ℕ × List Task := (2825, [(299,22), (333,23), (336,24), (338,24)])

theorem tilt2825_accepted : groupCheck tilt2825 = true := by
  decide +kernel

def tilt2826 : ℕ × List Task := (2826, [(330,23), (331,23)])

theorem tilt2826_accepted : groupCheck tilt2826 = true := by
  decide +kernel

def tilt2827 : ℕ × List Task := (2827, [(296,22), (356,24)])

theorem tilt2827_accepted : groupCheck tilt2827 = true := by
  decide +kernel

def tilt2828 : ℕ × List Task := (2828, [(302,22), (334,23)])

theorem tilt2828_accepted : groupCheck tilt2828 = true := by
  decide +kernel

def tilt2829 : ℕ × List Task := (2829, [(340,24), (357,24)])

theorem tilt2829_accepted : groupCheck tilt2829 = true := by
  decide +kernel

def tilt2830 : ℕ × List Task := (2830, [(304,22), (335,23)])

theorem tilt2830_accepted : groupCheck tilt2830 = true := by
  decide +kernel

def tilt2831 : ℕ × List Task := (2831, [(339,23)])

theorem tilt2831_accepted : groupCheck tilt2831 = true := by
  decide +kernel

def tilt2832 : ℕ × List Task := (2832, [(358,24)])

theorem tilt2832_accepted : groupCheck tilt2832 = true := by
  decide +kernel

def tilt2835 : ℕ × List Task := (2835, [(341,23), (359,24)])

theorem tilt2835_accepted : groupCheck tilt2835 = true := by
  decide +kernel

def tilt2836 : ℕ × List Task := (2836, [(311,22), (313,22), (342,23)])

theorem tilt2836_accepted : groupCheck tilt2836 = true := by
  decide +kernel

def tilt2837 : ℕ × List Task := (2837, [(344,24)])

theorem tilt2837_accepted : groupCheck tilt2837 = true := by
  decide +kernel

def tilt2838 : ℕ × List Task := (2838, [(343,23), (360,24)])

theorem tilt2838_accepted : groupCheck tilt2838 = true := by
  decide +kernel

def tilt2840 : ℕ × List Task := (2840, [(318,22)])

theorem tilt2840_accepted : groupCheck tilt2840 = true := by
  decide +kernel

def block05 : List (ℕ × List Task) := [tilt2795, tilt2796, tilt2797, tilt2798, tilt2799, tilt2800, tilt2801, tilt2803, tilt2804, tilt2805, tilt2806, tilt2807, tilt2808, tilt2809, tilt2810, tilt2811, tilt2812, tilt2814, tilt2815, tilt2816, tilt2817, tilt2818, tilt2819, tilt2820, tilt2821, tilt2823, tilt2824, tilt2825, tilt2826, tilt2827, tilt2828, tilt2829, tilt2830, tilt2831, tilt2832, tilt2835, tilt2836, tilt2837, tilt2838, tilt2840]

theorem block05_accepted : block05.all groupCheck = true := by
  simp only [block05, List.all_cons, List.all_nil, tilt2795_accepted, tilt2796_accepted, tilt2797_accepted, tilt2798_accepted, tilt2799_accepted, tilt2800_accepted, tilt2801_accepted, tilt2803_accepted, tilt2804_accepted, tilt2805_accepted, tilt2806_accepted, tilt2807_accepted, tilt2808_accepted, tilt2809_accepted, tilt2810_accepted, tilt2811_accepted, tilt2812_accepted, tilt2814_accepted, tilt2815_accepted, tilt2816_accepted, tilt2817_accepted, tilt2818_accepted, tilt2819_accepted, tilt2820_accepted, tilt2821_accepted, tilt2823_accepted, tilt2824_accepted, tilt2825_accepted, tilt2826_accepted, tilt2827_accepted, tilt2828_accepted, tilt2829_accepted, tilt2830_accepted, tilt2831_accepted, tilt2832_accepted, tilt2835_accepted, tilt2836_accepted, tilt2837_accepted, tilt2838_accepted, tilt2840_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
