import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2786 : Group := (2786, [(330,24)])

theorem g2786_ok : groupCheck g2786.1 g2786.2 = true := by decide +kernel

def g2787 : Group := (2787, [(343,24)])

theorem g2787_ok : groupCheck g2787.1 g2787.2 = true := by decide +kernel

def g2788 : Group := (2788, [(318,23)])

theorem g2788_ok : groupCheck g2788.1 g2788.2 = true := by decide +kernel

def g2789 : Group := (2789, [(319,23)])

theorem g2789_ok : groupCheck g2789.1 g2789.2 = true := by decide +kernel

def g2790 : Group := (2790, [(256,23), (344,25)])

theorem g2790_ok : groupCheck g2790.1 g2790.2 = true := by decide +kernel

def g2792 : Group := (2792, [(257,23)])

theorem g2792_ok : groupCheck g2792.1 g2792.2 = true := by decide +kernel

def g2793 : Group := (2793, [(259,23), (345,24)])

theorem g2793_ok : groupCheck g2793.1 g2793.2 = true := by decide +kernel

def g2794 : Group := (2794, [(258,23), (261,23)])

theorem g2794_ok : groupCheck g2794.1 g2794.2 = true := by decide +kernel

def g2795 : Group := (2795, [(260,23), (262,23), (292,23)])

theorem g2795_ok : groupCheck g2795.1 g2795.2 = true := by decide +kernel

def g2796 : Group := (2796, [(346,24)])

theorem g2796_ok : groupCheck g2796.1 g2796.2 = true := by decide +kernel

def g2797 : Group := (2797, [(297,23)])

theorem g2797_ok : groupCheck g2797.1 g2797.2 = true := by decide +kernel

def g2798 : Group := (2798, [(264,23), (294,23)])

theorem g2798_ok : groupCheck g2798.1 g2798.2 = true := by decide +kernel

def g2799 : Group := (2799, [(263,23), (265,23), (347,24)])

theorem g2799_ok : groupCheck g2799.1 g2799.2 = true := by decide +kernel

def g2800 : Group := (2800, [(266,23), (298,23)])

theorem g2800_ok : groupCheck g2800.1 g2800.2 = true := by decide +kernel

def g2801 : Group := (2801, [(267,23), (268,23), (300,23)])

theorem g2801_ok : groupCheck g2801.1 g2801.2 = true := by decide +kernel

def g2803 : Group := (2803, [(301,23), (348,24)])

theorem g2803_ok : groupCheck g2803.1 g2803.2 = true := by decide +kernel

def g2804 : Group := (2804, [(269,23), (305,23)])

theorem g2804_ok : groupCheck g2804.1 g2804.2 = true := by decide +kernel

def g2805 : Group := (2805, [(270,23), (271,23), (272,23), (273,23), (303,23), (306,23)])

theorem g2805_ok : groupCheck g2805.1 g2805.2 = true := by decide +kernel

def g2806 : Group := (2806, [(349,24)])

theorem g2806_ok : groupCheck g2806.1 g2806.2 = true := by decide +kernel

def g2807 : Group := (2807, [(274,23)])

theorem g2807_ok : groupCheck g2807.1 g2807.2 = true := by decide +kernel

def g2808 : Group := (2808, [(275,23), (309,23)])

theorem g2808_ok : groupCheck g2808.1 g2808.2 = true := by decide +kernel

def g2809 : Group := (2809, [(276,23), (277,23), (278,23), (307,23), (314,23), (350,24)])

theorem g2809_ok : groupCheck g2809.1 g2809.2 = true := by decide +kernel

def g2810 : Group := (2810, [(280,23), (308,23), (310,23)])

theorem g2810_ok : groupCheck g2810.1 g2810.2 = true := by decide +kernel

def g2811 : Group := (2811, [(279,23), (312,23)])

theorem g2811_ok : groupCheck g2811.1 g2811.2 = true := by decide +kernel

def g2812 : Group := (2812, [(281,23), (351,24)])

theorem g2812_ok : groupCheck g2812.1 g2812.2 = true := by decide +kernel

def g2814 : Group := (2814, [(286,23), (315,23), (316,23), (317,23)])

theorem g2814_ok : groupCheck g2814.1 g2814.2 = true := by decide +kernel

def g2815 : Group := (2815, [(282,23), (283,23), (284,23), (285,23), (352,24)])

theorem g2815_ok : groupCheck g2815.1 g2815.2 = true := by decide +kernel

def g2816 : Group := (2816, [(287,23)])

theorem g2816_ok : groupCheck g2816.1 g2816.2 = true := by decide +kernel

def g2817 : Group := (2817, [(320,23)])

theorem g2817_ok : groupCheck g2817.1 g2817.2 = true := by decide +kernel

def g2818 : Group := (2818, [(321,23), (353,24)])

theorem g2818_ok : groupCheck g2818.1 g2818.2 = true := by decide +kernel

def g2819 : Group := (2819, [(288,22), (289,22), (290,22), (291,22), (293,22), (322,23), (323,23), (328,24)])

theorem g2819_ok : groupCheck g2819.1 g2819.2 = true := by decide +kernel

def g2820 : Group := (2820, [(325,23), (326,23)])

theorem g2820_ok : groupCheck g2820.1 g2820.2 = true := by decide +kernel

def groups06 : List Group := [g2786, g2787, g2788, g2789, g2790, g2792, g2793, g2794, g2795, g2796, g2797, g2798, g2799, g2800, g2801, g2803, g2804, g2805, g2806, g2807, g2808, g2809, g2810, g2811, g2812, g2814, g2815, g2816, g2817, g2818, g2819, g2820]

theorem groups06_ok : groups06.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups06, List.all_cons, List.all_nil, Bool.true_and,
    g2786_ok, g2787_ok, g2788_ok, g2789_ok, g2790_ok, g2792_ok, g2793_ok, g2794_ok, g2795_ok, g2796_ok, g2797_ok, g2798_ok, g2799_ok, g2800_ok, g2801_ok, g2803_ok, g2804_ok, g2805_ok, g2806_ok, g2807_ok, g2808_ok, g2809_ok, g2810_ok, g2811_ok, g2812_ok, g2814_ok, g2815_ok, g2816_ok, g2817_ok, g2818_ok, g2819_ok, g2820_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
