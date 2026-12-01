import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2821 : Group := (2821, [(324,23), (332,24), (354,24)])

theorem g2821_ok : groupCheck g2821.1 g2821.2 = true := by decide +kernel

def g2823 : Group := (2823, [(327,23), (337,24)])

theorem g2823_ok : groupCheck g2823.1 g2823.2 = true := by decide +kernel

def g2824 : Group := (2824, [(295,22), (329,23), (355,24)])

theorem g2824_ok : groupCheck g2824.1 g2824.2 = true := by decide +kernel

def g2825 : Group := (2825, [(299,22), (333,23), (336,24), (338,24)])

theorem g2825_ok : groupCheck g2825.1 g2825.2 = true := by decide +kernel

def g2826 : Group := (2826, [(330,23), (331,23)])

theorem g2826_ok : groupCheck g2826.1 g2826.2 = true := by decide +kernel

def g2827 : Group := (2827, [(296,22), (356,24)])

theorem g2827_ok : groupCheck g2827.1 g2827.2 = true := by decide +kernel

def g2828 : Group := (2828, [(302,22), (334,23)])

theorem g2828_ok : groupCheck g2828.1 g2828.2 = true := by decide +kernel

def g2829 : Group := (2829, [(340,24), (357,24)])

theorem g2829_ok : groupCheck g2829.1 g2829.2 = true := by decide +kernel

def g2830 : Group := (2830, [(304,22), (335,23)])

theorem g2830_ok : groupCheck g2830.1 g2830.2 = true := by decide +kernel

def g2831 : Group := (2831, [(339,23)])

theorem g2831_ok : groupCheck g2831.1 g2831.2 = true := by decide +kernel

def g2832 : Group := (2832, [(358,24)])

theorem g2832_ok : groupCheck g2832.1 g2832.2 = true := by decide +kernel

def g2835 : Group := (2835, [(341,23), (359,24)])

theorem g2835_ok : groupCheck g2835.1 g2835.2 = true := by decide +kernel

def g2836 : Group := (2836, [(311,22), (313,22), (342,23)])

theorem g2836_ok : groupCheck g2836.1 g2836.2 = true := by decide +kernel

def g2837 : Group := (2837, [(344,24)])

theorem g2837_ok : groupCheck g2837.1 g2837.2 = true := by decide +kernel

def g2838 : Group := (2838, [(343,23), (360,24)])

theorem g2838_ok : groupCheck g2838.1 g2838.2 = true := by decide +kernel

def g2840 : Group := (2840, [(318,22)])

theorem g2840_ok : groupCheck g2840.1 g2840.2 = true := by decide +kernel

def g2841 : Group := (2841, [(319,22), (345,23), (361,24)])

theorem g2841_ok : groupCheck g2841.1 g2841.2 = true := by decide +kernel

def g2843 : Group := (2843, [(346,23)])

theorem g2843_ok : groupCheck g2843.1 g2843.2 = true := by decide +kernel

def g2844 : Group := (2844, [(362,24)])

theorem g2844_ok : groupCheck g2844.1 g2844.2 = true := by decide +kernel

def g2846 : Group := (2846, [(347,23)])

theorem g2846_ok : groupCheck g2846.1 g2846.2 = true := by decide +kernel

def g2847 : Group := (2847, [(363,24)])

theorem g2847_ok : groupCheck g2847.1 g2847.2 = true := by decide +kernel

def g2848 : Group := (2848, [(256,22)])

theorem g2848_ok : groupCheck g2848.1 g2848.2 = true := by decide +kernel

def g2849 : Group := (2849, [(292,22), (348,23)])

theorem g2849_ok : groupCheck g2849.1 g2849.2 = true := by decide +kernel

def g2850 : Group := (2850, [(257,22), (259,22), (349,23), (364,24)])

theorem g2850_ok : groupCheck g2850.1 g2850.2 = true := by decide +kernel

def g2851 : Group := (2851, [(258,22), (261,22), (350,23)])

theorem g2851_ok : groupCheck g2851.1 g2851.2 = true := by decide +kernel

def g2852 : Group := (2852, [(260,22), (262,22), (294,22), (297,22), (365,24)])

theorem g2852_ok : groupCheck g2852.1 g2852.2 = true := by decide +kernel

def g2854 : Group := (2854, [(351,23)])

theorem g2854_ok : groupCheck g2854.1 g2854.2 = true := by decide +kernel

def g2855 : Group := (2855, [(298,22), (300,22), (366,24)])

theorem g2855_ok : groupCheck g2855.1 g2855.2 = true := by decide +kernel

def g2856 : Group := (2856, [(263,22), (264,22), (265,22)])

theorem g2856_ok : groupCheck g2856.1 g2856.2 = true := by decide +kernel

def g2857 : Group := (2857, [(266,22), (301,22)])

theorem g2857_ok : groupCheck g2857.1 g2857.2 = true := by decide +kernel

def g2858 : Group := (2858, [(267,22), (268,22), (367,24)])

theorem g2858_ok : groupCheck g2858.1 g2858.2 = true := by decide +kernel

def g2859 : Group := (2859, [(303,22), (305,22)])

theorem g2859_ok : groupCheck g2859.1 g2859.2 = true := by decide +kernel

def groups07 : List Group := [g2821, g2823, g2824, g2825, g2826, g2827, g2828, g2829, g2830, g2831, g2832, g2835, g2836, g2837, g2838, g2840, g2841, g2843, g2844, g2846, g2847, g2848, g2849, g2850, g2851, g2852, g2854, g2855, g2856, g2857, g2858, g2859]

theorem groups07_ok : groups07.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups07, List.all_cons, List.all_nil, Bool.true_and,
    g2821_ok, g2823_ok, g2824_ok, g2825_ok, g2826_ok, g2827_ok, g2828_ok, g2829_ok, g2830_ok, g2831_ok, g2832_ok, g2835_ok, g2836_ok, g2837_ok, g2838_ok, g2840_ok, g2841_ok, g2843_ok, g2844_ok, g2846_ok, g2847_ok, g2848_ok, g2849_ok, g2850_ok, g2851_ok, g2852_ok, g2854_ok, g2855_ok, g2856_ok, g2857_ok, g2858_ok, g2859_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
