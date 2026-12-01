import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 06, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt2841 : ℕ × List Task := (2841, [(319,22), (345,23), (361,24)])

theorem tilt2841_accepted : groupCheck tilt2841 = true := by
  decide +kernel

def tilt2843 : ℕ × List Task := (2843, [(346,23)])

theorem tilt2843_accepted : groupCheck tilt2843 = true := by
  decide +kernel

def tilt2844 : ℕ × List Task := (2844, [(362,24)])

theorem tilt2844_accepted : groupCheck tilt2844 = true := by
  decide +kernel

def tilt2846 : ℕ × List Task := (2846, [(347,23)])

theorem tilt2846_accepted : groupCheck tilt2846 = true := by
  decide +kernel

def tilt2847 : ℕ × List Task := (2847, [(363,24)])

theorem tilt2847_accepted : groupCheck tilt2847 = true := by
  decide +kernel

def tilt2848 : ℕ × List Task := (2848, [(256,22)])

theorem tilt2848_accepted : groupCheck tilt2848 = true := by
  decide +kernel

def tilt2849 : ℕ × List Task := (2849, [(292,22), (348,23)])

theorem tilt2849_accepted : groupCheck tilt2849 = true := by
  decide +kernel

def tilt2850 : ℕ × List Task := (2850, [(257,22), (259,22), (349,23), (364,24)])

theorem tilt2850_accepted : groupCheck tilt2850 = true := by
  decide +kernel

def tilt2851 : ℕ × List Task := (2851, [(258,22), (261,22), (350,23)])

theorem tilt2851_accepted : groupCheck tilt2851 = true := by
  decide +kernel

def tilt2852 : ℕ × List Task := (2852, [(260,22), (262,22), (294,22), (297,22), (365,24)])

theorem tilt2852_accepted : groupCheck tilt2852 = true := by
  decide +kernel

def tilt2854 : ℕ × List Task := (2854, [(351,23)])

theorem tilt2854_accepted : groupCheck tilt2854 = true := by
  decide +kernel

def tilt2855 : ℕ × List Task := (2855, [(298,22), (300,22), (366,24)])

theorem tilt2855_accepted : groupCheck tilt2855 = true := by
  decide +kernel

def tilt2856 : ℕ × List Task := (2856, [(263,22), (264,22), (265,22)])

theorem tilt2856_accepted : groupCheck tilt2856 = true := by
  decide +kernel

def tilt2857 : ℕ × List Task := (2857, [(266,22), (301,22)])

theorem tilt2857_accepted : groupCheck tilt2857 = true := by
  decide +kernel

def tilt2858 : ℕ × List Task := (2858, [(267,22), (268,22), (367,24)])

theorem tilt2858_accepted : groupCheck tilt2858 = true := by
  decide +kernel

def tilt2859 : ℕ × List Task := (2859, [(303,22), (305,22)])

theorem tilt2859_accepted : groupCheck tilt2859 = true := by
  decide +kernel

def tilt2860 : ℕ × List Task := (2860, [(306,22)])

theorem tilt2860_accepted : groupCheck tilt2860 = true := by
  decide +kernel

def tilt2861 : ℕ × List Task := (2861, [(269,22), (368,24)])

theorem tilt2861_accepted : groupCheck tilt2861 = true := by
  decide +kernel

def tilt2862 : ℕ × List Task := (2862, [(270,22), (271,22), (272,22), (273,22), (309,22)])

theorem tilt2862_accepted : groupCheck tilt2862 = true := by
  decide +kernel

def tilt2863 : ℕ × List Task := (2863, [(307,22), (314,22)])

theorem tilt2863_accepted : groupCheck tilt2863 = true := by
  decide +kernel

def tilt2864 : ℕ × List Task := (2864, [(274,22), (308,22), (310,22), (369,24)])

theorem tilt2864_accepted : groupCheck tilt2864 = true := by
  decide +kernel

def tilt2865 : ℕ × List Task := (2865, [(275,22)])

theorem tilt2865_accepted : groupCheck tilt2865 = true := by
  decide +kernel

def tilt2866 : ℕ × List Task := (2866, [(276,22), (277,22), (278,22), (312,22), (370,23)])

theorem tilt2866_accepted : groupCheck tilt2866 = true := by
  decide +kernel

def tilt2867 : ℕ × List Task := (2867, [(280,22)])

theorem tilt2867_accepted : groupCheck tilt2867 = true := by
  decide +kernel

def tilt2868 : ℕ × List Task := (2868, [(279,22), (315,22), (316,22), (317,22)])

theorem tilt2868_accepted : groupCheck tilt2868 = true := by
  decide +kernel

def tilt2869 : ℕ × List Task := (2869, [(281,22), (371,23)])

theorem tilt2869_accepted : groupCheck tilt2869 = true := by
  decide +kernel

def tilt2871 : ℕ × List Task := (2871, [(286,22), (320,22)])

theorem tilt2871_accepted : groupCheck tilt2871 = true := by
  decide +kernel

def tilt2872 : ℕ × List Task := (2872, [(282,22), (283,22), (284,22), (285,22), (321,22), (372,23)])

theorem tilt2872_accepted : groupCheck tilt2872 = true := by
  decide +kernel

def tilt2873 : ℕ × List Task := (2873, [(287,22), (322,22), (323,22), (328,23)])

theorem tilt2873_accepted : groupCheck tilt2873 = true := by
  decide +kernel

def tilt2874 : ℕ × List Task := (2874, [(325,22), (326,22)])

theorem tilt2874_accepted : groupCheck tilt2874 = true := by
  decide +kernel

def tilt2875 : ℕ × List Task := (2875, [(288,21), (289,21), (324,22), (332,23), (373,23)])

theorem tilt2875_accepted : groupCheck tilt2875 = true := by
  decide +kernel

def tilt2876 : ℕ × List Task := (2876, [(290,21), (291,21), (293,21)])

theorem tilt2876_accepted : groupCheck tilt2876 = true := by
  decide +kernel

def tilt2877 : ℕ × List Task := (2877, [(327,22), (337,23), (374,23)])

theorem tilt2877_accepted : groupCheck tilt2877 = true := by
  decide +kernel

def tilt2878 : ℕ × List Task := (2878, [(329,22), (336,23), (338,23)])

theorem tilt2878_accepted : groupCheck tilt2878 = true := by
  decide +kernel

def tilt2879 : ℕ × List Task := (2879, [(333,22)])

theorem tilt2879_accepted : groupCheck tilt2879 = true := by
  decide +kernel

def tilt2880 : ℕ × List Task := (2880, [(330,22), (331,22), (340,23), (375,24)])

theorem tilt2880_accepted : groupCheck tilt2880 = true := by
  decide +kernel

def tilt2881 : ℕ × List Task := (2881, [(295,21)])

theorem tilt2881_accepted : groupCheck tilt2881 = true := by
  decide +kernel

def tilt2882 : ℕ × List Task := (2882, [(299,21), (334,22)])

theorem tilt2882_accepted : groupCheck tilt2882 = true := by
  decide +kernel

def tilt2883 : ℕ × List Task := (2883, [(296,21), (344,23), (376,23)])

theorem tilt2883_accepted : groupCheck tilt2883 = true := by
  decide +kernel

def tilt2884 : ℕ × List Task := (2884, [(335,22)])

theorem tilt2884_accepted : groupCheck tilt2884 = true := by
  decide +kernel

def block06 : List (ℕ × List Task) := [tilt2841, tilt2843, tilt2844, tilt2846, tilt2847, tilt2848, tilt2849, tilt2850, tilt2851, tilt2852, tilt2854, tilt2855, tilt2856, tilt2857, tilt2858, tilt2859, tilt2860, tilt2861, tilt2862, tilt2863, tilt2864, tilt2865, tilt2866, tilt2867, tilt2868, tilt2869, tilt2871, tilt2872, tilt2873, tilt2874, tilt2875, tilt2876, tilt2877, tilt2878, tilt2879, tilt2880, tilt2881, tilt2882, tilt2883, tilt2884]

theorem block06_accepted : block06.all groupCheck = true := by
  simp only [block06, List.all_cons, List.all_nil, tilt2841_accepted, tilt2843_accepted, tilt2844_accepted, tilt2846_accepted, tilt2847_accepted, tilt2848_accepted, tilt2849_accepted, tilt2850_accepted, tilt2851_accepted, tilt2852_accepted, tilt2854_accepted, tilt2855_accepted, tilt2856_accepted, tilt2857_accepted, tilt2858_accepted, tilt2859_accepted, tilt2860_accepted, tilt2861_accepted, tilt2862_accepted, tilt2863_accepted, tilt2864_accepted, tilt2865_accepted, tilt2866_accepted, tilt2867_accepted, tilt2868_accepted, tilt2869_accepted, tilt2871_accepted, tilt2872_accepted, tilt2873_accepted, tilt2874_accepted, tilt2875_accepted, tilt2876_accepted, tilt2877_accepted, tilt2878_accepted, tilt2879_accepted, tilt2880_accepted, tilt2881_accepted, tilt2882_accepted, tilt2883_accepted, tilt2884_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
