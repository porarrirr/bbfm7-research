import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 07, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt2885 : ℕ × List Task := (2885, [(302,21), (339,22)])

theorem tilt2885_accepted : groupCheck tilt2885 = true := by
  decide +kernel

def tilt2886 : ℕ × List Task := (2886, [(377,23)])

theorem tilt2886_accepted : groupCheck tilt2886 = true := by
  decide +kernel

def tilt2887 : ℕ × List Task := (2887, [(304,21)])

theorem tilt2887_accepted : groupCheck tilt2887 = true := by
  decide +kernel

def tilt2888 : ℕ × List Task := (2888, [(341,22), (342,22), (353,23), (378,23)])

theorem tilt2888_accepted : groupCheck tilt2888 = true := by
  decide +kernel

def tilt2889 : ℕ × List Task := (2889, [(343,22), (345,22), (346,22)])

theorem tilt2889_accepted : groupCheck tilt2889 = true := by
  decide +kernel

def tilt2890 : ℕ × List Task := (2890, [(352,23)])

theorem tilt2890_accepted : groupCheck tilt2890 = true := by
  decide +kernel

def tilt2891 : ℕ × List Task := (2891, [(354,23), (355,23), (357,23), (379,23)])

theorem tilt2891_accepted : groupCheck tilt2891 = true := by
  decide +kernel

def tilt2892 : ℕ × List Task := (2892, [(347,22)])

theorem tilt2892_accepted : groupCheck tilt2892 = true := by
  decide +kernel

def tilt2893 : ℕ × List Task := (2893, [(311,21), (313,21), (349,22), (350,22), (356,23), (359,23)])

theorem tilt2893_accepted : groupCheck tilt2893 = true := by
  decide +kernel

def tilt2894 : ℕ × List Task := (2894, [(348,22), (358,23), (380,23)])

theorem tilt2894_accepted : groupCheck tilt2894 = true := by
  decide +kernel

def tilt2895 : ℕ × List Task := (2895, [(351,22)])

theorem tilt2895_accepted : groupCheck tilt2895 = true := by
  decide +kernel

def tilt2896 : ℕ × List Task := (2896, [(318,21), (360,23), (381,22)])

theorem tilt2896_accepted : groupCheck tilt2896 = true := by
  decide +kernel

def tilt2897 : ℕ × List Task := (2897, [(319,21), (361,23)])

theorem tilt2897_accepted : groupCheck tilt2897 = true := by
  decide +kernel

def tilt2899 : ℕ × List Task := (2899, [(382,22)])

theorem tilt2899_accepted : groupCheck tilt2899 = true := by
  decide +kernel

def tilt2900 : ℕ × List Task := (2900, [(362,23)])

theorem tilt2900_accepted : groupCheck tilt2900 = true := by
  decide +kernel

def tilt2901 : ℕ × List Task := (2901, [(363,23), (383,22)])

theorem tilt2901_accepted : groupCheck tilt2901 = true := by
  decide +kernel

def tilt2902 : ℕ × List Task := (2902, [(364,23)])

theorem tilt2902_accepted : groupCheck tilt2902 = true := by
  decide +kernel

def tilt2904 : ℕ × List Task := (2904, [(365,23), (384,24)])

theorem tilt2904_accepted : groupCheck tilt2904 = true := by
  decide +kernel

def tilt2905 : ℕ × List Task := (2905, [(366,23)])

theorem tilt2905_accepted : groupCheck tilt2905 = true := by
  decide +kernel

def tilt2907 : ℕ × List Task := (2907, [(367,23), (385,24)])

theorem tilt2907_accepted : groupCheck tilt2907 = true := by
  decide +kernel

def tilt2908 : ℕ × List Task := (2908, [(292,21)])

theorem tilt2908_accepted : groupCheck tilt2908 = true := by
  decide +kernel

def tilt2909 : ℕ × List Task := (2909, [(368,23), (386,24)])

theorem tilt2909_accepted : groupCheck tilt2909 = true := by
  decide +kernel

def tilt2910 : ℕ × List Task := (2910, [(256,21)])

theorem tilt2910_accepted : groupCheck tilt2910 = true := by
  decide +kernel

def tilt2911 : ℕ × List Task := (2911, [(294,21), (297,21), (369,23)])

theorem tilt2911_accepted : groupCheck tilt2911 = true := by
  decide +kernel

def tilt2912 : ℕ × List Task := (2912, [(257,21), (387,24)])

theorem tilt2912_accepted : groupCheck tilt2912 = true := by
  decide +kernel

def tilt2913 : ℕ × List Task := (2913, [(258,21), (259,21), (370,22)])

theorem tilt2913_accepted : groupCheck tilt2913 = true := by
  decide +kernel

def tilt2914 : ℕ × List Task := (2914, [(261,21), (298,21), (300,21), (388,23)])

theorem tilt2914_accepted : groupCheck tilt2914 = true := by
  decide +kernel

def tilt2915 : ℕ × List Task := (2915, [(260,21), (262,21), (371,22)])

theorem tilt2915_accepted : groupCheck tilt2915 = true := by
  decide +kernel

def tilt2916 : ℕ × List Task := (2916, [(301,21)])

theorem tilt2916_accepted : groupCheck tilt2916 = true := by
  decide +kernel

def tilt2917 : ℕ × List Task := (2917, [(372,22), (389,23)])

theorem tilt2917_accepted : groupCheck tilt2917 = true := by
  decide +kernel

def tilt2918 : ℕ × List Task := (2918, [(263,21), (264,21), (265,21), (303,21), (305,21)])

theorem tilt2918_accepted : groupCheck tilt2918 = true := by
  decide +kernel

def tilt2919 : ℕ × List Task := (2919, [(266,21), (306,21), (373,22), (390,24)])

theorem tilt2919_accepted : groupCheck tilt2919 = true := by
  decide +kernel

def tilt2920 : ℕ × List Task := (2920, [(267,21), (268,21), (374,22)])

theorem tilt2920_accepted : groupCheck tilt2920 = true := by
  decide +kernel

def tilt2921 : ℕ × List Task := (2921, [(309,21), (314,21)])

theorem tilt2921_accepted : groupCheck tilt2921 = true := by
  decide +kernel

def tilt2922 : ℕ × List Task := (2922, [(307,21), (375,23), (391,24)])

theorem tilt2922_accepted : groupCheck tilt2922 = true := by
  decide +kernel

def tilt2923 : ℕ × List Task := (2923, [(269,21), (308,21), (310,21)])

theorem tilt2923_accepted : groupCheck tilt2923 = true := by
  decide +kernel

def tilt2924 : ℕ × List Task := (2924, [(270,21), (271,21), (272,21), (392,24)])

theorem tilt2924_accepted : groupCheck tilt2924 = true := by
  decide +kernel

def tilt2925 : ℕ × List Task := (2925, [(273,21), (312,21)])

theorem tilt2925_accepted : groupCheck tilt2925 = true := by
  decide +kernel

def tilt2926 : ℕ × List Task := (2926, [(274,21), (317,21)])

theorem tilt2926_accepted : groupCheck tilt2926 = true := by
  decide +kernel

def tilt2927 : ℕ × List Task := (2927, [(275,21), (315,21), (316,21), (393,23)])

theorem tilt2927_accepted : groupCheck tilt2927 = true := by
  decide +kernel

def block07 : List (ℕ × List Task) := [tilt2885, tilt2886, tilt2887, tilt2888, tilt2889, tilt2890, tilt2891, tilt2892, tilt2893, tilt2894, tilt2895, tilt2896, tilt2897, tilt2899, tilt2900, tilt2901, tilt2902, tilt2904, tilt2905, tilt2907, tilt2908, tilt2909, tilt2910, tilt2911, tilt2912, tilt2913, tilt2914, tilt2915, tilt2916, tilt2917, tilt2918, tilt2919, tilt2920, tilt2921, tilt2922, tilt2923, tilt2924, tilt2925, tilt2926, tilt2927]

theorem block07_accepted : block07.all groupCheck = true := by
  simp only [block07, List.all_cons, List.all_nil, tilt2885_accepted, tilt2886_accepted, tilt2887_accepted, tilt2888_accepted, tilt2889_accepted, tilt2890_accepted, tilt2891_accepted, tilt2892_accepted, tilt2893_accepted, tilt2894_accepted, tilt2895_accepted, tilt2896_accepted, tilt2897_accepted, tilt2899_accepted, tilt2900_accepted, tilt2901_accepted, tilt2902_accepted, tilt2904_accepted, tilt2905_accepted, tilt2907_accepted, tilt2908_accepted, tilt2909_accepted, tilt2910_accepted, tilt2911_accepted, tilt2912_accepted, tilt2913_accepted, tilt2914_accepted, tilt2915_accepted, tilt2916_accepted, tilt2917_accepted, tilt2918_accepted, tilt2919_accepted, tilt2920_accepted, tilt2921_accepted, tilt2922_accepted, tilt2923_accepted, tilt2924_accepted, tilt2925_accepted, tilt2926_accepted, tilt2927_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
