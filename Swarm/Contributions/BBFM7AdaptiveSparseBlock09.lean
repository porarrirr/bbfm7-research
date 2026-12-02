import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2893 : Group := (2893, [(311,21), (313,21), (349,22), (350,22), (356,23), (359,23)])

theorem g2893_ok : groupCheck g2893.1 g2893.2 = true := by decide +kernel

def g2894 : Group := (2894, [(348,22), (358,23), (380,23)])

theorem g2894_ok : groupCheck g2894.1 g2894.2 = true := by decide +kernel

def g2895 : Group := (2895, [(351,22)])

theorem g2895_ok : groupCheck g2895.1 g2895.2 = true := by decide +kernel

def g2896 : Group := (2896, [(318,21), (360,23), (381,22)])

theorem g2896_ok : groupCheck g2896.1 g2896.2 = true := by decide +kernel

def g2897 : Group := (2897, [(319,21), (361,23)])

theorem g2897_ok : groupCheck g2897.1 g2897.2 = true := by decide +kernel

def g2899 : Group := (2899, [(382,22)])

theorem g2899_ok : groupCheck g2899.1 g2899.2 = true := by decide +kernel

def g2900 : Group := (2900, [(362,23)])

theorem g2900_ok : groupCheck g2900.1 g2900.2 = true := by decide +kernel

def g2901 : Group := (2901, [(363,23), (383,22)])

theorem g2901_ok : groupCheck g2901.1 g2901.2 = true := by decide +kernel

def g2902 : Group := (2902, [(364,23)])

theorem g2902_ok : groupCheck g2902.1 g2902.2 = true := by decide +kernel

def g2904 : Group := (2904, [(365,23), (384,24)])

theorem g2904_ok : groupCheck g2904.1 g2904.2 = true := by decide +kernel

def g2905 : Group := (2905, [(366,23)])

theorem g2905_ok : groupCheck g2905.1 g2905.2 = true := by decide +kernel

def g2907 : Group := (2907, [(367,23), (385,24)])

theorem g2907_ok : groupCheck g2907.1 g2907.2 = true := by decide +kernel

def g2908 : Group := (2908, [(292,21)])

theorem g2908_ok : groupCheck g2908.1 g2908.2 = true := by decide +kernel

def g2909 : Group := (2909, [(368,23), (386,24)])

theorem g2909_ok : groupCheck g2909.1 g2909.2 = true := by decide +kernel

def g2910 : Group := (2910, [(256,21)])

theorem g2910_ok : groupCheck g2910.1 g2910.2 = true := by decide +kernel

def g2911 : Group := (2911, [(294,21), (297,21), (369,23)])

theorem g2911_ok : groupCheck g2911.1 g2911.2 = true := by decide +kernel

def g2912 : Group := (2912, [(257,21), (387,24)])

theorem g2912_ok : groupCheck g2912.1 g2912.2 = true := by decide +kernel

def g2913 : Group := (2913, [(258,21), (259,21), (370,22)])

theorem g2913_ok : groupCheck g2913.1 g2913.2 = true := by decide +kernel

def g2914 : Group := (2914, [(261,21), (298,21), (300,21), (388,23)])

theorem g2914_ok : groupCheck g2914.1 g2914.2 = true := by decide +kernel

def g2915 : Group := (2915, [(260,21), (262,21), (371,22)])

theorem g2915_ok : groupCheck g2915.1 g2915.2 = true := by decide +kernel

def g2916 : Group := (2916, [(301,21)])

theorem g2916_ok : groupCheck g2916.1 g2916.2 = true := by decide +kernel

def g2917 : Group := (2917, [(372,22), (389,23)])

theorem g2917_ok : groupCheck g2917.1 g2917.2 = true := by decide +kernel

def g2918 : Group := (2918, [(263,21), (264,21), (265,21), (303,21), (305,21)])

theorem g2918_ok : groupCheck g2918.1 g2918.2 = true := by decide +kernel

def g2919 : Group := (2919, [(266,21), (306,21), (373,22), (390,24)])

theorem g2919_ok : groupCheck g2919.1 g2919.2 = true := by decide +kernel

def g2920 : Group := (2920, [(267,21), (268,21), (374,22)])

theorem g2920_ok : groupCheck g2920.1 g2920.2 = true := by decide +kernel

def g2921 : Group := (2921, [(309,21), (314,21)])

theorem g2921_ok : groupCheck g2921.1 g2921.2 = true := by decide +kernel

def g2922 : Group := (2922, [(307,21), (375,23), (391,24)])

theorem g2922_ok : groupCheck g2922.1 g2922.2 = true := by decide +kernel

def g2923 : Group := (2923, [(269,21), (308,21), (310,21)])

theorem g2923_ok : groupCheck g2923.1 g2923.2 = true := by decide +kernel

def g2924 : Group := (2924, [(270,21), (271,21), (272,21), (392,24)])

theorem g2924_ok : groupCheck g2924.1 g2924.2 = true := by decide +kernel

def g2925 : Group := (2925, [(273,21), (312,21)])

theorem g2925_ok : groupCheck g2925.1 g2925.2 = true := by decide +kernel

def g2926 : Group := (2926, [(274,21), (317,21)])

theorem g2926_ok : groupCheck g2926.1 g2926.2 = true := by decide +kernel

def g2927 : Group := (2927, [(275,21), (315,21), (316,21), (393,23)])

theorem g2927_ok : groupCheck g2927.1 g2927.2 = true := by decide +kernel

def groups09 : List Group := [g2893, g2894, g2895, g2896, g2897, g2899, g2900, g2901, g2902, g2904, g2905, g2907, g2908, g2909, g2910, g2911, g2912, g2913, g2914, g2915, g2916, g2917, g2918, g2919, g2920, g2921, g2922, g2923, g2924, g2925, g2926, g2927]

theorem groups09_ok : groups09.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups09, List.all_cons, List.all_nil, Bool.true_and,
    g2893_ok, g2894_ok, g2895_ok, g2896_ok, g2897_ok, g2899_ok, g2900_ok, g2901_ok, g2902_ok, g2904_ok, g2905_ok, g2907_ok, g2908_ok, g2909_ok, g2910_ok, g2911_ok, g2912_ok, g2913_ok, g2914_ok, g2915_ok, g2916_ok, g2917_ok, g2918_ok, g2919_ok, g2920_ok, g2921_ok, g2922_ok, g2923_ok, g2924_ok, g2925_ok, g2926_ok, g2927_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
