import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2860 : Group := (2860, [(306,22)])

theorem g2860_ok : groupCheck g2860.1 g2860.2 = true := by decide +kernel

def g2861 : Group := (2861, [(269,22), (368,24)])

theorem g2861_ok : groupCheck g2861.1 g2861.2 = true := by decide +kernel

def g2862 : Group := (2862, [(270,22), (271,22), (272,22), (273,22), (309,22)])

theorem g2862_ok : groupCheck g2862.1 g2862.2 = true := by decide +kernel

def g2863 : Group := (2863, [(307,22), (314,22)])

theorem g2863_ok : groupCheck g2863.1 g2863.2 = true := by decide +kernel

def g2864 : Group := (2864, [(274,22), (308,22), (310,22), (369,24)])

theorem g2864_ok : groupCheck g2864.1 g2864.2 = true := by decide +kernel

def g2865 : Group := (2865, [(275,22)])

theorem g2865_ok : groupCheck g2865.1 g2865.2 = true := by decide +kernel

def g2866 : Group := (2866, [(276,22), (277,22), (278,22), (312,22), (370,23)])

theorem g2866_ok : groupCheck g2866.1 g2866.2 = true := by decide +kernel

def g2867 : Group := (2867, [(280,22)])

theorem g2867_ok : groupCheck g2867.1 g2867.2 = true := by decide +kernel

def g2868 : Group := (2868, [(279,22), (315,22), (316,22), (317,22)])

theorem g2868_ok : groupCheck g2868.1 g2868.2 = true := by decide +kernel

def g2869 : Group := (2869, [(281,22), (371,23)])

theorem g2869_ok : groupCheck g2869.1 g2869.2 = true := by decide +kernel

def g2871 : Group := (2871, [(286,22), (320,22)])

theorem g2871_ok : groupCheck g2871.1 g2871.2 = true := by decide +kernel

def g2872 : Group := (2872, [(282,22), (283,22), (284,22), (285,22), (321,22), (372,23)])

theorem g2872_ok : groupCheck g2872.1 g2872.2 = true := by decide +kernel

def g2873 : Group := (2873, [(287,22), (322,22), (323,22), (328,23)])

theorem g2873_ok : groupCheck g2873.1 g2873.2 = true := by decide +kernel

def g2874 : Group := (2874, [(325,22), (326,22)])

theorem g2874_ok : groupCheck g2874.1 g2874.2 = true := by decide +kernel

def g2875 : Group := (2875, [(288,21), (289,21), (324,22), (332,23), (373,23)])

theorem g2875_ok : groupCheck g2875.1 g2875.2 = true := by decide +kernel

def g2876 : Group := (2876, [(290,21), (291,21), (293,21)])

theorem g2876_ok : groupCheck g2876.1 g2876.2 = true := by decide +kernel

def g2877 : Group := (2877, [(327,22), (337,23), (374,23)])

theorem g2877_ok : groupCheck g2877.1 g2877.2 = true := by decide +kernel

def g2878 : Group := (2878, [(329,22), (336,23), (338,23)])

theorem g2878_ok : groupCheck g2878.1 g2878.2 = true := by decide +kernel

def g2879 : Group := (2879, [(333,22)])

theorem g2879_ok : groupCheck g2879.1 g2879.2 = true := by decide +kernel

def g2880 : Group := (2880, [(330,22), (331,22), (340,23), (375,24)])

theorem g2880_ok : groupCheck g2880.1 g2880.2 = true := by decide +kernel

def g2881 : Group := (2881, [(295,21)])

theorem g2881_ok : groupCheck g2881.1 g2881.2 = true := by decide +kernel

def g2882 : Group := (2882, [(299,21), (334,22)])

theorem g2882_ok : groupCheck g2882.1 g2882.2 = true := by decide +kernel

def g2883 : Group := (2883, [(296,21), (344,23), (376,23)])

theorem g2883_ok : groupCheck g2883.1 g2883.2 = true := by decide +kernel

def g2884 : Group := (2884, [(335,22)])

theorem g2884_ok : groupCheck g2884.1 g2884.2 = true := by decide +kernel

def g2885 : Group := (2885, [(302,21), (339,22)])

theorem g2885_ok : groupCheck g2885.1 g2885.2 = true := by decide +kernel

def g2886 : Group := (2886, [(377,23)])

theorem g2886_ok : groupCheck g2886.1 g2886.2 = true := by decide +kernel

def g2887 : Group := (2887, [(304,21)])

theorem g2887_ok : groupCheck g2887.1 g2887.2 = true := by decide +kernel

def g2888 : Group := (2888, [(341,22), (342,22), (353,23), (378,23)])

theorem g2888_ok : groupCheck g2888.1 g2888.2 = true := by decide +kernel

def g2889 : Group := (2889, [(343,22), (345,22), (346,22)])

theorem g2889_ok : groupCheck g2889.1 g2889.2 = true := by decide +kernel

def g2890 : Group := (2890, [(352,23)])

theorem g2890_ok : groupCheck g2890.1 g2890.2 = true := by decide +kernel

def g2891 : Group := (2891, [(354,23), (355,23), (357,23), (379,23)])

theorem g2891_ok : groupCheck g2891.1 g2891.2 = true := by decide +kernel

def g2892 : Group := (2892, [(347,22)])

theorem g2892_ok : groupCheck g2892.1 g2892.2 = true := by decide +kernel

def groups08 : List Group := [g2860, g2861, g2862, g2863, g2864, g2865, g2866, g2867, g2868, g2869, g2871, g2872, g2873, g2874, g2875, g2876, g2877, g2878, g2879, g2880, g2881, g2882, g2883, g2884, g2885, g2886, g2887, g2888, g2889, g2890, g2891, g2892]

theorem groups08_ok : groups08.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups08, List.all_cons, List.all_nil, Bool.true_and,
    g2860_ok, g2861_ok, g2862_ok, g2863_ok, g2864_ok, g2865_ok, g2866_ok, g2867_ok, g2868_ok, g2869_ok, g2871_ok, g2872_ok, g2873_ok, g2874_ok, g2875_ok, g2876_ok, g2877_ok, g2878_ok, g2879_ok, g2880_ok, g2881_ok, g2882_ok, g2883_ok, g2884_ok, g2885_ok, g2886_ok, g2887_ok, g2888_ok, g2889_ok, g2890_ok, g2891_ok, g2892_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
