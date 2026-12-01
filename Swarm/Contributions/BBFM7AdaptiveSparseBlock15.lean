import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g3098 : Group := (3098, [(318,18), (445,22), (473,23)])

theorem g3098_ok : groupCheck g3098.1 g3098.2 = true := by decide +kernel

def g3099 : Group := (3099, [(319,18), (382,19), (416,21), (418,21)])

theorem g3099_ok : groupCheck g3099.1 g3099.2 = true := by decide +kernel

def g3100 : Group := (3100, [(388,20), (417,21), (419,21), (420,21), (474,23)])

theorem g3100_ok : groupCheck g3100.1 g3100.2 = true := by decide +kernel

def g3101 : Group := (3101, [(383,19), (389,20), (447,22), (449,23)])

theorem g3101_ok : groupCheck g3101.1 g3101.2 = true := by decide +kernel

def g3102 : Group := (3102, [(421,21), (422,21), (475,23)])

theorem g3102_ok : groupCheck g3102.1 g3102.2 = true := by decide +kernel

def g3103 : Group := (3103, [(423,21), (425,21)])

theorem g3103_ok : groupCheck g3103.1 g3103.2 = true := by decide +kernel

def g3104 : Group := (3104, [(395,20), (451,23), (476,23)])

theorem g3104_ok : groupCheck g3104.1 g3104.2 = true := by decide +kernel

def g3105 : Group := (3105, [(426,21), (432,22), (452,23), (477,23)])

theorem g3105_ok : groupCheck g3105.1 g3105.2 = true := by decide +kernel

def g3106 : Group := (3106, [(397,20), (428,21)])

theorem g3106_ok : groupCheck g3106.1 g3106.2 = true := by decide +kernel

def g3107 : Group := (3107, [(427,21), (454,23), (478,23)])

theorem g3107_ok : groupCheck g3107.1 g3107.2 = true := by decide +kernel

def g3108 : Group := (3108, [(399,20)])

theorem g3108_ok : groupCheck g3108.1 g3108.2 = true := by decide +kernel

def g3109 : Group := (3109, [(431,21), (448,22), (455,23), (479,23)])

theorem g3109_ok : groupCheck g3109.1 g3109.2 = true := by decide +kernel

def g3110 : Group := (3110, [(434,21), (456,23)])

theorem g3110_ok : groupCheck g3110.1 g3110.2 = true := by decide +kernel

def g3111 : Group := (3111, [(437,21), (457,23), (480,23)])

theorem g3111_ok : groupCheck g3111.1 g3111.2 = true := by decide +kernel

def g3112 : Group := (3112, [(407,20), (436,21), (481,23)])

theorem g3112_ok : groupCheck g3112.1 g3112.2 = true := by decide +kernel

def g3113 : Group := (3113, [(458,23)])

theorem g3113_ok : groupCheck g3113.1 g3113.2 = true := by decide +kernel

def g3114 : Group := (3114, [(459,23), (482,23)])

theorem g3114_ok : groupCheck g3114.1 g3114.2 = true := by decide +kernel

def g3115 : Group := (3115, [(460,23)])

theorem g3115_ok : groupCheck g3115.1 g3115.2 = true := by decide +kernel

def g3116 : Group := (3116, [(461,23), (483,23)])

theorem g3116_ok : groupCheck g3116.1 g3116.2 = true := by decide +kernel

def g3117 : Group := (3117, [(446,21), (462,23)])

theorem g3117_ok : groupCheck g3117.1 g3117.2 = true := by decide +kernel

def g3118 : Group := (3118, [(463,23), (484,23)])

theorem g3118_ok : groupCheck g3118.1 g3118.2 = true := by decide +kernel

def g3120 : Group := (3120, [(450,22), (485,23)])

theorem g3120_ok : groupCheck g3120.1 g3120.2 = true := by decide +kernel

def g3121 : Group := (3121, [(486,23)])

theorem g3121_ok : groupCheck g3121.1 g3121.2 = true := by decide +kernel

def g3122 : Group := (3122, [(292,18)])

theorem g3122_ok : groupCheck g3122.1 g3122.2 = true := by decide +kernel

def g3123 : Group := (3123, [(487,22)])

theorem g3123_ok : groupCheck g3123.1 g3123.2 = true := by decide +kernel

def g3124 : Group := (3124, [(294,18), (453,22)])

theorem g3124_ok : groupCheck g3124.1 g3124.2 = true := by decide +kernel

def g3125 : Group := (3125, [(297,18), (488,22)])

theorem g3125_ok : groupCheck g3125.1 g3125.2 = true := by decide +kernel

def g3126 : Group := (3126, [(489,22)])

theorem g3126_ok : groupCheck g3126.1 g3126.2 = true := by decide +kernel

def g3127 : Group := (3127, [(298,18)])

theorem g3127_ok : groupCheck g3127.1 g3127.2 = true := by decide +kernel

def g3128 : Group := (3128, [(300,18), (301,18), (490,22)])

theorem g3128_ok : groupCheck g3128.1 g3128.2 = true := by decide +kernel

def g3130 : Group := (3130, [(491,22)])

theorem g3130_ok : groupCheck g3130.1 g3130.2 = true := by decide +kernel

def g3131 : Group := (3131, [(303,18), (305,18)])

theorem g3131_ok : groupCheck g3131.1 g3131.2 = true := by decide +kernel

def groups15 : List Group := [g3098, g3099, g3100, g3101, g3102, g3103, g3104, g3105, g3106, g3107, g3108, g3109, g3110, g3111, g3112, g3113, g3114, g3115, g3116, g3117, g3118, g3120, g3121, g3122, g3123, g3124, g3125, g3126, g3127, g3128, g3130, g3131]

theorem groups15_ok : groups15.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups15, List.all_cons, List.all_nil, Bool.true_and,
    g3098_ok, g3099_ok, g3100_ok, g3101_ok, g3102_ok, g3103_ok, g3104_ok, g3105_ok, g3106_ok, g3107_ok, g3108_ok, g3109_ok, g3110_ok, g3111_ok, g3112_ok, g3113_ok, g3114_ok, g3115_ok, g3116_ok, g3117_ok, g3118_ok, g3120_ok, g3121_ok, g3122_ok, g3123_ok, g3124_ok, g3125_ok, g3126_ok, g3127_ok, g3128_ok, g3130_ok, g3131_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
