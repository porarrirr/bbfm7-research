import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 12, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3098 : ℕ × List Task := (3098, [(318,18), (445,22), (473,23)])

theorem tilt3098_accepted : groupCheck tilt3098 = true := by
  decide +kernel

def tilt3099 : ℕ × List Task := (3099, [(319,18), (382,19), (416,21), (418,21)])

theorem tilt3099_accepted : groupCheck tilt3099 = true := by
  decide +kernel

def tilt3100 : ℕ × List Task := (3100, [(388,20), (417,21), (419,21), (420,21), (474,23)])

theorem tilt3100_accepted : groupCheck tilt3100 = true := by
  decide +kernel

def tilt3101 : ℕ × List Task := (3101, [(383,19), (389,20), (447,22), (449,23)])

theorem tilt3101_accepted : groupCheck tilt3101 = true := by
  decide +kernel

def tilt3102 : ℕ × List Task := (3102, [(421,21), (422,21), (475,23)])

theorem tilt3102_accepted : groupCheck tilt3102 = true := by
  decide +kernel

def tilt3103 : ℕ × List Task := (3103, [(423,21), (425,21)])

theorem tilt3103_accepted : groupCheck tilt3103 = true := by
  decide +kernel

def tilt3104 : ℕ × List Task := (3104, [(395,20), (451,23), (476,23)])

theorem tilt3104_accepted : groupCheck tilt3104 = true := by
  decide +kernel

def tilt3105 : ℕ × List Task := (3105, [(426,21), (432,22), (452,23), (477,23)])

theorem tilt3105_accepted : groupCheck tilt3105 = true := by
  decide +kernel

def tilt3106 : ℕ × List Task := (3106, [(397,20), (428,21)])

theorem tilt3106_accepted : groupCheck tilt3106 = true := by
  decide +kernel

def tilt3107 : ℕ × List Task := (3107, [(427,21), (454,23), (478,23)])

theorem tilt3107_accepted : groupCheck tilt3107 = true := by
  decide +kernel

def tilt3108 : ℕ × List Task := (3108, [(399,20)])

theorem tilt3108_accepted : groupCheck tilt3108 = true := by
  decide +kernel

def tilt3109 : ℕ × List Task := (3109, [(431,21), (448,22), (455,23), (479,23)])

theorem tilt3109_accepted : groupCheck tilt3109 = true := by
  decide +kernel

def tilt3110 : ℕ × List Task := (3110, [(434,21), (456,23)])

theorem tilt3110_accepted : groupCheck tilt3110 = true := by
  decide +kernel

def tilt3111 : ℕ × List Task := (3111, [(437,21), (457,23), (480,23)])

theorem tilt3111_accepted : groupCheck tilt3111 = true := by
  decide +kernel

def tilt3112 : ℕ × List Task := (3112, [(407,20), (436,21), (481,23)])

theorem tilt3112_accepted : groupCheck tilt3112 = true := by
  decide +kernel

def tilt3113 : ℕ × List Task := (3113, [(458,23)])

theorem tilt3113_accepted : groupCheck tilt3113 = true := by
  decide +kernel

def tilt3114 : ℕ × List Task := (3114, [(459,23), (482,23)])

theorem tilt3114_accepted : groupCheck tilt3114 = true := by
  decide +kernel

def tilt3115 : ℕ × List Task := (3115, [(460,23)])

theorem tilt3115_accepted : groupCheck tilt3115 = true := by
  decide +kernel

def tilt3116 : ℕ × List Task := (3116, [(461,23), (483,23)])

theorem tilt3116_accepted : groupCheck tilt3116 = true := by
  decide +kernel

def tilt3117 : ℕ × List Task := (3117, [(446,21), (462,23)])

theorem tilt3117_accepted : groupCheck tilt3117 = true := by
  decide +kernel

def tilt3118 : ℕ × List Task := (3118, [(463,23), (484,23)])

theorem tilt3118_accepted : groupCheck tilt3118 = true := by
  decide +kernel

def tilt3120 : ℕ × List Task := (3120, [(450,22), (485,23)])

theorem tilt3120_accepted : groupCheck tilt3120 = true := by
  decide +kernel

def tilt3121 : ℕ × List Task := (3121, [(486,23)])

theorem tilt3121_accepted : groupCheck tilt3121 = true := by
  decide +kernel

def tilt3122 : ℕ × List Task := (3122, [(292,18)])

theorem tilt3122_accepted : groupCheck tilt3122 = true := by
  decide +kernel

def tilt3123 : ℕ × List Task := (3123, [(487,22)])

theorem tilt3123_accepted : groupCheck tilt3123 = true := by
  decide +kernel

def tilt3124 : ℕ × List Task := (3124, [(294,18), (453,22)])

theorem tilt3124_accepted : groupCheck tilt3124 = true := by
  decide +kernel

def tilt3125 : ℕ × List Task := (3125, [(297,18), (488,22)])

theorem tilt3125_accepted : groupCheck tilt3125 = true := by
  decide +kernel

def tilt3126 : ℕ × List Task := (3126, [(489,22)])

theorem tilt3126_accepted : groupCheck tilt3126 = true := by
  decide +kernel

def tilt3127 : ℕ × List Task := (3127, [(298,18)])

theorem tilt3127_accepted : groupCheck tilt3127 = true := by
  decide +kernel

def tilt3128 : ℕ × List Task := (3128, [(300,18), (301,18), (490,22)])

theorem tilt3128_accepted : groupCheck tilt3128 = true := by
  decide +kernel

def tilt3130 : ℕ × List Task := (3130, [(491,22)])

theorem tilt3130_accepted : groupCheck tilt3130 = true := by
  decide +kernel

def tilt3131 : ℕ × List Task := (3131, [(303,18), (305,18)])

theorem tilt3131_accepted : groupCheck tilt3131 = true := by
  decide +kernel

def tilt3132 : ℕ × List Task := (3132, [(314,18), (492,22)])

theorem tilt3132_accepted : groupCheck tilt3132 = true := by
  decide +kernel

def tilt3133 : ℕ × List Task := (3133, [(306,18), (493,22)])

theorem tilt3133_accepted : groupCheck tilt3133 = true := by
  decide +kernel

def tilt3134 : ℕ × List Task := (3134, [(307,18)])

theorem tilt3134_accepted : groupCheck tilt3134 = true := by
  decide +kernel

def tilt3135 : ℕ × List Task := (3135, [(308,18), (309,18), (494,22)])

theorem tilt3135_accepted : groupCheck tilt3135 = true := by
  decide +kernel

def tilt3136 : ℕ × List Task := (3136, [(385,20)])

theorem tilt3136_accepted : groupCheck tilt3136 = true := by
  decide +kernel

def tilt3137 : ℕ × List Task := (3137, [(310,18), (312,18), (384,20), (495,21)])

theorem tilt3137_accepted : groupCheck tilt3137 = true := by
  decide +kernel

def tilt3138 : ℕ × List Task := (3138, [(386,20), (387,20), (496,22)])

theorem tilt3138_accepted : groupCheck tilt3138 = true := by
  decide +kernel

def tilt3139 : ℕ × List Task := (3139, [(256,18), (315,18), (316,18), (317,18), (328,19)])

theorem tilt3139_accepted : groupCheck tilt3139 = true := by
  decide +kernel

def block12 : List (ℕ × List Task) := [tilt3098, tilt3099, tilt3100, tilt3101, tilt3102, tilt3103, tilt3104, tilt3105, tilt3106, tilt3107, tilt3108, tilt3109, tilt3110, tilt3111, tilt3112, tilt3113, tilt3114, tilt3115, tilt3116, tilt3117, tilt3118, tilt3120, tilt3121, tilt3122, tilt3123, tilt3124, tilt3125, tilt3126, tilt3127, tilt3128, tilt3130, tilt3131, tilt3132, tilt3133, tilt3134, tilt3135, tilt3136, tilt3137, tilt3138, tilt3139]

theorem block12_accepted : block12.all groupCheck = true := by
  simp only [block12, List.all_cons, List.all_nil, tilt3098_accepted, tilt3099_accepted, tilt3100_accepted, tilt3101_accepted, tilt3102_accepted, tilt3103_accepted, tilt3104_accepted, tilt3105_accepted, tilt3106_accepted, tilt3107_accepted, tilt3108_accepted, tilt3109_accepted, tilt3110_accepted, tilt3111_accepted, tilt3112_accepted, tilt3113_accepted, tilt3114_accepted, tilt3115_accepted, tilt3116_accepted, tilt3117_accepted, tilt3118_accepted, tilt3120_accepted, tilt3121_accepted, tilt3122_accepted, tilt3123_accepted, tilt3124_accepted, tilt3125_accepted, tilt3126_accepted, tilt3127_accepted, tilt3128_accepted, tilt3130_accepted, tilt3131_accepted, tilt3132_accepted, tilt3133_accepted, tilt3134_accepted, tilt3135_accepted, tilt3136_accepted, tilt3137_accepted, tilt3138_accepted, tilt3139_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
