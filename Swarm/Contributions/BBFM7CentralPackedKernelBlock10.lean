import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 10, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3013 : ℕ × List Task := (3013, [(302,19), (347,20), (356,21), (358,21), (359,21), (430,23)])

theorem tilt3013_accepted : groupCheck tilt3013 = true := by
  decide +kernel

def tilt3014 : ℕ × List Task := (3014, [(349,20), (350,20), (361,21)])

theorem tilt3014_accepted : groupCheck tilt3014 = true := by
  decide +kernel

def tilt3015 : ℕ × List Task := (3015, [(304,19), (348,20), (360,21), (364,21), (404,22), (431,23)])

theorem tilt3015_accepted : groupCheck tilt3015 = true := by
  decide +kernel

def tilt3016 : ℕ × List Task := (3016, [(351,20), (363,21)])

theorem tilt3016_accepted : groupCheck tilt3016 = true := by
  decide +kernel

def tilt3017 : ℕ × List Task := (3017, [(362,21), (365,21), (366,21), (432,24)])

theorem tilt3017_accepted : groupCheck tilt3017 = true := by
  decide +kernel

def tilt3018 : ℕ × List Task := (3018, [(367,21), (368,21)])

theorem tilt3018_accepted : groupCheck tilt3018 = true := by
  decide +kernel

def tilt3019 : ℕ × List Task := (3019, [(406,22), (433,23)])

theorem tilt3019_accepted : groupCheck tilt3019 = true := by
  decide +kernel

def tilt3020 : ℕ × List Task := (3020, [(369,21)])

theorem tilt3020_accepted : groupCheck tilt3020 = true := by
  decide +kernel

def tilt3021 : ℕ × List Task := (3021, [(311,19), (313,19), (434,23)])

theorem tilt3021_accepted : groupCheck tilt3021 = true := by
  decide +kernel

def tilt3022 : ℕ × List Task := (3022, [(370,20)])

theorem tilt3022_accepted : groupCheck tilt3022 = true := by
  decide +kernel

def tilt3023 : ℕ × List Task := (3023, [(371,20), (435,23)])

theorem tilt3023_accepted : groupCheck tilt3023 = true := by
  decide +kernel

def tilt3024 : ℕ × List Task := (3024, [(318,19), (372,20), (373,20), (374,20), (376,21), (410,22)])

theorem tilt3024_accepted : groupCheck tilt3024 = true := by
  decide +kernel

def tilt3025 : ℕ × List Task := (3025, [(319,19), (375,21)])

theorem tilt3025_accepted : groupCheck tilt3025 = true := by
  decide +kernel

def tilt3026 : ℕ × List Task := (3026, [(377,21), (378,21), (379,21), (380,21), (400,22), (401,22), (403,22), (436,23)])

theorem tilt3026_accepted : groupCheck tilt3026 = true := by
  decide +kernel

def tilt3027 : ℕ × List Task := (3027, [(381,20), (405,22), (412,22)])

theorem tilt3027_accepted : groupCheck tilt3027 = true := by
  decide +kernel

def tilt3028 : ℕ × List Task := (3028, [(437,23)])

theorem tilt3028_accepted : groupCheck tilt3028 = true := by
  decide +kernel

def tilt3029 : ℕ × List Task := (3029, [(413,22)])

theorem tilt3029_accepted : groupCheck tilt3029 = true := by
  decide +kernel

def tilt3030 : ℕ × List Task := (3030, [(408,22), (414,22), (438,23)])

theorem tilt3030_accepted : groupCheck tilt3030 = true := by
  decide +kernel

def tilt3031 : ℕ × List Task := (3031, [(382,20), (409,22)])

theorem tilt3031_accepted : groupCheck tilt3031 = true := by
  decide +kernel

def tilt3032 : ℕ × List Task := (3032, [(388,21), (415,22), (439,23)])

theorem tilt3032_accepted : groupCheck tilt3032 = true := by
  decide +kernel

def tilt3033 : ℕ × List Task := (3033, [(383,20), (389,21), (411,22)])

theorem tilt3033_accepted : groupCheck tilt3033 = true := by
  decide +kernel

def tilt3034 : ℕ × List Task := (3034, [(440,23)])

theorem tilt3034_accepted : groupCheck tilt3034 = true := by
  decide +kernel

def tilt3036 : ℕ × List Task := (3036, [(395,21), (441,23)])

theorem tilt3036_accepted : groupCheck tilt3036 = true := by
  decide +kernel

def tilt3038 : ℕ × List Task := (3038, [(397,21), (442,23)])

theorem tilt3038_accepted : groupCheck tilt3038 = true := by
  decide +kernel

def tilt3040 : ℕ × List Task := (3040, [(399,21), (443,23)])

theorem tilt3040_accepted : groupCheck tilt3040 = true := by
  decide +kernel

def tilt3041 : ℕ × List Task := (3041, [(416,22)])

theorem tilt3041_accepted : groupCheck tilt3041 = true := by
  decide +kernel

def tilt3042 : ℕ × List Task := (3042, [(417,22), (444,23)])

theorem tilt3042_accepted : groupCheck tilt3042 = true := by
  decide +kernel

def tilt3043 : ℕ × List Task := (3043, [(292,19), (418,22)])

theorem tilt3043_accepted : groupCheck tilt3043 = true := by
  decide +kernel

def tilt3044 : ℕ × List Task := (3044, [(445,23)])

theorem tilt3044_accepted : groupCheck tilt3044 = true := by
  decide +kernel

def tilt3045 : ℕ × List Task := (3045, [(407,21), (419,22)])

theorem tilt3045_accepted : groupCheck tilt3045 = true := by
  decide +kernel

def tilt3046 : ℕ × List Task := (3046, [(294,19), (297,19), (420,22), (446,22)])

theorem tilt3046_accepted : groupCheck tilt3046 = true := by
  decide +kernel

def tilt3048 : ℕ × List Task := (3048, [(421,22), (447,23)])

theorem tilt3048_accepted : groupCheck tilt3048 = true := by
  decide +kernel

def tilt3049 : ℕ × List Task := (3049, [(298,19), (422,22)])

theorem tilt3049_accepted : groupCheck tilt3049 = true := by
  decide +kernel

def tilt3050 : ℕ × List Task := (3050, [(300,19), (301,19), (448,23)])

theorem tilt3050_accepted : groupCheck tilt3050 = true := by
  decide +kernel

def tilt3051 : ℕ × List Task := (3051, [(423,22)])

theorem tilt3051_accepted : groupCheck tilt3051 = true := by
  decide +kernel

def tilt3052 : ℕ × List Task := (3052, [(449,24)])

theorem tilt3052_accepted : groupCheck tilt3052 = true := by
  decide +kernel

def tilt3053 : ℕ × List Task := (3053, [(303,19), (305,19), (425,22)])

theorem tilt3053_accepted : groupCheck tilt3053 = true := by
  decide +kernel

def tilt3054 : ℕ × List Task := (3054, [(256,19), (306,19), (450,23)])

theorem tilt3054_accepted : groupCheck tilt3054 = true := by
  decide +kernel

def tilt3055 : ℕ × List Task := (3055, [(314,19), (426,22)])

theorem tilt3055_accepted : groupCheck tilt3055 = true := by
  decide +kernel

def tilt3056 : ℕ × List Task := (3056, [(257,19), (307,19), (309,19), (451,24)])

theorem tilt3056_accepted : groupCheck tilt3056 = true := by
  decide +kernel

def block10 : List (ℕ × List Task) := [tilt3013, tilt3014, tilt3015, tilt3016, tilt3017, tilt3018, tilt3019, tilt3020, tilt3021, tilt3022, tilt3023, tilt3024, tilt3025, tilt3026, tilt3027, tilt3028, tilt3029, tilt3030, tilt3031, tilt3032, tilt3033, tilt3034, tilt3036, tilt3038, tilt3040, tilt3041, tilt3042, tilt3043, tilt3044, tilt3045, tilt3046, tilt3048, tilt3049, tilt3050, tilt3051, tilt3052, tilt3053, tilt3054, tilt3055, tilt3056]

theorem block10_accepted : block10.all groupCheck = true := by
  simp only [block10, List.all_cons, List.all_nil, tilt3013_accepted, tilt3014_accepted, tilt3015_accepted, tilt3016_accepted, tilt3017_accepted, tilt3018_accepted, tilt3019_accepted, tilt3020_accepted, tilt3021_accepted, tilt3022_accepted, tilt3023_accepted, tilt3024_accepted, tilt3025_accepted, tilt3026_accepted, tilt3027_accepted, tilt3028_accepted, tilt3029_accepted, tilt3030_accepted, tilt3031_accepted, tilt3032_accepted, tilt3033_accepted, tilt3034_accepted, tilt3036_accepted, tilt3038_accepted, tilt3040_accepted, tilt3041_accepted, tilt3042_accepted, tilt3043_accepted, tilt3044_accepted, tilt3045_accepted, tilt3046_accepted, tilt3048_accepted, tilt3049_accepted, tilt3050_accepted, tilt3051_accepted, tilt3052_accepted, tilt3053_accepted, tilt3054_accepted, tilt3055_accepted, tilt3056_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
