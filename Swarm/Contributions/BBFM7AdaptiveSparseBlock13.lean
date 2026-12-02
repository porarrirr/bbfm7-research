import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g3029 : Group := (3029, [(413,22)])

theorem g3029_ok : groupCheck g3029.1 g3029.2 = true := by decide +kernel

def g3030 : Group := (3030, [(408,22), (414,22), (438,23)])

theorem g3030_ok : groupCheck g3030.1 g3030.2 = true := by decide +kernel

def g3031 : Group := (3031, [(382,20), (409,22)])

theorem g3031_ok : groupCheck g3031.1 g3031.2 = true := by decide +kernel

def g3032 : Group := (3032, [(388,21), (415,22), (439,23)])

theorem g3032_ok : groupCheck g3032.1 g3032.2 = true := by decide +kernel

def g3033 : Group := (3033, [(383,20), (389,21), (411,22)])

theorem g3033_ok : groupCheck g3033.1 g3033.2 = true := by decide +kernel

def g3034 : Group := (3034, [(440,23)])

theorem g3034_ok : groupCheck g3034.1 g3034.2 = true := by decide +kernel

def g3036 : Group := (3036, [(395,21), (441,23)])

theorem g3036_ok : groupCheck g3036.1 g3036.2 = true := by decide +kernel

def g3038 : Group := (3038, [(397,21), (442,23)])

theorem g3038_ok : groupCheck g3038.1 g3038.2 = true := by decide +kernel

def g3040 : Group := (3040, [(399,21), (443,23)])

theorem g3040_ok : groupCheck g3040.1 g3040.2 = true := by decide +kernel

def g3041 : Group := (3041, [(416,22)])

theorem g3041_ok : groupCheck g3041.1 g3041.2 = true := by decide +kernel

def g3042 : Group := (3042, [(417,22), (444,23)])

theorem g3042_ok : groupCheck g3042.1 g3042.2 = true := by decide +kernel

def g3043 : Group := (3043, [(292,19), (418,22)])

theorem g3043_ok : groupCheck g3043.1 g3043.2 = true := by decide +kernel

def g3044 : Group := (3044, [(445,23)])

theorem g3044_ok : groupCheck g3044.1 g3044.2 = true := by decide +kernel

def g3045 : Group := (3045, [(407,21), (419,22)])

theorem g3045_ok : groupCheck g3045.1 g3045.2 = true := by decide +kernel

def g3046 : Group := (3046, [(294,19), (297,19), (420,22), (446,22)])

theorem g3046_ok : groupCheck g3046.1 g3046.2 = true := by decide +kernel

def g3048 : Group := (3048, [(421,22), (447,23)])

theorem g3048_ok : groupCheck g3048.1 g3048.2 = true := by decide +kernel

def g3049 : Group := (3049, [(298,19), (422,22)])

theorem g3049_ok : groupCheck g3049.1 g3049.2 = true := by decide +kernel

def g3050 : Group := (3050, [(300,19), (301,19), (448,23)])

theorem g3050_ok : groupCheck g3050.1 g3050.2 = true := by decide +kernel

def g3051 : Group := (3051, [(423,22)])

theorem g3051_ok : groupCheck g3051.1 g3051.2 = true := by decide +kernel

def g3052 : Group := (3052, [(449,24)])

theorem g3052_ok : groupCheck g3052.1 g3052.2 = true := by decide +kernel

def g3053 : Group := (3053, [(303,19), (305,19), (425,22)])

theorem g3053_ok : groupCheck g3053.1 g3053.2 = true := by decide +kernel

def g3054 : Group := (3054, [(256,19), (306,19), (450,23)])

theorem g3054_ok : groupCheck g3054.1 g3054.2 = true := by decide +kernel

def g3055 : Group := (3055, [(314,19), (426,22)])

theorem g3055_ok : groupCheck g3055.1 g3055.2 = true := by decide +kernel

def g3056 : Group := (3056, [(257,19), (307,19), (309,19), (451,24)])

theorem g3056_ok : groupCheck g3056.1 g3056.2 = true := by decide +kernel

def g3057 : Group := (3057, [(259,19), (308,19), (427,22), (428,22)])

theorem g3057_ok : groupCheck g3057.1 g3057.2 = true := by decide +kernel

def g3058 : Group := (3058, [(258,19), (260,19), (261,19), (452,24)])

theorem g3058_ok : groupCheck g3058.1 g3058.2 = true := by decide +kernel

def g3059 : Group := (3059, [(262,19), (310,19), (312,19)])

theorem g3059_ok : groupCheck g3059.1 g3059.2 = true := by decide +kernel

def g3060 : Group := (3060, [(453,23)])

theorem g3060_ok : groupCheck g3060.1 g3060.2 = true := by decide +kernel

def g3061 : Group := (3061, [(264,19), (315,19), (316,19), (317,19), (432,23)])

theorem g3061_ok : groupCheck g3061.1 g3061.2 = true := by decide +kernel

def g3062 : Group := (3062, [(263,19), (265,19), (431,22), (454,24)])

theorem g3062_ok : groupCheck g3062.1 g3062.2 = true := by decide +kernel

def g3063 : Group := (3063, [(266,19), (267,19), (328,20)])

theorem g3063_ok : groupCheck g3063.1 g3063.2 = true := by decide +kernel

def g3064 : Group := (3064, [(268,19), (320,19), (321,19), (455,24)])

theorem g3064_ok : groupCheck g3064.1 g3064.2 = true := by decide +kernel

def groups13 : List Group := [g3029, g3030, g3031, g3032, g3033, g3034, g3036, g3038, g3040, g3041, g3042, g3043, g3044, g3045, g3046, g3048, g3049, g3050, g3051, g3052, g3053, g3054, g3055, g3056, g3057, g3058, g3059, g3060, g3061, g3062, g3063, g3064]

theorem groups13_ok : groups13.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups13, List.all_cons, List.all_nil, Bool.true_and,
    g3029_ok, g3030_ok, g3031_ok, g3032_ok, g3033_ok, g3034_ok, g3036_ok, g3038_ok, g3040_ok, g3041_ok, g3042_ok, g3043_ok, g3044_ok, g3045_ok, g3046_ok, g3048_ok, g3049_ok, g3050_ok, g3051_ok, g3052_ok, g3053_ok, g3054_ok, g3055_ok, g3056_ok, g3057_ok, g3058_ok, g3059_ok, g3060_ok, g3061_ok, g3062_ok, g3063_ok, g3064_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
