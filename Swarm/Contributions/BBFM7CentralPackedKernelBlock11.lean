import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 11, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3057 : ℕ × List Task := (3057, [(259,19), (308,19), (427,22), (428,22)])

theorem tilt3057_accepted : groupCheck tilt3057 = true := by
  decide +kernel

def tilt3058 : ℕ × List Task := (3058, [(258,19), (260,19), (261,19), (452,24)])

theorem tilt3058_accepted : groupCheck tilt3058 = true := by
  decide +kernel

def tilt3059 : ℕ × List Task := (3059, [(262,19), (310,19), (312,19)])

theorem tilt3059_accepted : groupCheck tilt3059 = true := by
  decide +kernel

def tilt3060 : ℕ × List Task := (3060, [(453,23)])

theorem tilt3060_accepted : groupCheck tilt3060 = true := by
  decide +kernel

def tilt3061 : ℕ × List Task := (3061, [(264,19), (315,19), (316,19), (317,19), (432,23)])

theorem tilt3061_accepted : groupCheck tilt3061 = true := by
  decide +kernel

def tilt3062 : ℕ × List Task := (3062, [(263,19), (265,19), (431,22), (454,24)])

theorem tilt3062_accepted : groupCheck tilt3062 = true := by
  decide +kernel

def tilt3063 : ℕ × List Task := (3063, [(266,19), (267,19), (328,20)])

theorem tilt3063_accepted : groupCheck tilt3063 = true := by
  decide +kernel

def tilt3064 : ℕ × List Task := (3064, [(268,19), (320,19), (321,19), (455,24)])

theorem tilt3064_accepted : groupCheck tilt3064 = true := by
  decide +kernel

def tilt3065 : ℕ × List Task := (3065, [(323,19), (332,20), (385,21)])

theorem tilt3065_accepted : groupCheck tilt3065 = true := by
  decide +kernel

def tilt3066 : ℕ × List Task := (3066, [(269,19), (322,19), (384,21), (434,22), (456,24)])

theorem tilt3066_accepted : groupCheck tilt3066 = true := by
  decide +kernel

def tilt3067 : ℕ × List Task := (3067, [(270,19), (271,19), (325,19), (326,19), (337,20), (386,21), (387,21)])

theorem tilt3067_accepted : groupCheck tilt3067 = true := by
  decide +kernel

def tilt3068 : ℕ × List Task := (3068, [(272,19), (273,19), (324,19), (336,20), (338,20), (457,24)])

theorem tilt3068_accepted : groupCheck tilt3068 = true := by
  decide +kernel

def tilt3069 : ℕ × List Task := (3069, [(274,19), (327,19), (340,20), (390,21), (391,21), (436,22)])

theorem tilt3069_accepted : groupCheck tilt3069 = true := by
  decide +kernel

def tilt3070 : ℕ × List Task := (3070, [(275,19), (329,19), (393,21), (437,22), (458,24)])

theorem tilt3070_accepted : groupCheck tilt3070 = true := by
  decide +kernel

def tilt3071 : ℕ × List Task := (3071, [(276,19), (277,19), (278,19), (392,21), (424,22)])

theorem tilt3071_accepted : groupCheck tilt3071 = true := by
  decide +kernel

def tilt3072 : ℕ × List Task := (3072, [(280,19), (330,19), (331,19), (333,19), (394,21), (396,21), (459,24)])

theorem tilt3072_accepted : groupCheck tilt3072 = true := by
  decide +kernel

def tilt3073 : ℕ × List Task := (3073, [(279,19), (344,20), (398,21)])

theorem tilt3073_accepted : groupCheck tilt3073 = true := by
  decide +kernel

def tilt3074 : ℕ × List Task := (3074, [(281,19), (334,19), (460,24)])

theorem tilt3074_accepted : groupCheck tilt3074 = true := by
  decide +kernel

def tilt3075 : ℕ × List Task := (3075, [(335,19), (402,21), (404,21)])

theorem tilt3075_accepted : groupCheck tilt3075 = true := by
  decide +kernel

def tilt3076 : ℕ × List Task := (3076, [(283,19), (284,19), (286,19), (461,24)])

theorem tilt3076_accepted : groupCheck tilt3076 = true := by
  decide +kernel

def tilt3077 : ℕ × List Task := (3077, [(282,19), (285,19), (339,19)])

theorem tilt3077_accepted : groupCheck tilt3077 = true := by
  decide +kernel

def tilt3078 : ℕ × List Task := (3078, [(287,19), (288,18), (352,20), (353,20), (406,21), (462,24)])

theorem tilt3078_accepted : groupCheck tilt3078 = true := by
  decide +kernel

def tilt3079 : ℕ × List Task := (3079, [(289,18), (293,18), (341,19), (342,19), (354,20), (430,22), (463,24)])

theorem tilt3079_accepted : groupCheck tilt3079 = true := by
  decide +kernel

def tilt3080 : ℕ × List Task := (3080, [(291,18), (343,19), (345,19), (346,19), (355,20), (410,21), (412,21)])

theorem tilt3080_accepted : groupCheck tilt3080 = true := by
  decide +kernel

def tilt3081 : ℕ × List Task := (3081, [(290,18), (356,20), (357,20), (358,20), (359,20), (464,23)])

theorem tilt3081_accepted : groupCheck tilt3081 = true := by
  decide +kernel

def tilt3082 : ℕ × List Task := (3082, [(347,19), (361,20), (413,21), (414,21)])

theorem tilt3082_accepted : groupCheck tilt3082 = true := by
  decide +kernel

def tilt3083 : ℕ × List Task := (3083, [(295,18), (349,19), (350,19), (360,20), (364,20), (415,21), (465,23)])

theorem tilt3083_accepted : groupCheck tilt3083 = true := by
  decide +kernel

def tilt3084 : ℕ × List Task := (3084, [(348,19), (363,20)])

theorem tilt3084_accepted : groupCheck tilt3084 = true := by
  decide +kernel

def tilt3085 : ℕ × List Task := (3085, [(296,18), (299,18), (351,19), (362,20), (365,20), (366,20), (435,22), (466,23)])

theorem tilt3085_accepted : groupCheck tilt3085 = true := by
  decide +kernel

def tilt3086 : ℕ × List Task := (3086, [(367,20), (368,20)])

theorem tilt3086_accepted : groupCheck tilt3086 = true := by
  decide +kernel

def tilt3087 : ℕ × List Task := (3087, [(302,18), (467,23)])

theorem tilt3087_accepted : groupCheck tilt3087 = true := by
  decide +kernel

def tilt3088 : ℕ × List Task := (3088, [(369,20)])

theorem tilt3088_accepted : groupCheck tilt3088 = true := by
  decide +kernel

def tilt3089 : ℕ × List Task := (3089, [(304,18), (429,21), (433,22), (438,22), (468,23)])

theorem tilt3089_accepted : groupCheck tilt3089 = true := by
  decide +kernel

def tilt3090 : ℕ × List Task := (3090, [(370,19), (439,22)])

theorem tilt3090_accepted : groupCheck tilt3090 = true := by
  decide +kernel

def tilt3091 : ℕ × List Task := (3091, [(371,19), (440,22), (469,23)])

theorem tilt3091_accepted : groupCheck tilt3091 = true := by
  decide +kernel

def tilt3092 : ℕ × List Task := (3092, [(372,19), (373,19), (374,19), (376,20), (400,21), (401,21), (403,21), (441,22)])

theorem tilt3092_accepted : groupCheck tilt3092 = true := by
  decide +kernel

def tilt3093 : ℕ × List Task := (3093, [(375,20), (405,21), (470,23)])

theorem tilt3093_accepted : groupCheck tilt3093 = true := by
  decide +kernel

def tilt3094 : ℕ × List Task := (3094, [(377,20), (378,20), (379,20), (380,20), (442,22), (471,23)])

theorem tilt3094_accepted : groupCheck tilt3094 = true := by
  decide +kernel

def tilt3095 : ℕ × List Task := (3095, [(311,18), (313,18), (381,19), (443,22)])

theorem tilt3095_accepted : groupCheck tilt3095 = true := by
  decide +kernel

def tilt3096 : ℕ × List Task := (3096, [(408,21), (409,21), (411,21), (444,22), (472,23)])

theorem tilt3096_accepted : groupCheck tilt3096 = true := by
  decide +kernel

def block11 : List (ℕ × List Task) := [tilt3057, tilt3058, tilt3059, tilt3060, tilt3061, tilt3062, tilt3063, tilt3064, tilt3065, tilt3066, tilt3067, tilt3068, tilt3069, tilt3070, tilt3071, tilt3072, tilt3073, tilt3074, tilt3075, tilt3076, tilt3077, tilt3078, tilt3079, tilt3080, tilt3081, tilt3082, tilt3083, tilt3084, tilt3085, tilt3086, tilt3087, tilt3088, tilt3089, tilt3090, tilt3091, tilt3092, tilt3093, tilt3094, tilt3095, tilt3096]

theorem block11_accepted : block11.all groupCheck = true := by
  simp only [block11, List.all_cons, List.all_nil, tilt3057_accepted, tilt3058_accepted, tilt3059_accepted, tilt3060_accepted, tilt3061_accepted, tilt3062_accepted, tilt3063_accepted, tilt3064_accepted, tilt3065_accepted, tilt3066_accepted, tilt3067_accepted, tilt3068_accepted, tilt3069_accepted, tilt3070_accepted, tilt3071_accepted, tilt3072_accepted, tilt3073_accepted, tilt3074_accepted, tilt3075_accepted, tilt3076_accepted, tilt3077_accepted, tilt3078_accepted, tilt3079_accepted, tilt3080_accepted, tilt3081_accepted, tilt3082_accepted, tilt3083_accepted, tilt3084_accepted, tilt3085_accepted, tilt3086_accepted, tilt3087_accepted, tilt3088_accepted, tilt3089_accepted, tilt3090_accepted, tilt3091_accepted, tilt3092_accepted, tilt3093_accepted, tilt3094_accepted, tilt3095_accepted, tilt3096_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
