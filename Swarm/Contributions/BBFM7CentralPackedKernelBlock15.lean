import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 15, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3242 : ℕ × List Task := (3242, [(262,17), (357,18), (358,18), (359,18), (484,21)])

theorem tilt3242_accepted : groupCheck tilt3242 = true := by
  decide +kernel

def tilt3243 : ℕ × List Task := (3243, [(264,17), (341,17), (342,17), (360,18), (361,18), (487,20)])

theorem tilt3243_accepted : groupCheck tilt3243 = true := by
  decide +kernel

def tilt3244 : ℕ × List Task := (3244, [(263,17), (265,17), (343,17), (345,17), (346,17), (364,18), (448,20), (488,20), (489,20)])

theorem tilt3244_accepted : groupCheck tilt3244 = true := by
  decide +kernel

def tilt3245 : ℕ × List Task := (3245, [(266,17), (267,17), (347,17), (362,18), (363,18), (365,18), (490,20)])

theorem tilt3245_accepted : groupCheck tilt3245 = true := by
  decide +kernel

def tilt3246 : ℕ × List Task := (3246, [(268,17), (366,18), (367,18), (400,19), (401,19), (403,19)])

theorem tilt3246_accepted : groupCheck tilt3246 = true := by
  decide +kernel

def tilt3247 : ℕ × List Task := (3247, [(269,17), (348,17), (349,17), (350,17), (368,18), (405,19), (491,20), (492,20), (493,20)])

theorem tilt3247_accepted : groupCheck tilt3247 = true := by
  decide +kernel

def tilt3248 : ℕ × List Task := (3248, [(270,17), (271,17), (273,17), (351,17), (369,18)])

theorem tilt3248_accepted : groupCheck tilt3248 = true := by
  decide +kernel

def tilt3249 : ℕ × List Task := (3249, [(272,17), (274,17), (411,19)])

theorem tilt3249_accepted : groupCheck tilt3249 = true := by
  decide +kernel

def tilt3250 : ℕ × List Task := (3250, [(275,17), (408,19), (409,19)])

theorem tilt3250_accepted : groupCheck tilt3250 = true := by
  decide +kernel

def tilt3251 : ℕ × List Task := (3251, [(276,17), (277,17), (278,17), (370,17), (371,17), (372,17), (376,18)])

theorem tilt3251_accepted : groupCheck tilt3251 = true := by
  decide +kernel

def tilt3252 : ℕ × List Task := (3252, [(280,17), (375,18), (416,19), (417,19), (418,19)])

theorem tilt3252_accepted : groupCheck tilt3252 = true := by
  decide +kernel

def tilt3253 : ℕ × List Task := (3253, [(279,17), (281,17), (373,17), (374,17), (377,18), (378,18), (379,18), (380,18), (419,19), (420,19)])

theorem tilt3253_accepted : groupCheck tilt3253 = true := by
  decide +kernel

def tilt3255 : ℕ × List Task := (3255, [(284,17), (421,19), (422,19), (423,19), (425,19), (432,20)])

theorem tilt3255_accepted : groupCheck tilt3255 = true := by
  decide +kernel

def tilt3256 : ℕ × List Task := (3256, [(283,17), (286,17), (288,16), (381,17), (424,19)])

theorem tilt3256_accepted : groupCheck tilt3256 = true := by
  decide +kernel

def tilt3257 : ℕ × List Task := (3257, [(282,17), (285,17), (289,16), (385,18)])

theorem tilt3257_accepted : groupCheck tilt3257 = true := by
  decide +kernel

def tilt3258 : ℕ × List Task := (3258, [(287,17), (291,16), (293,16), (382,17), (384,18), (426,19), (428,19)])

theorem tilt3258_accepted : groupCheck tilt3258 = true := by
  decide +kernel

def tilt3259 : ℕ × List Task := (3259, [(290,16), (292,16), (386,18), (387,18), (388,18), (427,19)])

theorem tilt3259_accepted : groupCheck tilt3259 = true := by
  decide +kernel

def tilt3260 : ℕ × List Task := (3260, [(294,16), (383,17), (389,18), (430,19)])

theorem tilt3260_accepted : groupCheck tilt3260 = true := by
  decide +kernel

def tilt3261 : ℕ × List Task := (3261, [(295,16), (297,16), (390,18), (391,18), (431,19)])

theorem tilt3261_accepted : groupCheck tilt3261 = true := by
  decide +kernel

def tilt3262 : ℕ × List Task := (3262, [(296,16), (434,19), (435,19)])

theorem tilt3262_accepted : groupCheck tilt3262 = true := by
  decide +kernel

def tilt3263 : ℕ × List Task := (3263, [(298,16), (299,16), (300,16), (392,18), (393,18), (395,18), (437,19), (449,20)])

theorem tilt3263_accepted : groupCheck tilt3263 = true := by
  decide +kernel

def tilt3264 : ℕ × List Task := (3264, [(301,16), (394,18), (396,18), (436,19), (438,19), (439,19), (440,19), (441,19), (442,19), (450,20)])

theorem tilt3264_accepted : groupCheck tilt3264 = true := by
  decide +kernel

def tilt3265 : ℕ × List Task := (3265, [(302,16), (314,16), (397,18), (398,18), (443,19)])

theorem tilt3265_accepted : groupCheck tilt3265 = true := by
  decide +kernel

def tilt3266 : ℕ × List Task := (3266, [(303,16), (304,16), (305,16), (399,18), (444,19), (445,19), (451,20), (452,20), (453,20), (454,20)])

theorem tilt3266_accepted : groupCheck tilt3266 = true := by
  decide +kernel

def tilt3267 : ℕ × List Task := (3267, [(402,18), (404,18), (446,19), (455,20), (457,20)])

theorem tilt3267_accepted : groupCheck tilt3267 = true := by
  decide +kernel

def tilt3268 : ℕ × List Task := (3268, [(447,19), (456,20)])

theorem tilt3268_accepted : groupCheck tilt3268 = true := by
  decide +kernel

def tilt3269 : ℕ × List Task := (3269, [(306,16), (307,16), (458,20)])

theorem tilt3269_accepted : groupCheck tilt3269 = true := by
  decide +kernel

def tilt3270 : ℕ × List Task := (3270, [(308,16), (406,18), (407,18), (412,18), (459,20), (460,20), (461,20), (462,20)])

theorem tilt3270_accepted : groupCheck tilt3270 = true := by
  decide +kernel

def tilt3271 : ℕ × List Task := (3271, [(309,16), (328,17), (410,18), (413,18), (463,20), (464,20), (465,20), (466,20)])

theorem tilt3271_accepted : groupCheck tilt3271 = true := by
  decide +kernel

def tilt3272 : ℕ × List Task := (3272, [(310,16), (311,16), (312,16), (313,16), (414,18), (415,18)])

theorem tilt3272_accepted : groupCheck tilt3272 = true := by
  decide +kernel

def tilt3273 : ℕ × List Task := (3273, [(332,17), (468,20)])

theorem tilt3273_accepted : groupCheck tilt3273 = true := by
  decide +kernel

def tilt3274 : ℕ × List Task := (3274, [(315,16), (316,16), (317,16), (337,17), (467,20), (469,20), (470,20), (471,20), (472,20), (473,20)])

theorem tilt3274_accepted : groupCheck tilt3274 = true := by
  decide +kernel

def tilt3275 : ℕ × List Task := (3275, [(318,16), (319,16), (336,17), (474,20), (475,20)])

theorem tilt3275_accepted : groupCheck tilt3275 = true := by
  decide +kernel

def tilt3276 : ℕ × List Task := (3276, [(320,16), (321,16), (338,17), (476,20), (477,20)])

theorem tilt3276_accepted : groupCheck tilt3276 = true := by
  decide +kernel

def tilt3277 : ℕ × List Task := (3277, [(340,17), (433,19), (478,20), (481,20)])

theorem tilt3277_accepted : groupCheck tilt3277 = true := by
  decide +kernel

def tilt3278 : ℕ × List Task := (3278, [(322,16), (323,16), (429,18), (479,20), (480,20)])

theorem tilt3278_accepted : groupCheck tilt3278 = true := by
  decide +kernel

def tilt3279 : ℕ × List Task := (3279, [(326,16), (482,20), (483,20)])

theorem tilt3279_accepted : groupCheck tilt3279 = true := by
  decide +kernel

def tilt3280 : ℕ × List Task := (3280, [(325,16), (327,16), (344,17), (485,20), (486,20)])

theorem tilt3280_accepted : groupCheck tilt3280 = true := by
  decide +kernel

def tilt3281 : ℕ × List Task := (3281, [(324,16), (329,16), (484,20)])

theorem tilt3281_accepted : groupCheck tilt3281 = true := by
  decide +kernel

def tilt3282 : ℕ × List Task := (3282, [(330,16), (333,16), (487,19)])

theorem tilt3282_accepted : groupCheck tilt3282 = true := by
  decide +kernel

def block15 : List (ℕ × List Task) := [tilt3242, tilt3243, tilt3244, tilt3245, tilt3246, tilt3247, tilt3248, tilt3249, tilt3250, tilt3251, tilt3252, tilt3253, tilt3255, tilt3256, tilt3257, tilt3258, tilt3259, tilt3260, tilt3261, tilt3262, tilt3263, tilt3264, tilt3265, tilt3266, tilt3267, tilt3268, tilt3269, tilt3270, tilt3271, tilt3272, tilt3273, tilt3274, tilt3275, tilt3276, tilt3277, tilt3278, tilt3279, tilt3280, tilt3281, tilt3282]

theorem block15_accepted : block15.all groupCheck = true := by
  simp only [block15, List.all_cons, List.all_nil, tilt3242_accepted, tilt3243_accepted, tilt3244_accepted, tilt3245_accepted, tilt3246_accepted, tilt3247_accepted, tilt3248_accepted, tilt3249_accepted, tilt3250_accepted, tilt3251_accepted, tilt3252_accepted, tilt3253_accepted, tilt3255_accepted, tilt3256_accepted, tilt3257_accepted, tilt3258_accepted, tilt3259_accepted, tilt3260_accepted, tilt3261_accepted, tilt3262_accepted, tilt3263_accepted, tilt3264_accepted, tilt3265_accepted, tilt3266_accepted, tilt3267_accepted, tilt3268_accepted, tilt3269_accepted, tilt3270_accepted, tilt3271_accepted, tilt3272_accepted, tilt3273_accepted, tilt3274_accepted, tilt3275_accepted, tilt3276_accepted, tilt3277_accepted, tilt3278_accepted, tilt3279_accepted, tilt3280_accepted, tilt3281_accepted, tilt3282_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
