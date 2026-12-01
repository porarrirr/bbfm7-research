import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 16, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3283 : ℕ × List Task := (3283, [(331,16), (488,19), (489,19), (490,19)])

theorem tilt3283_accepted : groupCheck tilt3283 = true := by
  decide +kernel

def tilt3284 : ℕ × List Task := (3284, [(334,16), (352,17), (353,17), (448,19), (494,19)])

theorem tilt3284_accepted : groupCheck tilt3284 = true := by
  decide +kernel

def tilt3285 : ℕ × List Task := (3285, [(335,16), (354,17), (491,19), (492,19), (493,19)])

theorem tilt3285_accepted : groupCheck tilt3285 = true := by
  decide +kernel

def tilt3286 : ℕ × List Task := (3286, [(355,17), (356,17), (495,19)])

theorem tilt3286_accepted : groupCheck tilt3286 = true := by
  decide +kernel

def tilt3287 : ℕ × List Task := (3287, [(256,16), (339,16), (357,17), (358,17), (359,17), (496,19), (497,19), (498,19), (500,19)])

theorem tilt3287_accepted : groupCheck tilt3287 = true := by
  decide +kernel

def tilt3288 : ℕ × List Task := (3288, [(360,17), (361,17), (499,19), (501,19), (502,19)])

theorem tilt3288_accepted : groupCheck tilt3288 = true := by
  decide +kernel

def tilt3289 : ℕ × List Task := (3289, [(341,16), (342,16), (364,17), (400,18), (401,18), (403,18), (503,19), (504,19), (505,19)])

theorem tilt3289_accepted : groupCheck tilt3289 = true := by
  decide +kernel

def tilt3290 : ℕ × List Task := (3290, [(257,16), (343,16), (345,16), (346,16), (362,17), (363,17), (365,17), (405,18), (506,19), (507,19)])

theorem tilt3290_accepted : groupCheck tilt3290 = true := by
  decide +kernel

def tilt3291 : ℕ × List Task := (3291, [(259,16), (347,16), (366,17), (367,17), (508,19), (509,19), (510,19)])

theorem tilt3291_accepted : groupCheck tilt3291 = true := by
  decide +kernel

def tilt3292 : ℕ × List Task := (3292, [(258,16), (260,16), (368,17), (411,18), (511,19)])

theorem tilt3292_accepted : groupCheck tilt3292 = true := by
  decide +kernel

def tilt3293 : ℕ × List Task := (3293, [(261,16), (348,16), (349,16), (350,16), (369,17), (408,18), (409,18)])

theorem tilt3293_accepted : groupCheck tilt3293 = true := by
  decide +kernel

def tilt3294 : ℕ × List Task := (3294, [(262,16), (351,16), (416,18)])

theorem tilt3294_accepted : groupCheck tilt3294 = true := by
  decide +kernel

def tilt3295 : ℕ × List Task := (3295, [(264,16), (417,18), (418,18), (419,18)])

theorem tilt3295_accepted : groupCheck tilt3295 = true := by
  decide +kernel

def tilt3296 : ℕ × List Task := (3296, [(263,16), (265,16), (370,16), (371,16), (372,16), (375,17), (376,17), (420,18)])

theorem tilt3296_accepted : groupCheck tilt3296 = true := by
  decide +kernel

def tilt3297 : ℕ × List Task := (3297, [(266,16), (267,16), (378,17), (421,18), (423,18), (425,18), (432,19)])

theorem tilt3297_accepted : groupCheck tilt3297 = true := by
  decide +kernel

def tilt3298 : ℕ × List Task := (3298, [(268,16), (373,16), (374,16), (377,17), (379,17), (380,17), (422,18), (424,18)])

theorem tilt3298_accepted : groupCheck tilt3298 = true := by
  decide +kernel

def tilt3299 : ℕ × List Task := (3299, [(269,16), (271,16)])

theorem tilt3299_accepted : groupCheck tilt3299 = true := by
  decide +kernel

def tilt3300 : ℕ × List Task := (3300, [(270,16), (272,16), (273,16), (426,18), (428,18)])

theorem tilt3300_accepted : groupCheck tilt3300 = true := by
  decide +kernel

def tilt3301 : ℕ × List Task := (3301, [(274,16), (275,16), (381,16), (427,18)])

theorem tilt3301_accepted : groupCheck tilt3301 = true := by
  decide +kernel

def tilt3302 : ℕ × List Task := (3302, [(276,16), (277,16), (278,16), (384,17), (385,17), (430,18)])

theorem tilt3302_accepted : groupCheck tilt3302 = true := by
  decide +kernel

def tilt3303 : ℕ × List Task := (3303, [(280,16), (382,16), (387,17), (388,17), (431,18)])

theorem tilt3303_accepted : groupCheck tilt3303 = true := by
  decide +kernel

def tilt3304 : ℕ × List Task := (3304, [(279,16), (281,16), (386,17), (389,17), (434,18), (435,18)])

theorem tilt3304_accepted : groupCheck tilt3304 = true := by
  decide +kernel

def tilt3305 : ℕ × List Task := (3305, [(383,16), (390,17), (391,17), (437,18), (449,19)])

theorem tilt3305_accepted : groupCheck tilt3305 = true := by
  decide +kernel

def tilt3306 : ℕ × List Task := (3306, [(284,16), (436,18), (438,18), (439,18), (440,18), (441,18), (442,18), (450,19)])

theorem tilt3306_accepted : groupCheck tilt3306 = true := by
  decide +kernel

def tilt3307 : ℕ × List Task := (3307, [(283,16), (286,16), (288,15), (392,17), (393,17), (395,17), (443,18)])

theorem tilt3307_accepted : groupCheck tilt3307 = true := by
  decide +kernel

def tilt3308 : ℕ × List Task := (3308, [(282,16), (285,16), (289,15), (394,17), (396,17), (444,18), (445,18), (451,19), (452,19), (453,19), (454,19)])

theorem tilt3308_accepted : groupCheck tilt3308 = true := by
  decide +kernel

def tilt3309 : ℕ × List Task := (3309, [(287,16), (291,15), (293,15), (397,17), (398,17), (446,18), (455,19), (457,19)])

theorem tilt3309_accepted : groupCheck tilt3309 = true := by
  decide +kernel

def tilt3310 : ℕ × List Task := (3310, [(290,15), (292,15), (399,17), (447,18), (456,19)])

theorem tilt3310_accepted : groupCheck tilt3310 = true := by
  decide +kernel

def tilt3311 : ℕ × List Task := (3311, [(294,15), (402,17), (404,17), (458,19)])

theorem tilt3311_accepted : groupCheck tilt3311 = true := by
  decide +kernel

def tilt3312 : ℕ × List Task := (3312, [(295,15), (297,15), (459,19), (460,19), (461,19), (462,19)])

theorem tilt3312_accepted : groupCheck tilt3312 = true := by
  decide +kernel

def tilt3313 : ℕ × List Task := (3313, [(296,15), (298,15), (463,19), (464,19), (465,19), (466,19)])

theorem tilt3313_accepted : groupCheck tilt3313 = true := by
  decide +kernel

def tilt3314 : ℕ × List Task := (3314, [(299,15), (300,15), (406,17), (407,17), (412,17)])

theorem tilt3314_accepted : groupCheck tilt3314 = true := by
  decide +kernel

def tilt3315 : ℕ × List Task := (3315, [(301,15), (314,15), (410,17), (413,17), (467,19), (468,19), (469,19), (470,19), (471,19), (472,19), (473,19)])

theorem tilt3315_accepted : groupCheck tilt3315 = true := by
  decide +kernel

def tilt3316 : ℕ × List Task := (3316, [(302,15), (303,15), (304,15), (305,15), (414,17), (415,17), (474,19), (475,19)])

theorem tilt3316_accepted : groupCheck tilt3316 = true := by
  decide +kernel

def tilt3317 : ℕ × List Task := (3317, [(476,19), (477,19)])

theorem tilt3317_accepted : groupCheck tilt3317 = true := by
  decide +kernel

def tilt3318 : ℕ × List Task := (3318, [(478,19), (481,19)])

theorem tilt3318_accepted : groupCheck tilt3318 = true := by
  decide +kernel

def tilt3319 : ℕ × List Task := (3319, [(306,15), (307,15), (479,19), (480,19)])

theorem tilt3319_accepted : groupCheck tilt3319 = true := by
  decide +kernel

def tilt3320 : ℕ × List Task := (3320, [(308,15), (328,16), (433,18), (482,19), (483,19)])

theorem tilt3320_accepted : groupCheck tilt3320 = true := by
  decide +kernel

def tilt3321 : ℕ × List Task := (3321, [(309,15), (485,19), (486,19)])

theorem tilt3321_accepted : groupCheck tilt3321 = true := by
  decide +kernel

def tilt3322 : ℕ × List Task := (3322, [(310,15), (311,15), (312,15), (313,15), (332,16), (429,17), (484,19)])

theorem tilt3322_accepted : groupCheck tilt3322 = true := by
  decide +kernel

def block16 : List (ℕ × List Task) := [tilt3283, tilt3284, tilt3285, tilt3286, tilt3287, tilt3288, tilt3289, tilt3290, tilt3291, tilt3292, tilt3293, tilt3294, tilt3295, tilt3296, tilt3297, tilt3298, tilt3299, tilt3300, tilt3301, tilt3302, tilt3303, tilt3304, tilt3305, tilt3306, tilt3307, tilt3308, tilt3309, tilt3310, tilt3311, tilt3312, tilt3313, tilt3314, tilt3315, tilt3316, tilt3317, tilt3318, tilt3319, tilt3320, tilt3321, tilt3322]

theorem block16_accepted : block16.all groupCheck = true := by
  simp only [block16, List.all_cons, List.all_nil, tilt3283_accepted, tilt3284_accepted, tilt3285_accepted, tilt3286_accepted, tilt3287_accepted, tilt3288_accepted, tilt3289_accepted, tilt3290_accepted, tilt3291_accepted, tilt3292_accepted, tilt3293_accepted, tilt3294_accepted, tilt3295_accepted, tilt3296_accepted, tilt3297_accepted, tilt3298_accepted, tilt3299_accepted, tilt3300_accepted, tilt3301_accepted, tilt3302_accepted, tilt3303_accepted, tilt3304_accepted, tilt3305_accepted, tilt3306_accepted, tilt3307_accepted, tilt3308_accepted, tilt3309_accepted, tilt3310_accepted, tilt3311_accepted, tilt3312_accepted, tilt3313_accepted, tilt3314_accepted, tilt3315_accepted, tilt3316_accepted, tilt3317_accepted, tilt3318_accepted, tilt3319_accepted, tilt3320_accepted, tilt3321_accepted, tilt3322_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
