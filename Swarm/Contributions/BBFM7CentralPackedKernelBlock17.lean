import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 17, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3323 : ℕ × List Task := (3323, [(337,16), (487,18)])

theorem tilt3323_accepted : groupCheck tilt3323 = true := by
  decide +kernel

def tilt3324 : ℕ × List Task := (3324, [(315,15), (316,15), (317,15), (336,16), (488,18), (489,18), (490,18)])

theorem tilt3324_accepted : groupCheck tilt3324 = true := by
  decide +kernel

def tilt3325 : ℕ × List Task := (3325, [(318,15), (319,15), (338,16), (494,18)])

theorem tilt3325_accepted : groupCheck tilt3325 = true := by
  decide +kernel

def tilt3326 : ℕ × List Task := (3326, [(320,15), (321,15), (340,16), (491,18), (492,18), (493,18)])

theorem tilt3326_accepted : groupCheck tilt3326 = true := by
  decide +kernel

def tilt3327 : ℕ × List Task := (3327, [(448,18), (495,18)])

theorem tilt3327_accepted : groupCheck tilt3327 = true := by
  decide +kernel

def tilt3328 : ℕ × List Task := (3328, [(322,15), (323,15), (344,16), (496,18), (497,18), (498,18), (500,18)])

theorem tilt3328_accepted : groupCheck tilt3328 = true := by
  decide +kernel

def tilt3329 : ℕ × List Task := (3329, [(326,15), (499,18), (501,18), (502,18)])

theorem tilt3329_accepted : groupCheck tilt3329 = true := by
  decide +kernel

def tilt3330 : ℕ × List Task := (3330, [(325,15), (327,15), (503,18), (504,18), (505,18)])

theorem tilt3330_accepted : groupCheck tilt3330 = true := by
  decide +kernel

def tilt3331 : ℕ × List Task := (3331, [(324,15), (329,15), (506,18), (507,18)])

theorem tilt3331_accepted : groupCheck tilt3331 = true := by
  decide +kernel

def tilt3332 : ℕ × List Task := (3332, [(330,15), (333,15), (353,16), (508,18), (509,18), (510,18)])

theorem tilt3332_accepted : groupCheck tilt3332 = true := by
  decide +kernel

def tilt3333 : ℕ × List Task := (3333, [(331,15), (352,16), (354,16), (511,18)])

theorem tilt3333_accepted : groupCheck tilt3333 = true := by
  decide +kernel

def tilt3334 : ℕ × List Task := (3334, [(334,15), (335,15), (355,16), (356,16)])

theorem tilt3334_accepted : groupCheck tilt3334 = true := by
  decide +kernel

def tilt3335 : ℕ × List Task := (3335, [(357,16), (358,16), (359,16), (400,17), (401,17), (403,17)])

theorem tilt3335_accepted : groupCheck tilt3335 = true := by
  decide +kernel

def tilt3336 : ℕ × List Task := (3336, [(339,15), (360,16), (361,16), (405,17)])

theorem tilt3336_accepted : groupCheck tilt3336 = true := by
  decide +kernel

def tilt3337 : ℕ × List Task := (3337, [(364,16)])

theorem tilt3337_accepted : groupCheck tilt3337 = true := by
  decide +kernel

def tilt3338 : ℕ × List Task := (3338, [(342,15), (362,16), (363,16), (365,16), (408,17), (409,17), (411,17)])

theorem tilt3338_accepted : groupCheck tilt3338 = true := by
  decide +kernel

def tilt3339 : ℕ × List Task := (3339, [(341,15), (343,15), (366,16), (367,16), (416,17)])

theorem tilt3339_accepted : groupCheck tilt3339 = true := by
  decide +kernel

def tilt3340 : ℕ × List Task := (3340, [(345,15), (346,15), (347,15), (368,16), (417,17), (418,17), (419,17)])

theorem tilt3340_accepted : groupCheck tilt3340 = true := by
  decide +kernel

def tilt3341 : ℕ × List Task := (3341, [(369,16), (420,17)])

theorem tilt3341_accepted : groupCheck tilt3341 = true := by
  decide +kernel

def tilt3342 : ℕ × List Task := (3342, [(348,15), (349,15), (350,15), (421,17), (423,17), (425,17), (432,18)])

theorem tilt3342_accepted : groupCheck tilt3342 = true := by
  decide +kernel

def tilt3343 : ℕ × List Task := (3343, [(351,15), (422,17), (424,17)])

theorem tilt3343_accepted : groupCheck tilt3343 = true := by
  decide +kernel

def tilt3344 : ℕ × List Task := (3344, [(256,15), (370,15), (371,15), (372,15), (375,16), (376,16)])

theorem tilt3344_accepted : groupCheck tilt3344 = true := by
  decide +kernel

def tilt3345 : ℕ × List Task := (3345, [(378,16), (426,17), (428,17)])

theorem tilt3345_accepted : groupCheck tilt3345 = true := by
  decide +kernel

def tilt3346 : ℕ × List Task := (3346, [(257,15), (373,15), (374,15), (377,16), (379,16), (380,16), (427,17)])

theorem tilt3346_accepted : groupCheck tilt3346 = true := by
  decide +kernel

def tilt3347 : ℕ × List Task := (3347, [(259,15), (430,17)])

theorem tilt3347_accepted : groupCheck tilt3347 = true := by
  decide +kernel

def tilt3348 : ℕ × List Task := (3348, [(258,15), (431,17)])

theorem tilt3348_accepted : groupCheck tilt3348 = true := by
  decide +kernel

def tilt3349 : ℕ × List Task := (3349, [(260,15), (381,15), (434,17), (435,17)])

theorem tilt3349_accepted : groupCheck tilt3349 = true := by
  decide +kernel

def tilt3350 : ℕ × List Task := (3350, [(261,15), (262,15), (384,16), (385,16), (437,17), (449,18)])

theorem tilt3350_accepted : groupCheck tilt3350 = true := by
  decide +kernel

def tilt3351 : ℕ × List Task := (3351, [(264,15), (382,15), (386,16), (387,16), (388,16), (436,17), (438,17), (439,17), (440,17), (441,17), (442,17), (450,18)])

theorem tilt3351_accepted : groupCheck tilt3351 = true := by
  decide +kernel

def tilt3352 : ℕ × List Task := (3352, [(263,15), (265,15), (389,16), (391,16), (443,17), (451,18), (453,18)])

theorem tilt3352_accepted : groupCheck tilt3352 = true := by
  decide +kernel

def tilt3353 : ℕ × List Task := (3353, [(266,15), (267,15), (383,15), (390,16), (444,17), (445,17), (452,18), (454,18), (455,18)])

theorem tilt3353_accepted : groupCheck tilt3353 = true := by
  decide +kernel

def tilt3354 : ℕ × List Task := (3354, [(268,15), (392,16), (393,16), (395,16), (446,17), (456,18), (457,18)])

theorem tilt3354_accepted : groupCheck tilt3354 = true := by
  decide +kernel

def tilt3355 : ℕ × List Task := (3355, [(269,15), (271,15), (396,16), (447,17), (458,18)])

theorem tilt3355_accepted : groupCheck tilt3355 = true := by
  decide +kernel

def tilt3356 : ℕ × List Task := (3356, [(270,15), (272,15), (273,15), (394,16), (397,16), (398,16), (459,18), (460,18), (461,18), (462,18)])

theorem tilt3356_accepted : groupCheck tilt3356 = true := by
  decide +kernel

def tilt3357 : ℕ × List Task := (3357, [(274,15), (275,15), (399,16), (463,18), (464,18), (465,18), (466,18)])

theorem tilt3357_accepted : groupCheck tilt3357 = true := by
  decide +kernel

def tilt3358 : ℕ × List Task := (3358, [(276,15), (277,15), (278,15), (402,16), (404,16)])

theorem tilt3358_accepted : groupCheck tilt3358 = true := by
  decide +kernel

def tilt3359 : ℕ × List Task := (3359, [(280,15), (467,18), (468,18), (469,18), (470,18), (471,18), (472,18), (473,18)])

theorem tilt3359_accepted : groupCheck tilt3359 = true := by
  decide +kernel

def tilt3360 : ℕ × List Task := (3360, [(279,15), (281,15), (474,18), (475,18)])

theorem tilt3360_accepted : groupCheck tilt3360 = true := by
  decide +kernel

def tilt3361 : ℕ × List Task := (3361, [(406,16), (407,16), (412,16), (476,18), (477,18)])

theorem tilt3361_accepted : groupCheck tilt3361 = true := by
  decide +kernel

def tilt3362 : ℕ × List Task := (3362, [(283,15), (284,15), (286,15), (288,14), (410,16), (413,16), (478,18), (481,18)])

theorem tilt3362_accepted : groupCheck tilt3362 = true := by
  decide +kernel

def block17 : List (ℕ × List Task) := [tilt3323, tilt3324, tilt3325, tilt3326, tilt3327, tilt3328, tilt3329, tilt3330, tilt3331, tilt3332, tilt3333, tilt3334, tilt3335, tilt3336, tilt3337, tilt3338, tilt3339, tilt3340, tilt3341, tilt3342, tilt3343, tilt3344, tilt3345, tilt3346, tilt3347, tilt3348, tilt3349, tilt3350, tilt3351, tilt3352, tilt3353, tilt3354, tilt3355, tilt3356, tilt3357, tilt3358, tilt3359, tilt3360, tilt3361, tilt3362]

theorem block17_accepted : block17.all groupCheck = true := by
  simp only [block17, List.all_cons, List.all_nil, tilt3323_accepted, tilt3324_accepted, tilt3325_accepted, tilt3326_accepted, tilt3327_accepted, tilt3328_accepted, tilt3329_accepted, tilt3330_accepted, tilt3331_accepted, tilt3332_accepted, tilt3333_accepted, tilt3334_accepted, tilt3335_accepted, tilt3336_accepted, tilt3337_accepted, tilt3338_accepted, tilt3339_accepted, tilt3340_accepted, tilt3341_accepted, tilt3342_accepted, tilt3343_accepted, tilt3344_accepted, tilt3345_accepted, tilt3346_accepted, tilt3347_accepted, tilt3348_accepted, tilt3349_accepted, tilt3350_accepted, tilt3351_accepted, tilt3352_accepted, tilt3353_accepted, tilt3354_accepted, tilt3355_accepted, tilt3356_accepted, tilt3357_accepted, tilt3358_accepted, tilt3359_accepted, tilt3360_accepted, tilt3361_accepted, tilt3362_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
