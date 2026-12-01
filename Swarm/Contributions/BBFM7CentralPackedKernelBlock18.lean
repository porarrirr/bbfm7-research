import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 18, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3363 : ℕ × List Task := (3363, [(282,15), (285,15), (289,14), (414,16), (415,16), (479,18), (480,18)])

theorem tilt3363_accepted : groupCheck tilt3363 = true := by
  decide +kernel

def tilt3364 : ℕ × List Task := (3364, [(287,15), (291,14), (293,14), (482,18), (483,18)])

theorem tilt3364_accepted : groupCheck tilt3364 = true := by
  decide +kernel

def tilt3365 : ℕ × List Task := (3365, [(290,14), (292,14), (485,18), (486,18)])

theorem tilt3365_accepted : groupCheck tilt3365 = true := by
  decide +kernel

def tilt3366 : ℕ × List Task := (3366, [(294,14), (433,17), (484,18)])

theorem tilt3366_accepted : groupCheck tilt3366 = true := by
  decide +kernel

def tilt3367 : ℕ × List Task := (3367, [(295,14), (297,14), (487,17)])

theorem tilt3367_accepted : groupCheck tilt3367 = true := by
  decide +kernel

def tilt3368 : ℕ × List Task := (3368, [(296,14), (298,14), (488,17), (489,17), (490,17)])

theorem tilt3368_accepted : groupCheck tilt3368 = true := by
  decide +kernel

def tilt3369 : ℕ × List Task := (3369, [(299,14), (300,14), (314,14), (429,16), (494,17)])

theorem tilt3369_accepted : groupCheck tilt3369 = true := by
  decide +kernel

def tilt3370 : ℕ × List Task := (3370, [(301,14), (302,14), (304,14), (491,17), (492,17), (493,17)])

theorem tilt3370_accepted : groupCheck tilt3370 = true := by
  decide +kernel

def tilt3371 : ℕ × List Task := (3371, [(303,14), (305,14), (495,17)])

theorem tilt3371_accepted : groupCheck tilt3371 = true := by
  decide +kernel

def tilt3372 : ℕ × List Task := (3372, [(496,17), (497,17), (498,17), (500,17)])

theorem tilt3372_accepted : groupCheck tilt3372 = true := by
  decide +kernel

def tilt3373 : ℕ × List Task := (3373, [(306,14), (307,14), (328,15), (448,17), (499,17), (501,17), (502,17)])

theorem tilt3373_accepted : groupCheck tilt3373 = true := by
  decide +kernel

def tilt3374 : ℕ × List Task := (3374, [(308,14), (503,17), (504,17), (505,17)])

theorem tilt3374_accepted : groupCheck tilt3374 = true := by
  decide +kernel

def tilt3375 : ℕ × List Task := (3375, [(309,14), (332,15), (506,17), (507,17), (508,17)])

theorem tilt3375_accepted : groupCheck tilt3375 = true := by
  decide +kernel

def tilt3376 : ℕ × List Task := (3376, [(310,14), (311,14), (312,14), (313,14), (337,15), (509,17), (510,17)])

theorem tilt3376_accepted : groupCheck tilt3376 = true := by
  decide +kernel

def tilt3377 : ℕ × List Task := (3377, [(336,15), (338,15), (511,17)])

theorem tilt3377_accepted : groupCheck tilt3377 = true := by
  decide +kernel

def tilt3378 : ℕ × List Task := (3378, [(315,14), (316,14), (317,14), (340,15)])

theorem tilt3378_accepted : groupCheck tilt3378 = true := by
  decide +kernel

def tilt3379 : ℕ × List Task := (3379, [(318,14), (319,14)])

theorem tilt3379_accepted : groupCheck tilt3379 = true := by
  decide +kernel

def tilt3380 : ℕ × List Task := (3380, [(320,14), (321,14), (344,15)])

theorem tilt3380_accepted : groupCheck tilt3380 = true := by
  decide +kernel

def tilt3382 : ℕ × List Task := (3382, [(322,14), (323,14)])

theorem tilt3382_accepted : groupCheck tilt3382 = true := by
  decide +kernel

def tilt3383 : ℕ × List Task := (3383, [(326,14)])

theorem tilt3383_accepted : groupCheck tilt3383 = true := by
  decide +kernel

def tilt3384 : ℕ × List Task := (3384, [(325,14), (327,14), (353,15), (400,16), (401,16), (403,16)])

theorem tilt3384_accepted : groupCheck tilt3384 = true := by
  decide +kernel

def tilt3385 : ℕ × List Task := (3385, [(324,14), (329,14), (330,14), (352,15), (354,15), (405,16)])

theorem tilt3385_accepted : groupCheck tilt3385 = true := by
  decide +kernel

def tilt3386 : ℕ × List Task := (3386, [(333,14), (355,15), (356,15)])

theorem tilt3386_accepted : groupCheck tilt3386 = true := by
  decide +kernel

def tilt3387 : ℕ × List Task := (3387, [(331,14), (357,15), (358,15), (359,15), (408,16), (409,16), (411,16)])

theorem tilt3387_accepted : groupCheck tilt3387 = true := by
  decide +kernel

def tilt3388 : ℕ × List Task := (3388, [(334,14), (335,14), (360,15), (361,15), (416,16)])

theorem tilt3388_accepted : groupCheck tilt3388 = true := by
  decide +kernel

def tilt3389 : ℕ × List Task := (3389, [(364,15), (417,16), (418,16), (419,16)])

theorem tilt3389_accepted : groupCheck tilt3389 = true := by
  decide +kernel

def tilt3390 : ℕ × List Task := (3390, [(339,14), (362,15), (363,15), (365,15), (420,16), (432,17)])

theorem tilt3390_accepted : groupCheck tilt3390 = true := by
  decide +kernel

def tilt3391 : ℕ × List Task := (3391, [(342,14), (366,15), (367,15), (421,16), (423,16), (425,16)])

theorem tilt3391_accepted : groupCheck tilt3391 = true := by
  decide +kernel

def tilt3392 : ℕ × List Task := (3392, [(341,14), (343,14), (368,15), (422,16), (424,16)])

theorem tilt3392_accepted : groupCheck tilt3392 = true := by
  decide +kernel

def tilt3393 : ℕ × List Task := (3393, [(345,14), (346,14), (347,14), (369,15), (426,16)])

theorem tilt3393_accepted : groupCheck tilt3393 = true := by
  decide +kernel

def tilt3394 : ℕ × List Task := (3394, [(427,16), (428,16)])

theorem tilt3394_accepted : groupCheck tilt3394 = true := by
  decide +kernel

def tilt3395 : ℕ × List Task := (3395, [(348,14), (349,14), (350,14), (430,16)])

theorem tilt3395_accepted : groupCheck tilt3395 = true := by
  decide +kernel

def tilt3396 : ℕ × List Task := (3396, [(351,14), (370,14), (371,14), (372,14), (375,15), (376,15), (431,16)])

theorem tilt3396_accepted : groupCheck tilt3396 = true := by
  decide +kernel

def tilt3397 : ℕ × List Task := (3397, [(377,15), (378,15), (379,15), (435,16)])

theorem tilt3397_accepted : groupCheck tilt3397 = true := by
  decide +kernel

def tilt3398 : ℕ × List Task := (3398, [(373,14), (374,14), (380,15), (434,16), (437,16), (449,17)])

theorem tilt3398_accepted : groupCheck tilt3398 = true := by
  decide +kernel

def tilt3399 : ℕ × List Task := (3399, [(436,16), (438,16), (439,16), (440,16), (441,16), (442,16), (450,17)])

theorem tilt3399_accepted : groupCheck tilt3399 = true := by
  decide +kernel

def tilt3400 : ℕ × List Task := (3400, [(443,16), (451,17), (453,17)])

theorem tilt3400_accepted : groupCheck tilt3400 = true := by
  decide +kernel

def tilt3401 : ℕ × List Task := (3401, [(381,14), (384,15), (385,15), (444,16), (445,16), (452,17), (454,17), (455,17)])

theorem tilt3401_accepted : groupCheck tilt3401 = true := by
  decide +kernel

def tilt3402 : ℕ × List Task := (3402, [(386,15), (387,15), (446,16), (456,17), (457,17)])

theorem tilt3402_accepted : groupCheck tilt3402 = true := by
  decide +kernel

def tilt3403 : ℕ × List Task := (3403, [(382,14), (388,15), (389,15), (391,15), (447,16), (458,17), (460,17)])

theorem tilt3403_accepted : groupCheck tilt3403 = true := by
  decide +kernel

def block18 : List (ℕ × List Task) := [tilt3363, tilt3364, tilt3365, tilt3366, tilt3367, tilt3368, tilt3369, tilt3370, tilt3371, tilt3372, tilt3373, tilt3374, tilt3375, tilt3376, tilt3377, tilt3378, tilt3379, tilt3380, tilt3382, tilt3383, tilt3384, tilt3385, tilt3386, tilt3387, tilt3388, tilt3389, tilt3390, tilt3391, tilt3392, tilt3393, tilt3394, tilt3395, tilt3396, tilt3397, tilt3398, tilt3399, tilt3400, tilt3401, tilt3402, tilt3403]

theorem block18_accepted : block18.all groupCheck = true := by
  simp only [block18, List.all_cons, List.all_nil, tilt3363_accepted, tilt3364_accepted, tilt3365_accepted, tilt3366_accepted, tilt3367_accepted, tilt3368_accepted, tilt3369_accepted, tilt3370_accepted, tilt3371_accepted, tilt3372_accepted, tilt3373_accepted, tilt3374_accepted, tilt3375_accepted, tilt3376_accepted, tilt3377_accepted, tilt3378_accepted, tilt3379_accepted, tilt3380_accepted, tilt3382_accepted, tilt3383_accepted, tilt3384_accepted, tilt3385_accepted, tilt3386_accepted, tilt3387_accepted, tilt3388_accepted, tilt3389_accepted, tilt3390_accepted, tilt3391_accepted, tilt3392_accepted, tilt3393_accepted, tilt3394_accepted, tilt3395_accepted, tilt3396_accepted, tilt3397_accepted, tilt3398_accepted, tilt3399_accepted, tilt3400_accepted, tilt3401_accepted, tilt3402_accepted, tilt3403_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
