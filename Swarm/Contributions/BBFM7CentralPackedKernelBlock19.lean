import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 19, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3404 : ℕ × List Task := (3404, [(383,14), (390,15), (459,17), (461,17), (462,17), (463,17), (464,17)])

theorem tilt3404_accepted : groupCheck tilt3404 = true := by
  decide +kernel

def tilt3405 : ℕ × List Task := (3405, [(392,15), (393,15), (395,15), (465,17), (466,17)])

theorem tilt3405_accepted : groupCheck tilt3405 = true := by
  decide +kernel

def tilt3406 : ℕ × List Task := (3406, [(256,14), (396,15), (467,17), (468,17), (469,17), (470,17), (471,17), (472,17), (473,17)])

theorem tilt3406_accepted : groupCheck tilt3406 = true := by
  decide +kernel

def tilt3407 : ℕ × List Task := (3407, [(394,15), (397,15), (398,15), (474,17), (475,17)])

theorem tilt3407_accepted : groupCheck tilt3407 = true := by
  decide +kernel

def tilt3408 : ℕ × List Task := (3408, [(257,14), (399,15), (476,17), (477,17)])

theorem tilt3408_accepted : groupCheck tilt3408 = true := by
  decide +kernel

def tilt3409 : ℕ × List Task := (3409, [(258,14), (259,14), (402,15), (404,15), (478,17), (481,17)])

theorem tilt3409_accepted : groupCheck tilt3409 = true := by
  decide +kernel

def tilt3410 : ℕ × List Task := (3410, [(479,17), (480,17)])

theorem tilt3410_accepted : groupCheck tilt3410 = true := by
  decide +kernel

def tilt3411 : ℕ × List Task := (3411, [(260,14), (482,17), (483,17)])

theorem tilt3411_accepted : groupCheck tilt3411 = true := by
  decide +kernel

def tilt3412 : ℕ × List Task := (3412, [(261,14), (262,14), (406,15), (407,15), (412,15), (485,17), (486,17)])

theorem tilt3412_accepted : groupCheck tilt3412 = true := by
  decide +kernel

def tilt3413 : ℕ × List Task := (3413, [(263,14), (264,14), (410,15), (413,15), (484,17)])

theorem tilt3413_accepted : groupCheck tilt3413 = true := by
  decide +kernel

def tilt3414 : ℕ × List Task := (3414, [(265,14), (267,14), (414,15), (415,15), (487,16)])

theorem tilt3414_accepted : groupCheck tilt3414 = true := by
  decide +kernel

def tilt3415 : ℕ × List Task := (3415, [(266,14), (268,14), (488,16), (489,16), (490,16)])

theorem tilt3415_accepted : groupCheck tilt3415 = true := by
  decide +kernel

def tilt3416 : ℕ × List Task := (3416, [(269,14), (271,14), (433,16), (494,16)])

theorem tilt3416_accepted : groupCheck tilt3416 = true := by
  decide +kernel

def tilt3417 : ℕ × List Task := (3417, [(270,14), (272,14), (273,14), (491,16), (492,16), (493,16)])

theorem tilt3417_accepted : groupCheck tilt3417 = true := by
  decide +kernel

def tilt3418 : ℕ × List Task := (3418, [(274,14), (275,14), (495,16)])

theorem tilt3418_accepted : groupCheck tilt3418 = true := by
  decide +kernel

def tilt3419 : ℕ × List Task := (3419, [(276,14), (277,14), (278,14), (429,15), (496,16), (497,16), (498,16), (500,16)])

theorem tilt3419_accepted : groupCheck tilt3419 = true := by
  decide +kernel

def tilt3420 : ℕ × List Task := (3420, [(280,14), (499,16), (501,16), (502,16)])

theorem tilt3420_accepted : groupCheck tilt3420 = true := by
  decide +kernel

def tilt3421 : ℕ × List Task := (3421, [(279,14), (281,14), (503,16), (504,16), (505,16)])

theorem tilt3421_accepted : groupCheck tilt3421 = true := by
  decide +kernel

def tilt3422 : ℕ × List Task := (3422, [(288,13), (448,16), (506,16), (507,16), (508,16)])

theorem tilt3422_accepted : groupCheck tilt3422 = true := by
  decide +kernel

def tilt3423 : ℕ × List Task := (3423, [(282,14), (283,14), (284,14), (285,14), (286,14), (289,13), (509,16), (510,16)])

theorem tilt3423_accepted : groupCheck tilt3423 = true := by
  decide +kernel

def tilt3424 : ℕ × List Task := (3424, [(287,14), (291,13), (293,13), (511,16)])

theorem tilt3424_accepted : groupCheck tilt3424 = true := by
  decide +kernel

def tilt3425 : ℕ × List Task := (3425, [(290,13), (292,13)])

theorem tilt3425_accepted : groupCheck tilt3425 = true := by
  decide +kernel

def tilt3426 : ℕ × List Task := (3426, [(294,13)])

theorem tilt3426_accepted : groupCheck tilt3426 = true := by
  decide +kernel

def tilt3427 : ℕ × List Task := (3427, [(295,13), (297,13), (314,13)])

theorem tilt3427_accepted : groupCheck tilt3427 = true := by
  decide +kernel

def tilt3428 : ℕ × List Task := (3428, [(296,13), (298,13)])

theorem tilt3428_accepted : groupCheck tilt3428 = true := by
  decide +kernel

def tilt3429 : ℕ × List Task := (3429, [(299,13), (300,13)])

theorem tilt3429_accepted : groupCheck tilt3429 = true := by
  decide +kernel

def tilt3430 : ℕ × List Task := (3430, [(301,13), (302,13), (304,13), (328,14)])

theorem tilt3430_accepted : groupCheck tilt3430 = true := by
  decide +kernel

def tilt3431 : ℕ × List Task := (3431, [(303,13), (305,13)])

theorem tilt3431_accepted : groupCheck tilt3431 = true := by
  decide +kernel

def tilt3432 : ℕ × List Task := (3432, [(306,13), (307,13), (332,14)])

theorem tilt3432_accepted : groupCheck tilt3432 = true := by
  decide +kernel

def tilt3433 : ℕ × List Task := (3433, [(308,13), (337,14)])

theorem tilt3433_accepted : groupCheck tilt3433 = true := by
  decide +kernel

def tilt3434 : ℕ × List Task := (3434, [(309,13), (336,14), (338,14)])

theorem tilt3434_accepted : groupCheck tilt3434 = true := by
  decide +kernel

def tilt3435 : ℕ × List Task := (3435, [(310,13), (311,13), (312,13), (313,13), (340,14)])

theorem tilt3435_accepted : groupCheck tilt3435 = true := by
  decide +kernel

def tilt3437 : ℕ × List Task := (3437, [(315,13), (316,13), (317,13), (344,14), (400,15), (401,15), (403,15)])

theorem tilt3437_accepted : groupCheck tilt3437 = true := by
  decide +kernel

def tilt3438 : ℕ × List Task := (3438, [(318,13), (319,13), (405,15)])

theorem tilt3438_accepted : groupCheck tilt3438 = true := by
  decide +kernel

def tilt3439 : ℕ × List Task := (3439, [(320,13), (321,13)])

theorem tilt3439_accepted : groupCheck tilt3439 = true := by
  decide +kernel

def tilt3440 : ℕ × List Task := (3440, [(408,15), (409,15), (411,15)])

theorem tilt3440_accepted : groupCheck tilt3440 = true := by
  decide +kernel

def tilt3441 : ℕ × List Task := (3441, [(322,13), (323,13), (353,14), (416,15)])

theorem tilt3441_accepted : groupCheck tilt3441 = true := by
  decide +kernel

def tilt3442 : ℕ × List Task := (3442, [(326,13), (352,14), (354,14), (417,15), (418,15), (419,15), (432,16)])

theorem tilt3442_accepted : groupCheck tilt3442 = true := by
  decide +kernel

def tilt3443 : ℕ × List Task := (3443, [(325,13), (327,13), (355,14), (356,14), (420,15)])

theorem tilt3443_accepted : groupCheck tilt3443 = true := by
  decide +kernel

def tilt3444 : ℕ × List Task := (3444, [(324,13), (329,13), (330,13), (357,14), (358,14), (359,14), (360,14), (361,14), (421,15), (423,15), (424,15), (425,15)])

theorem tilt3444_accepted : groupCheck tilt3444 = true := by
  decide +kernel

def block19 : List (ℕ × List Task) := [tilt3404, tilt3405, tilt3406, tilt3407, tilt3408, tilt3409, tilt3410, tilt3411, tilt3412, tilt3413, tilt3414, tilt3415, tilt3416, tilt3417, tilt3418, tilt3419, tilt3420, tilt3421, tilt3422, tilt3423, tilt3424, tilt3425, tilt3426, tilt3427, tilt3428, tilt3429, tilt3430, tilt3431, tilt3432, tilt3433, tilt3434, tilt3435, tilt3437, tilt3438, tilt3439, tilt3440, tilt3441, tilt3442, tilt3443, tilt3444]

theorem block19_accepted : block19.all groupCheck = true := by
  simp only [block19, List.all_cons, List.all_nil, tilt3404_accepted, tilt3405_accepted, tilt3406_accepted, tilt3407_accepted, tilt3408_accepted, tilt3409_accepted, tilt3410_accepted, tilt3411_accepted, tilt3412_accepted, tilt3413_accepted, tilt3414_accepted, tilt3415_accepted, tilt3416_accepted, tilt3417_accepted, tilt3418_accepted, tilt3419_accepted, tilt3420_accepted, tilt3421_accepted, tilt3422_accepted, tilt3423_accepted, tilt3424_accepted, tilt3425_accepted, tilt3426_accepted, tilt3427_accepted, tilt3428_accepted, tilt3429_accepted, tilt3430_accepted, tilt3431_accepted, tilt3432_accepted, tilt3433_accepted, tilt3434_accepted, tilt3435_accepted, tilt3437_accepted, tilt3438_accepted, tilt3439_accepted, tilt3440_accepted, tilt3441_accepted, tilt3442_accepted, tilt3443_accepted, tilt3444_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
