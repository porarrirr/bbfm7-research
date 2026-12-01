import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 20, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3445 : ℕ × List Task := (3445, [(333,13), (422,15)])

theorem tilt3445_accepted : groupCheck tilt3445 = true := by
  decide +kernel

def tilt3446 : ℕ × List Task := (3446, [(331,13), (334,13), (335,13), (362,14), (363,14), (364,14), (365,14), (426,15), (427,15)])

theorem tilt3446_accepted : groupCheck tilt3446 = true := by
  decide +kernel

def tilt3447 : ℕ × List Task := (3447, [(366,14), (367,14), (428,15)])

theorem tilt3447_accepted : groupCheck tilt3447 = true := by
  decide +kernel

def tilt3448 : ℕ × List Task := (3448, [(339,13), (368,14), (430,15), (431,15)])

theorem tilt3448_accepted : groupCheck tilt3448 = true := by
  decide +kernel

def tilt3449 : ℕ × List Task := (3449, [(342,13), (369,14), (435,15)])

theorem tilt3449_accepted : groupCheck tilt3449 = true := by
  decide +kernel

def tilt3450 : ℕ × List Task := (3450, [(341,13), (343,13), (434,15), (437,15), (449,16)])

theorem tilt3450_accepted : groupCheck tilt3450 = true := by
  decide +kernel

def tilt3451 : ℕ × List Task := (3451, [(345,13), (346,13), (347,13), (436,15), (438,15), (439,15), (440,15), (441,15), (442,15), (450,16), (451,16)])

theorem tilt3451_accepted : groupCheck tilt3451 = true := by
  decide +kernel

def tilt3452 : ℕ × List Task := (3452, [(370,13), (375,14), (376,14), (443,15), (452,16), (453,16)])

theorem tilt3452_accepted : groupCheck tilt3452 = true := by
  decide +kernel

def tilt3453 : ℕ × List Task := (3453, [(348,13), (349,13), (350,13), (371,13), (372,13), (377,14), (378,14), (379,14), (444,15), (445,15), (454,16), (455,16), (456,16)])

theorem tilt3453_accepted : groupCheck tilt3453 = true := by
  decide +kernel

def tilt3454 : ℕ × List Task := (3454, [(351,13), (373,13), (374,13), (380,14), (446,15), (457,16)])

theorem tilt3454_accepted : groupCheck tilt3454 = true := by
  decide +kernel

def tilt3455 : ℕ × List Task := (3455, [(447,15), (458,16), (459,16), (460,16), (461,16), (462,16), (463,16), (464,16)])

theorem tilt3455_accepted : groupCheck tilt3455 = true := by
  decide +kernel

def tilt3456 : ℕ × List Task := (3456, [(465,16), (466,16)])

theorem tilt3456_accepted : groupCheck tilt3456 = true := by
  decide +kernel

def tilt3457 : ℕ × List Task := (3457, [(381,13), (384,14), (385,14), (467,16), (468,16), (469,16), (470,16), (471,16), (472,16), (473,16)])

theorem tilt3457_accepted : groupCheck tilt3457 = true := by
  decide +kernel

def tilt3458 : ℕ × List Task := (3458, [(386,14), (387,14), (474,16), (475,16)])

theorem tilt3458_accepted : groupCheck tilt3458 = true := by
  decide +kernel

def tilt3459 : ℕ × List Task := (3459, [(382,13), (388,14), (389,14), (391,14), (476,16), (477,16)])

theorem tilt3459_accepted : groupCheck tilt3459 = true := by
  decide +kernel

def tilt3460 : ℕ × List Task := (3460, [(383,13), (390,14), (478,16), (481,16)])

theorem tilt3460_accepted : groupCheck tilt3460 = true := by
  decide +kernel

def tilt3461 : ℕ × List Task := (3461, [(392,14), (393,14), (395,14), (479,16), (480,16)])

theorem tilt3461_accepted : groupCheck tilt3461 = true := by
  decide +kernel

def tilt3462 : ℕ × List Task := (3462, [(396,14), (397,14), (482,16), (483,16)])

theorem tilt3462_accepted : groupCheck tilt3462 = true := by
  decide +kernel

def tilt3463 : ℕ × List Task := (3463, [(394,14), (398,14), (485,16), (486,16)])

theorem tilt3463_accepted : groupCheck tilt3463 = true := by
  decide +kernel

def tilt3464 : ℕ × List Task := (3464, [(399,14), (484,16)])

theorem tilt3464_accepted : groupCheck tilt3464 = true := by
  decide +kernel

def tilt3465 : ℕ × List Task := (3465, [(402,14), (404,14), (487,15)])

theorem tilt3465_accepted : groupCheck tilt3465 = true := by
  decide +kernel

def tilt3466 : ℕ × List Task := (3466, [(488,15), (489,15), (490,15)])

theorem tilt3466_accepted : groupCheck tilt3466 = true := by
  decide +kernel

def tilt3467 : ℕ × List Task := (3467, [(406,14), (407,14), (412,14), (494,15)])

theorem tilt3467_accepted : groupCheck tilt3467 = true := by
  decide +kernel

def tilt3468 : ℕ × List Task := (3468, [(410,14), (413,14), (491,15), (492,15), (493,15)])

theorem tilt3468_accepted : groupCheck tilt3468 = true := by
  decide +kernel

def tilt3469 : ℕ × List Task := (3469, [(414,14), (415,14), (495,15)])

theorem tilt3469_accepted : groupCheck tilt3469 = true := by
  decide +kernel

def tilt3470 : ℕ × List Task := (3470, [(433,15), (496,15), (497,15), (498,15), (500,15)])

theorem tilt3470_accepted : groupCheck tilt3470 = true := by
  decide +kernel

def tilt3471 : ℕ × List Task := (3471, [(499,15), (501,15), (502,15)])

theorem tilt3471_accepted : groupCheck tilt3471 = true := by
  decide +kernel

def tilt3472 : ℕ × List Task := (3472, [(503,15), (504,15), (505,15)])

theorem tilt3472_accepted : groupCheck tilt3472 = true := by
  decide +kernel

def tilt3473 : ℕ × List Task := (3473, [(506,15), (507,15), (508,15)])

theorem tilt3473_accepted : groupCheck tilt3473 = true := by
  decide +kernel

def tilt3474 : ℕ × List Task := (3474, [(429,14), (509,15), (510,15)])

theorem tilt3474_accepted : groupCheck tilt3474 = true := by
  decide +kernel

def tilt3475 : ℕ × List Task := (3475, [(256,13), (511,15)])

theorem tilt3475_accepted : groupCheck tilt3475 = true := by
  decide +kernel

def tilt3476 : ℕ × List Task := (3476, [(448,15)])

theorem tilt3476_accepted : groupCheck tilt3476 = true := by
  decide +kernel

def tilt3477 : ℕ × List Task := (3477, [(257,13), (259,13)])

theorem tilt3477_accepted : groupCheck tilt3477 = true := by
  decide +kernel

def tilt3478 : ℕ × List Task := (3478, [(258,13)])

theorem tilt3478_accepted : groupCheck tilt3478 = true := by
  decide +kernel

def tilt3480 : ℕ × List Task := (3480, [(260,13)])

theorem tilt3480_accepted : groupCheck tilt3480 = true := by
  decide +kernel

def tilt3481 : ℕ × List Task := (3481, [(261,13), (262,13), (263,13)])

theorem tilt3481_accepted : groupCheck tilt3481 = true := by
  decide +kernel

def tilt3482 : ℕ × List Task := (3482, [(264,13), (265,13), (267,13)])

theorem tilt3482_accepted : groupCheck tilt3482 = true := by
  decide +kernel

def tilt3483 : ℕ × List Task := (3483, [(266,13), (268,13)])

theorem tilt3483_accepted : groupCheck tilt3483 = true := by
  decide +kernel

def tilt3484 : ℕ × List Task := (3484, [(269,13), (271,13)])

theorem tilt3484_accepted : groupCheck tilt3484 = true := by
  decide +kernel

def tilt3485 : ℕ × List Task := (3485, [(270,13), (272,13), (273,13), (274,13), (275,13)])

theorem tilt3485_accepted : groupCheck tilt3485 = true := by
  decide +kernel

def block20 : List (ℕ × List Task) := [tilt3445, tilt3446, tilt3447, tilt3448, tilt3449, tilt3450, tilt3451, tilt3452, tilt3453, tilt3454, tilt3455, tilt3456, tilt3457, tilt3458, tilt3459, tilt3460, tilt3461, tilt3462, tilt3463, tilt3464, tilt3465, tilt3466, tilt3467, tilt3468, tilt3469, tilt3470, tilt3471, tilt3472, tilt3473, tilt3474, tilt3475, tilt3476, tilt3477, tilt3478, tilt3480, tilt3481, tilt3482, tilt3483, tilt3484, tilt3485]

theorem block20_accepted : block20.all groupCheck = true := by
  simp only [block20, List.all_cons, List.all_nil, tilt3445_accepted, tilt3446_accepted, tilt3447_accepted, tilt3448_accepted, tilt3449_accepted, tilt3450_accepted, tilt3451_accepted, tilt3452_accepted, tilt3453_accepted, tilt3454_accepted, tilt3455_accepted, tilt3456_accepted, tilt3457_accepted, tilt3458_accepted, tilt3459_accepted, tilt3460_accepted, tilt3461_accepted, tilt3462_accepted, tilt3463_accepted, tilt3464_accepted, tilt3465_accepted, tilt3466_accepted, tilt3467_accepted, tilt3468_accepted, tilt3469_accepted, tilt3470_accepted, tilt3471_accepted, tilt3472_accepted, tilt3473_accepted, tilt3474_accepted, tilt3475_accepted, tilt3476_accepted, tilt3477_accepted, tilt3478_accepted, tilt3480_accepted, tilt3481_accepted, tilt3482_accepted, tilt3483_accepted, tilt3484_accepted, tilt3485_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
