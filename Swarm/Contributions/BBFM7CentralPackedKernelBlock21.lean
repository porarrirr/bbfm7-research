import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 21, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3487 : ℕ × List Task := (3487, [(276,13), (277,13), (278,13)])

theorem tilt3487_accepted : groupCheck tilt3487 = true := by
  decide +kernel

def tilt3488 : ℕ × List Task := (3488, [(280,13), (281,13), (288,12)])

theorem tilt3488_accepted : groupCheck tilt3488 = true := by
  decide +kernel

def tilt3489 : ℕ × List Task := (3489, [(279,13), (289,12)])

theorem tilt3489_accepted : groupCheck tilt3489 = true := by
  decide +kernel

def tilt3490 : ℕ × List Task := (3490, [(282,13), (283,13), (284,13), (285,13), (286,13)])

theorem tilt3490_accepted : groupCheck tilt3490 = true := by
  decide +kernel

def tilt3491 : ℕ × List Task := (3491, [(287,13), (290,12), (291,12), (293,12)])

theorem tilt3491_accepted : groupCheck tilt3491 = true := by
  decide +kernel

def tilt3492 : ℕ × List Task := (3492, [(292,12), (294,12), (314,12)])

theorem tilt3492_accepted : groupCheck tilt3492 = true := by
  decide +kernel

def tilt3493 : ℕ × List Task := (3493, [(295,12), (297,12)])

theorem tilt3493_accepted : groupCheck tilt3493 = true := by
  decide +kernel

def tilt3494 : ℕ × List Task := (3494, [(296,12), (298,12), (328,13)])

theorem tilt3494_accepted : groupCheck tilt3494 = true := by
  decide +kernel

def tilt3495 : ℕ × List Task := (3495, [(299,12), (300,12), (332,13), (400,14), (401,14)])

theorem tilt3495_accepted : groupCheck tilt3495 = true := by
  decide +kernel

def tilt3496 : ℕ × List Task := (3496, [(301,12), (302,12), (304,12), (337,13), (403,14), (405,14)])

theorem tilt3496_accepted : groupCheck tilt3496 = true := by
  decide +kernel

def tilt3497 : ℕ × List Task := (3497, [(303,12), (305,12), (336,13), (338,13)])

theorem tilt3497_accepted : groupCheck tilt3497 = true := by
  decide +kernel

def tilt3498 : ℕ × List Task := (3498, [(306,12), (307,12), (340,13), (408,14), (409,14), (411,14)])

theorem tilt3498_accepted : groupCheck tilt3498 = true := by
  decide +kernel

def tilt3499 : ℕ × List Task := (3499, [(308,12), (416,14), (432,15)])

theorem tilt3499_accepted : groupCheck tilt3499 = true := by
  decide +kernel

def tilt3500 : ℕ × List Task := (3500, [(309,12), (344,13), (417,14), (418,14), (419,14)])

theorem tilt3500_accepted : groupCheck tilt3500 = true := by
  decide +kernel

def tilt3501 : ℕ × List Task := (3501, [(310,12), (311,12), (312,12), (313,12), (420,14), (421,14), (423,14)])

theorem tilt3501_accepted : groupCheck tilt3501 = true := by
  decide +kernel

def tilt3502 : ℕ × List Task := (3502, [(315,12), (422,14), (424,14), (425,14)])

theorem tilt3502_accepted : groupCheck tilt3502 = true := by
  decide +kernel

def tilt3503 : ℕ × List Task := (3503, [(316,12), (317,12), (426,14), (427,14)])

theorem tilt3503_accepted : groupCheck tilt3503 = true := by
  decide +kernel

def tilt3504 : ℕ × List Task := (3504, [(318,12), (319,12), (320,12), (321,12), (353,13), (354,13), (428,14)])

theorem tilt3504_accepted : groupCheck tilt3504 = true := by
  decide +kernel

def tilt3505 : ℕ × List Task := (3505, [(352,13), (355,13), (356,13), (430,14), (431,14)])

theorem tilt3505_accepted : groupCheck tilt3505 = true := by
  decide +kernel

def tilt3506 : ℕ × List Task := (3506, [(322,12), (323,12), (357,13), (358,13), (359,13), (360,13), (361,13), (435,14), (449,15)])

theorem tilt3506_accepted : groupCheck tilt3506 = true := by
  decide +kernel

def tilt3507 : ℕ × List Task := (3507, [(326,12), (434,14), (437,14), (450,15), (451,15)])

theorem tilt3507_accepted : groupCheck tilt3507 = true := by
  decide +kernel

def tilt3508 : ℕ × List Task := (3508, [(325,12), (327,12), (362,13), (363,13), (364,13), (365,13), (436,14), (438,14), (439,14), (440,14), (441,14), (442,14), (452,15), (453,15)])

theorem tilt3508_accepted : groupCheck tilt3508 = true := by
  decide +kernel

def tilt3509 : ℕ × List Task := (3509, [(324,12), (329,12), (330,12), (366,13), (367,13), (443,14), (454,15), (455,15), (456,15)])

theorem tilt3509_accepted : groupCheck tilt3509 = true := by
  decide +kernel

def tilt3510 : ℕ × List Task := (3510, [(333,12), (368,13), (444,14), (445,14), (457,15)])

theorem tilt3510_accepted : groupCheck tilt3510 = true := by
  decide +kernel

def tilt3511 : ℕ × List Task := (3511, [(331,12), (334,12), (335,12), (369,13), (446,14), (458,15), (459,15), (460,15), (461,15), (462,15), (463,15), (464,15)])

theorem tilt3511_accepted : groupCheck tilt3511 = true := by
  decide +kernel

def tilt3512 : ℕ × List Task := (3512, [(447,14), (465,15), (466,15)])

theorem tilt3512_accepted : groupCheck tilt3512 = true := by
  decide +kernel

def tilt3513 : ℕ × List Task := (3513, [(339,12), (467,15), (468,15), (469,15), (470,15), (471,15), (472,15), (473,15)])

theorem tilt3513_accepted : groupCheck tilt3513 = true := by
  decide +kernel

def tilt3514 : ℕ × List Task := (3514, [(341,12), (342,12), (343,12), (370,12), (375,13), (376,13), (474,15), (475,15)])

theorem tilt3514_accepted : groupCheck tilt3514 = true := by
  decide +kernel

def tilt3515 : ℕ × List Task := (3515, [(345,12), (346,12), (347,12), (371,12), (372,12), (377,13), (378,13), (379,13), (476,15), (477,15)])

theorem tilt3515_accepted : groupCheck tilt3515 = true := by
  decide +kernel

def tilt3516 : ℕ × List Task := (3516, [(373,12), (374,12), (380,13), (478,15), (481,15)])

theorem tilt3516_accepted : groupCheck tilt3516 = true := by
  decide +kernel

def tilt3517 : ℕ × List Task := (3517, [(348,12), (349,12), (350,12), (479,15), (480,15)])

theorem tilt3517_accepted : groupCheck tilt3517 = true := by
  decide +kernel

def tilt3518 : ℕ × List Task := (3518, [(351,12), (384,13), (482,15), (483,15)])

theorem tilt3518_accepted : groupCheck tilt3518 = true := by
  decide +kernel

def tilt3519 : ℕ × List Task := (3519, [(381,12), (385,13), (484,15), (485,15), (486,15)])

theorem tilt3519_accepted : groupCheck tilt3519 = true := by
  decide +kernel

def tilt3520 : ℕ × List Task := (3520, [(386,13), (387,13)])

theorem tilt3520_accepted : groupCheck tilt3520 = true := by
  decide +kernel

def tilt3521 : ℕ × List Task := (3521, [(382,12), (388,13), (389,13), (391,13), (487,14)])

theorem tilt3521_accepted : groupCheck tilt3521 = true := by
  decide +kernel

def tilt3522 : ℕ × List Task := (3522, [(383,12), (390,13), (395,13), (488,14), (489,14), (490,14)])

theorem tilt3522_accepted : groupCheck tilt3522 = true := by
  decide +kernel

def tilt3523 : ℕ × List Task := (3523, [(392,13), (393,13), (396,13), (397,13), (492,14), (494,14)])

theorem tilt3523_accepted : groupCheck tilt3523 = true := by
  decide +kernel

def tilt3524 : ℕ × List Task := (3524, [(394,13), (398,13), (491,14), (493,14)])

theorem tilt3524_accepted : groupCheck tilt3524 = true := by
  decide +kernel

def tilt3525 : ℕ × List Task := (3525, [(399,13), (495,14), (496,14), (497,14)])

theorem tilt3525_accepted : groupCheck tilt3525 = true := by
  decide +kernel

def tilt3526 : ℕ × List Task := (3526, [(402,13), (404,13), (498,14), (499,14), (500,14), (501,14), (502,14)])

theorem tilt3526_accepted : groupCheck tilt3526 = true := by
  decide +kernel

def block21 : List (ℕ × List Task) := [tilt3487, tilt3488, tilt3489, tilt3490, tilt3491, tilt3492, tilt3493, tilt3494, tilt3495, tilt3496, tilt3497, tilt3498, tilt3499, tilt3500, tilt3501, tilt3502, tilt3503, tilt3504, tilt3505, tilt3506, tilt3507, tilt3508, tilt3509, tilt3510, tilt3511, tilt3512, tilt3513, tilt3514, tilt3515, tilt3516, tilt3517, tilt3518, tilt3519, tilt3520, tilt3521, tilt3522, tilt3523, tilt3524, tilt3525, tilt3526]

theorem block21_accepted : block21.all groupCheck = true := by
  simp only [block21, List.all_cons, List.all_nil, tilt3487_accepted, tilt3488_accepted, tilt3489_accepted, tilt3490_accepted, tilt3491_accepted, tilt3492_accepted, tilt3493_accepted, tilt3494_accepted, tilt3495_accepted, tilt3496_accepted, tilt3497_accepted, tilt3498_accepted, tilt3499_accepted, tilt3500_accepted, tilt3501_accepted, tilt3502_accepted, tilt3503_accepted, tilt3504_accepted, tilt3505_accepted, tilt3506_accepted, tilt3507_accepted, tilt3508_accepted, tilt3509_accepted, tilt3510_accepted, tilt3511_accepted, tilt3512_accepted, tilt3513_accepted, tilt3514_accepted, tilt3515_accepted, tilt3516_accepted, tilt3517_accepted, tilt3518_accepted, tilt3519_accepted, tilt3520_accepted, tilt3521_accepted, tilt3522_accepted, tilt3523_accepted, tilt3524_accepted, tilt3525_accepted, tilt3526_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
