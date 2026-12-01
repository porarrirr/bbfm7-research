import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 22, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3527 : ℕ × List Task := (3527, [(503,14), (504,14), (505,14)])

theorem tilt3527_accepted : groupCheck tilt3527 = true := by
  decide +kernel

def tilt3528 : ℕ × List Task := (3528, [(406,13), (407,13), (412,13), (506,14), (507,14), (508,14)])

theorem tilt3528_accepted : groupCheck tilt3528 = true := by
  decide +kernel

def tilt3529 : ℕ × List Task := (3529, [(410,13), (413,13), (433,14), (509,14), (510,14)])

theorem tilt3529_accepted : groupCheck tilt3529 = true := by
  decide +kernel

def tilt3530 : ℕ × List Task := (3530, [(414,13), (415,13), (511,14)])

theorem tilt3530_accepted : groupCheck tilt3530 = true := by
  decide +kernel

def tilt3534 : ℕ × List Task := (3534, [(429,13)])

theorem tilt3534_accepted : groupCheck tilt3534 = true := by
  decide +kernel

def tilt3535 : ℕ × List Task := (3535, [(448,14)])

theorem tilt3535_accepted : groupCheck tilt3535 = true := by
  decide +kernel

def tilt3553 : ℕ × List Task := (3553, [(256,12)])

theorem tilt3553_accepted : groupCheck tilt3553 = true := by
  decide +kernel

def tilt3555 : ℕ × List Task := (3555, [(257,12), (259,12)])

theorem tilt3555_accepted : groupCheck tilt3555 = true := by
  decide +kernel

def tilt3556 : ℕ × List Task := (3556, [(258,12)])

theorem tilt3556_accepted : groupCheck tilt3556 = true := by
  decide +kernel

def tilt3558 : ℕ × List Task := (3558, [(260,12), (263,12)])

theorem tilt3558_accepted : groupCheck tilt3558 = true := by
  decide +kernel

def tilt3559 : ℕ × List Task := (3559, [(261,12), (262,12), (265,12)])

theorem tilt3559_accepted : groupCheck tilt3559 = true := by
  decide +kernel

def tilt3560 : ℕ × List Task := (3560, [(264,12), (267,12), (268,12), (400,13), (401,13)])

theorem tilt3560_accepted : groupCheck tilt3560 = true := by
  decide +kernel

def tilt3561 : ℕ × List Task := (3561, [(266,12), (269,12), (271,12), (403,13), (405,13)])

theorem tilt3561_accepted : groupCheck tilt3561 = true := by
  decide +kernel

def tilt3562 : ℕ × List Task := (3562, [(270,12), (272,12), (273,12), (274,12), (275,12), (411,13), (432,14)])

theorem tilt3562_accepted : groupCheck tilt3562 = true := by
  decide +kernel

def tilt3563 : ℕ × List Task := (3563, [(408,13), (409,13), (416,13)])

theorem tilt3563_accepted : groupCheck tilt3563 = true := by
  decide +kernel

def tilt3564 : ℕ × List Task := (3564, [(276,12), (277,12), (278,12), (288,11), (289,11), (417,13), (418,13), (419,13)])

theorem tilt3564_accepted : groupCheck tilt3564 = true := by
  decide +kernel

def tilt3565 : ℕ × List Task := (3565, [(279,12), (280,12), (281,12), (314,11), (328,12), (420,13), (421,13), (423,13)])

theorem tilt3565_accepted : groupCheck tilt3565 = true := by
  decide +kernel

def tilt3566 : ℕ × List Task := (3566, [(282,12), (283,12), (284,12), (285,12), (286,12), (290,11), (291,11), (293,11), (332,12), (422,13), (424,13), (425,13)])

theorem tilt3566_accepted : groupCheck tilt3566 = true := by
  decide +kernel

def tilt3567 : ℕ × List Task := (3567, [(287,12), (292,11), (294,11), (337,12), (426,13), (427,13)])

theorem tilt3567_accepted : groupCheck tilt3567 = true := by
  decide +kernel

def tilt3568 : ℕ × List Task := (3568, [(295,11), (297,11), (336,12), (338,12), (428,13), (449,14)])

theorem tilt3568_accepted : groupCheck tilt3568 = true := by
  decide +kernel

def tilt3569 : ℕ × List Task := (3569, [(296,11), (298,11), (340,12), (430,13), (431,13), (450,14), (451,14)])

theorem tilt3569_accepted : groupCheck tilt3569 = true := by
  decide +kernel

def tilt3570 : ℕ × List Task := (3570, [(299,11), (300,11), (434,13), (435,13), (437,13), (452,14), (453,14)])

theorem tilt3570_accepted : groupCheck tilt3570 = true := by
  decide +kernel

def tilt3571 : ℕ × List Task := (3571, [(301,11), (302,11), (304,11), (344,12), (436,13), (438,13), (439,13), (440,13), (441,13), (442,13), (454,14), (455,14), (456,14)])

theorem tilt3571_accepted : groupCheck tilt3571 = true := by
  decide +kernel

def tilt3572 : ℕ × List Task := (3572, [(303,11), (305,11), (443,13), (457,14)])

theorem tilt3572_accepted : groupCheck tilt3572 = true := by
  decide +kernel

def tilt3573 : ℕ × List Task := (3573, [(306,11), (307,11), (308,11), (444,13), (445,13), (458,14), (459,14), (460,14), (461,14), (462,14), (463,14), (464,14)])

theorem tilt3573_accepted : groupCheck tilt3573 = true := by
  decide +kernel

def tilt3574 : ℕ × List Task := (3574, [(309,11), (353,12), (354,12), (446,13), (465,14), (466,14)])

theorem tilt3574_accepted : groupCheck tilt3574 = true := by
  decide +kernel

def tilt3575 : ℕ × List Task := (3575, [(310,11), (311,11), (312,11), (313,11), (352,12), (355,12), (356,12), (447,13), (467,14), (468,14), (469,14), (470,14), (471,14), (472,14), (473,14)])

theorem tilt3575_accepted : groupCheck tilt3575 = true := by
  decide +kernel

def tilt3576 : ℕ × List Task := (3576, [(315,11), (357,12), (358,12), (359,12), (360,12), (361,12), (474,14), (475,14), (476,14)])

theorem tilt3576_accepted : groupCheck tilt3576 = true := by
  decide +kernel

def tilt3577 : ℕ × List Task := (3577, [(316,11), (317,11), (477,14)])

theorem tilt3577_accepted : groupCheck tilt3577 = true := by
  decide +kernel

def tilt3578 : ℕ × List Task := (3578, [(318,11), (319,11), (320,11), (321,11), (362,12), (363,12), (364,12), (365,12), (478,14), (480,14), (481,14)])

theorem tilt3578_accepted : groupCheck tilt3578 = true := by
  decide +kernel

def tilt3579 : ℕ × List Task := (3579, [(366,12), (367,12), (368,12), (479,14), (482,14), (483,14)])

theorem tilt3579_accepted : groupCheck tilt3579 = true := by
  decide +kernel

def tilt3580 : ℕ × List Task := (3580, [(322,11), (323,11), (369,12), (484,14), (485,14), (486,14)])

theorem tilt3580_accepted : groupCheck tilt3580 = true := by
  decide +kernel

def tilt3581 : ℕ × List Task := (3581, [(325,11), (326,11), (327,11)])

theorem tilt3581_accepted : groupCheck tilt3581 = true := by
  decide +kernel

def tilt3582 : ℕ × List Task := (3582, [(324,11), (329,11)])

theorem tilt3582_accepted : groupCheck tilt3582 = true := by
  decide +kernel

def tilt3583 : ℕ × List Task := (3583, [(330,11), (375,12), (376,12), (487,13)])

theorem tilt3583_accepted : groupCheck tilt3583 = true := by
  decide +kernel

def tilt3584 : ℕ × List Task := (3584, [(331,11), (333,11), (334,11), (335,11), (370,11), (377,12), (378,12), (379,12), (488,13), (489,13), (490,13)])

theorem tilt3584_accepted : groupCheck tilt3584 = true := by
  decide +kernel

def tilt3585 : ℕ × List Task := (3585, [(371,11), (372,11), (380,12), (491,13), (492,13), (493,13), (494,13)])

theorem tilt3585_accepted : groupCheck tilt3585 = true := by
  decide +kernel

def tilt3586 : ℕ × List Task := (3586, [(339,11), (373,11), (374,11), (495,13), (496,13)])

theorem tilt3586_accepted : groupCheck tilt3586 = true := by
  decide +kernel

def tilt3587 : ℕ × List Task := (3587, [(341,11), (342,11), (343,11), (384,12), (497,13), (498,13), (499,13), (500,13), (501,13), (502,13)])

theorem tilt3587_accepted : groupCheck tilt3587 = true := by
  decide +kernel

def tilt3588 : ℕ × List Task := (3588, [(345,11), (346,11), (347,11), (385,12), (503,13), (504,13), (505,13)])

theorem tilt3588_accepted : groupCheck tilt3588 = true := by
  decide +kernel

def block22 : List (ℕ × List Task) := [tilt3527, tilt3528, tilt3529, tilt3530, tilt3534, tilt3535, tilt3553, tilt3555, tilt3556, tilt3558, tilt3559, tilt3560, tilt3561, tilt3562, tilt3563, tilt3564, tilt3565, tilt3566, tilt3567, tilt3568, tilt3569, tilt3570, tilt3571, tilt3572, tilt3573, tilt3574, tilt3575, tilt3576, tilt3577, tilt3578, tilt3579, tilt3580, tilt3581, tilt3582, tilt3583, tilt3584, tilt3585, tilt3586, tilt3587, tilt3588]

theorem block22_accepted : block22.all groupCheck = true := by
  simp only [block22, List.all_cons, List.all_nil, tilt3527_accepted, tilt3528_accepted, tilt3529_accepted, tilt3530_accepted, tilt3534_accepted, tilt3535_accepted, tilt3553_accepted, tilt3555_accepted, tilt3556_accepted, tilt3558_accepted, tilt3559_accepted, tilt3560_accepted, tilt3561_accepted, tilt3562_accepted, tilt3563_accepted, tilt3564_accepted, tilt3565_accepted, tilt3566_accepted, tilt3567_accepted, tilt3568_accepted, tilt3569_accepted, tilt3570_accepted, tilt3571_accepted, tilt3572_accepted, tilt3573_accepted, tilt3574_accepted, tilt3575_accepted, tilt3576_accepted, tilt3577_accepted, tilt3578_accepted, tilt3579_accepted, tilt3580_accepted, tilt3581_accepted, tilt3582_accepted, tilt3583_accepted, tilt3584_accepted, tilt3585_accepted, tilt3586_accepted, tilt3587_accepted, tilt3588_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
