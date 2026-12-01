import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 23, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3589 : ℕ × List Task := (3589, [(348,11), (349,11), (350,11), (381,11), (386,12), (387,12), (506,13), (507,13), (508,13)])

theorem tilt3589_accepted : groupCheck tilt3589 = true := by
  decide +kernel

def tilt3590 : ℕ × List Task := (3590, [(351,11), (388,12), (389,12), (391,12), (509,13), (510,13)])

theorem tilt3590_accepted : groupCheck tilt3590 = true := by
  decide +kernel

def tilt3591 : ℕ × List Task := (3591, [(382,11), (390,12), (395,12), (511,13)])

theorem tilt3591_accepted : groupCheck tilt3591 = true := by
  decide +kernel

def tilt3592 : ℕ × List Task := (3592, [(383,11), (392,12), (393,12), (396,12), (397,12)])

theorem tilt3592_accepted : groupCheck tilt3592 = true := by
  decide +kernel

def tilt3593 : ℕ × List Task := (3593, [(394,12), (398,12), (399,12)])

theorem tilt3593_accepted : groupCheck tilt3593 = true := by
  decide +kernel

def tilt3595 : ℕ × List Task := (3595, [(402,12), (404,12), (433,13)])

theorem tilt3595_accepted : groupCheck tilt3595 = true := by
  decide +kernel

def tilt3596 : ℕ × List Task := (3596, [(406,12), (407,12), (412,12)])

theorem tilt3596_accepted : groupCheck tilt3596 = true := by
  decide +kernel

def tilt3597 : ℕ × List Task := (3597, [(410,12), (413,12)])

theorem tilt3597_accepted : groupCheck tilt3597 = true := by
  decide +kernel

def tilt3598 : ℕ × List Task := (3598, [(414,12), (415,12)])

theorem tilt3598_accepted : groupCheck tilt3598 = true := by
  decide +kernel

def tilt3601 : ℕ × List Task := (3601, [(429,12), (448,13)])

theorem tilt3601_accepted : groupCheck tilt3601 = true := by
  decide +kernel

def tilt3633 : ℕ × List Task := (3633, [(432,13)])

theorem tilt3633_accepted : groupCheck tilt3633 = true := by
  decide +kernel

def tilt3634 : ℕ × List Task := (3634, [(400,12), (401,12), (403,12)])

theorem tilt3634_accepted : groupCheck tilt3634 = true := by
  decide +kernel

def tilt3635 : ℕ × List Task := (3635, [(405,12), (411,12)])

theorem tilt3635_accepted : groupCheck tilt3635 = true := by
  decide +kernel

def tilt3636 : ℕ × List Task := (3636, [(408,12), (409,12), (416,12), (417,12)])

theorem tilt3636_accepted : groupCheck tilt3636 = true := by
  decide +kernel

def tilt3637 : ℕ × List Task := (3637, [(418,12), (419,12), (423,12)])

theorem tilt3637_accepted : groupCheck tilt3637 = true := by
  decide +kernel

def tilt3638 : ℕ × List Task := (3638, [(420,12), (421,12), (422,12), (425,12), (449,13)])

theorem tilt3638_accepted : groupCheck tilt3638 = true := by
  decide +kernel

def tilt3639 : ℕ × List Task := (3639, [(424,12), (426,12), (427,12), (451,13)])

theorem tilt3639_accepted : groupCheck tilt3639 = true := by
  decide +kernel

def tilt3640 : ℕ × List Task := (3640, [(428,12), (450,13), (452,13), (453,13)])

theorem tilt3640_accepted : groupCheck tilt3640 = true := by
  decide +kernel

def tilt3641 : ℕ × List Task := (3641, [(430,12), (431,12), (454,13), (455,13), (456,13)])

theorem tilt3641_accepted : groupCheck tilt3641 = true := by
  decide +kernel

def tilt3642 : ℕ × List Task := (3642, [(434,12), (435,12), (437,12), (457,13)])

theorem tilt3642_accepted : groupCheck tilt3642 = true := by
  decide +kernel

def tilt3643 : ℕ × List Task := (3643, [(436,12), (438,12), (439,12), (440,12), (441,12), (442,12), (458,13), (459,13), (460,13), (461,13), (462,13), (463,13), (464,13)])

theorem tilt3643_accepted : groupCheck tilt3643 = true := by
  decide +kernel

def tilt3644 : ℕ × List Task := (3644, [(256,11), (443,12), (465,13), (466,13)])

theorem tilt3644_accepted : groupCheck tilt3644 = true := by
  decide +kernel

def tilt3645 : ℕ × List Task := (3645, [(444,12), (445,12), (467,13), (468,13), (469,13), (470,13), (471,13), (472,13), (473,13)])

theorem tilt3645_accepted : groupCheck tilt3645 = true := by
  decide +kernel

def tilt3646 : ℕ × List Task := (3646, [(257,11), (259,11), (446,12), (474,13), (475,13), (476,13)])

theorem tilt3646_accepted : groupCheck tilt3646 = true := by
  decide +kernel

def tilt3647 : ℕ × List Task := (3647, [(258,11), (328,11), (447,12), (477,13), (480,13)])

theorem tilt3647_accepted : groupCheck tilt3647 = true := by
  decide +kernel

def tilt3648 : ℕ × List Task := (3648, [(332,11), (478,13), (479,13), (481,13), (482,13), (483,13)])

theorem tilt3648_accepted : groupCheck tilt3648 = true := by
  decide +kernel

def tilt3649 : ℕ × List Task := (3649, [(260,11), (263,11), (314,10), (337,11), (484,13), (485,13), (486,13)])

theorem tilt3649_accepted : groupCheck tilt3649 = true := by
  decide +kernel

def tilt3650 : ℕ × List Task := (3650, [(261,11), (262,11), (265,11), (336,11), (338,11)])

theorem tilt3650_accepted : groupCheck tilt3650 = true := by
  decide +kernel

def tilt3651 : ℕ × List Task := (3651, [(264,11), (267,11), (268,11), (271,11), (340,11)])

theorem tilt3651_accepted : groupCheck tilt3651 = true := by
  decide +kernel

def tilt3652 : ℕ × List Task := (3652, [(266,11), (269,11), (270,11), (272,11), (273,11), (274,11), (275,11), (288,10), (289,10), (344,11)])

theorem tilt3652_accepted : groupCheck tilt3652 = true := by
  decide +kernel

def tilt3653 : ℕ × List Task := (3653, [(278,11), (487,12)])

theorem tilt3653_accepted : groupCheck tilt3653 = true := by
  decide +kernel

def tilt3654 : ℕ × List Task := (3654, [(276,11), (277,11), (279,11), (280,11), (281,11), (290,10), (291,10), (292,10), (293,10), (294,10), (488,12), (489,12), (490,12), (491,12)])

theorem tilt3654_accepted : groupCheck tilt3654 = true := by
  decide +kernel

def tilt3655 : ℕ × List Task := (3655, [(282,11), (283,11), (284,11), (285,11), (286,11), (295,10), (352,11), (353,11), (354,11), (492,12), (493,12), (494,12), (495,12), (496,12)])

theorem tilt3655_accepted : groupCheck tilt3655 = true := by
  decide +kernel

def tilt3656 : ℕ × List Task := (3656, [(287,11), (296,10), (297,10), (298,10), (355,11), (356,11), (497,12), (498,12), (499,12), (500,12), (501,12), (502,12)])

theorem tilt3656_accepted : groupCheck tilt3656 = true := by
  decide +kernel

def tilt3657 : ℕ × List Task := (3657, [(299,10), (300,10), (357,11), (358,11), (359,11), (360,11), (361,11), (503,12), (504,12), (505,12)])

theorem tilt3657_accepted : groupCheck tilt3657 = true := by
  decide +kernel

def tilt3658 : ℕ × List Task := (3658, [(301,10), (302,10), (304,10), (362,11), (363,11), (364,11), (365,11), (506,12), (507,12), (508,12)])

theorem tilt3658_accepted : groupCheck tilt3658 = true := by
  decide +kernel

def tilt3659 : ℕ × List Task := (3659, [(303,10), (305,10), (306,10), (307,10), (366,11), (367,11), (368,11), (509,12), (510,12)])

theorem tilt3659_accepted : groupCheck tilt3659 = true := by
  decide +kernel

def tilt3660 : ℕ × List Task := (3660, [(308,10), (369,11), (511,12)])

theorem tilt3660_accepted : groupCheck tilt3660 = true := by
  decide +kernel

def tilt3661 : ℕ × List Task := (3661, [(309,10)])

theorem tilt3661_accepted : groupCheck tilt3661 = true := by
  decide +kernel

def tilt3662 : ℕ × List Task := (3662, [(310,10), (311,10), (312,10), (313,10), (315,10)])

theorem tilt3662_accepted : groupCheck tilt3662 = true := by
  decide +kernel

def block23 : List (ℕ × List Task) := [tilt3589, tilt3590, tilt3591, tilt3592, tilt3593, tilt3595, tilt3596, tilt3597, tilt3598, tilt3601, tilt3633, tilt3634, tilt3635, tilt3636, tilt3637, tilt3638, tilt3639, tilt3640, tilt3641, tilt3642, tilt3643, tilt3644, tilt3645, tilt3646, tilt3647, tilt3648, tilt3649, tilt3650, tilt3651, tilt3652, tilt3653, tilt3654, tilt3655, tilt3656, tilt3657, tilt3658, tilt3659, tilt3660, tilt3661, tilt3662]

theorem block23_accepted : block23.all groupCheck = true := by
  simp only [block23, List.all_cons, List.all_nil, tilt3589_accepted, tilt3590_accepted, tilt3591_accepted, tilt3592_accepted, tilt3593_accepted, tilt3595_accepted, tilt3596_accepted, tilt3597_accepted, tilt3598_accepted, tilt3601_accepted, tilt3633_accepted, tilt3634_accepted, tilt3635_accepted, tilt3636_accepted, tilt3637_accepted, tilt3638_accepted, tilt3639_accepted, tilt3640_accepted, tilt3641_accepted, tilt3642_accepted, tilt3643_accepted, tilt3644_accepted, tilt3645_accepted, tilt3646_accepted, tilt3647_accepted, tilt3648_accepted, tilt3649_accepted, tilt3650_accepted, tilt3651_accepted, tilt3652_accepted, tilt3653_accepted, tilt3654_accepted, tilt3655_accepted, tilt3656_accepted, tilt3657_accepted, tilt3658_accepted, tilt3659_accepted, tilt3660_accepted, tilt3661_accepted, tilt3662_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
