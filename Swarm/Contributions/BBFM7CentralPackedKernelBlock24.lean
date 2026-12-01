import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 24, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3663 : ℕ × List Task := (3663, [(316,10), (317,10), (375,11), (376,11)])

theorem tilt3663_accepted : groupCheck tilt3663 = true := by
  decide +kernel

def tilt3664 : ℕ × List Task := (3664, [(318,10), (319,10), (320,10), (321,10), (377,11), (378,11), (379,11)])

theorem tilt3664_accepted : groupCheck tilt3664 = true := by
  decide +kernel

def tilt3665 : ℕ × List Task := (3665, [(323,10), (370,10), (372,10), (380,11)])

theorem tilt3665_accepted : groupCheck tilt3665 = true := by
  decide +kernel

def tilt3666 : ℕ × List Task := (3666, [(322,10), (371,10), (373,10)])

theorem tilt3666_accepted : groupCheck tilt3666 = true := by
  decide +kernel

def tilt3667 : ℕ × List Task := (3667, [(324,10), (325,10), (326,10), (327,10), (329,10), (374,10), (384,11)])

theorem tilt3667_accepted : groupCheck tilt3667 = true := by
  decide +kernel

def tilt3668 : ℕ × List Task := (3668, [(330,10), (385,11), (387,11)])

theorem tilt3668_accepted : groupCheck tilt3668 = true := by
  decide +kernel

def tilt3669 : ℕ × List Task := (3669, [(331,10), (333,10), (334,10), (335,10), (386,11), (388,11), (389,11), (391,11)])

theorem tilt3669_accepted : groupCheck tilt3669 = true := by
  decide +kernel

def tilt3670 : ℕ × List Task := (3670, [(381,10), (390,11), (395,11)])

theorem tilt3670_accepted : groupCheck tilt3670 = true := by
  decide +kernel

def tilt3671 : ℕ × List Task := (3671, [(339,10), (341,10), (343,10), (382,10), (392,11), (393,11), (396,11), (397,11), (432,12), (433,12)])

theorem tilt3671_accepted : groupCheck tilt3671 = true := by
  decide +kernel

def tilt3672 : ℕ × List Task := (3672, [(342,10), (345,10), (346,10), (347,10), (383,10), (394,11), (398,11), (399,11)])

theorem tilt3672_accepted : groupCheck tilt3672 = true := by
  decide +kernel

def tilt3673 : ℕ × List Task := (3673, [(348,10), (349,10), (350,10), (400,11), (401,11), (403,11)])

theorem tilt3673_accepted : groupCheck tilt3673 = true := by
  decide +kernel

def tilt3674 : ℕ × List Task := (3674, [(351,10), (402,11), (404,11), (405,11), (406,11), (407,11), (411,11), (412,11)])

theorem tilt3674_accepted : groupCheck tilt3674 = true := by
  decide +kernel

def tilt3675 : ℕ × List Task := (3675, [(408,11), (409,11), (410,11), (413,11), (416,11), (417,11), (449,12)])

theorem tilt3675_accepted : groupCheck tilt3675 = true := by
  decide +kernel

def tilt3676 : ℕ × List Task := (3676, [(414,11), (415,11), (418,11), (419,11), (423,11), (448,12)])

theorem tilt3676_accepted : groupCheck tilt3676 = true := by
  decide +kernel

def tilt3677 : ℕ × List Task := (3677, [(420,11), (421,11), (422,11), (425,11), (450,12), (451,12), (452,12), (453,12)])

theorem tilt3677_accepted : groupCheck tilt3677 = true := by
  decide +kernel

def tilt3678 : ℕ × List Task := (3678, [(424,11), (426,11), (427,11), (428,11), (429,11), (454,12), (455,12), (456,12)])

theorem tilt3678_accepted : groupCheck tilt3678 = true := by
  decide +kernel

def tilt3679 : ℕ × List Task := (3679, [(430,11), (431,11), (457,12)])

theorem tilt3679_accepted : groupCheck tilt3679 = true := by
  decide +kernel

def tilt3680 : ℕ × List Task := (3680, [(434,11), (435,11), (437,11), (458,12), (459,12), (460,12), (461,12), (462,12), (463,12), (464,12)])

theorem tilt3680_accepted : groupCheck tilt3680 = true := by
  decide +kernel

def tilt3681 : ℕ × List Task := (3681, [(436,11), (438,11), (439,11), (440,11), (441,11), (442,11), (465,12), (466,12)])

theorem tilt3681_accepted : groupCheck tilt3681 = true := by
  decide +kernel

def tilt3682 : ℕ × List Task := (3682, [(443,11), (467,12), (468,12), (469,12), (470,12), (471,12), (472,12), (473,12)])

theorem tilt3682_accepted : groupCheck tilt3682 = true := by
  decide +kernel

def tilt3683 : ℕ × List Task := (3683, [(444,11), (445,11), (474,12), (475,12), (476,12)])

theorem tilt3683_accepted : groupCheck tilt3683 = true := by
  decide +kernel

def tilt3684 : ℕ × List Task := (3684, [(446,11), (477,12), (480,12)])

theorem tilt3684_accepted : groupCheck tilt3684 = true := by
  decide +kernel

def tilt3685 : ℕ × List Task := (3685, [(447,11), (478,12), (479,12), (481,12), (482,12), (483,12)])

theorem tilt3685_accepted : groupCheck tilt3685 = true := by
  decide +kernel

def tilt3686 : ℕ × List Task := (3686, [(484,12), (485,12), (486,12)])

theorem tilt3686_accepted : groupCheck tilt3686 = true := by
  decide +kernel

def tilt3690 : ℕ × List Task := (3690, [(487,11)])

theorem tilt3690_accepted : groupCheck tilt3690 = true := by
  decide +kernel

def tilt3691 : ℕ × List Task := (3691, [(488,11), (489,11), (490,11), (491,11)])

theorem tilt3691_accepted : groupCheck tilt3691 = true := by
  decide +kernel

def tilt3692 : ℕ × List Task := (3692, [(328,10), (332,10), (492,11), (493,11), (494,11), (495,11), (496,11)])

theorem tilt3692_accepted : groupCheck tilt3692 = true := by
  decide +kernel

def tilt3693 : ℕ × List Task := (3693, [(337,10), (497,11), (498,11), (499,11), (500,11), (501,11), (502,11)])

theorem tilt3693_accepted : groupCheck tilt3693 = true := by
  decide +kernel

def tilt3694 : ℕ × List Task := (3694, [(256,10), (336,10), (338,10), (503,11), (504,11), (505,11)])

theorem tilt3694_accepted : groupCheck tilt3694 = true := by
  decide +kernel

def tilt3695 : ℕ × List Task := (3695, [(257,10), (314,9), (340,10), (506,11), (507,11), (508,11)])

theorem tilt3695_accepted : groupCheck tilt3695 = true := by
  decide +kernel

def tilt3696 : ℕ × List Task := (3696, [(259,10), (344,10), (509,11), (510,11)])

theorem tilt3696_accepted : groupCheck tilt3696 = true := by
  decide +kernel

def tilt3697 : ℕ × List Task := (3697, [(258,10), (511,11)])

theorem tilt3697_accepted : groupCheck tilt3697 = true := by
  decide +kernel

def tilt3698 : ℕ × List Task := (3698, [(260,10), (263,10)])

theorem tilt3698_accepted : groupCheck tilt3698 = true := by
  decide +kernel

def tilt3699 : ℕ × List Task := (3699, [(261,10), (262,10), (352,10), (353,10), (354,10)])

theorem tilt3699_accepted : groupCheck tilt3699 = true := by
  decide +kernel

def tilt3700 : ℕ × List Task := (3700, [(265,10), (267,10), (268,10), (271,10), (288,9), (289,9), (355,10), (356,10), (357,10), (358,10), (359,10), (360,10), (361,10)])

theorem tilt3700_accepted : groupCheck tilt3700 = true := by
  decide +kernel

def tilt3701 : ℕ × List Task := (3701, [(264,10), (266,10), (269,10), (270,10), (272,10), (273,10), (274,10), (275,10), (362,10), (363,10), (364,10), (365,10)])

theorem tilt3701_accepted : groupCheck tilt3701 = true := by
  decide +kernel

def tilt3702 : ℕ × List Task := (3702, [(278,10), (290,9), (291,9), (292,9), (293,9), (294,9), (295,9), (366,10), (367,10), (368,10)])

theorem tilt3702_accepted : groupCheck tilt3702 = true := by
  decide +kernel

def tilt3703 : ℕ × List Task := (3703, [(276,10), (277,10), (279,10), (280,10), (281,10), (282,10), (283,10), (284,10), (285,10), (286,10), (369,10)])

theorem tilt3703_accepted : groupCheck tilt3703 = true := by
  decide +kernel

def tilt3704 : ℕ × List Task := (3704, [(287,10), (296,9), (297,9), (298,9), (299,9), (300,9)])

theorem tilt3704_accepted : groupCheck tilt3704 = true := by
  decide +kernel

def tilt3705 : ℕ × List Task := (3705, [(301,9), (302,9), (304,9)])

theorem tilt3705_accepted : groupCheck tilt3705 = true := by
  decide +kernel

def block24 : List (ℕ × List Task) := [tilt3663, tilt3664, tilt3665, tilt3666, tilt3667, tilt3668, tilt3669, tilt3670, tilt3671, tilt3672, tilt3673, tilt3674, tilt3675, tilt3676, tilt3677, tilt3678, tilt3679, tilt3680, tilt3681, tilt3682, tilt3683, tilt3684, tilt3685, tilt3686, tilt3690, tilt3691, tilt3692, tilt3693, tilt3694, tilt3695, tilt3696, tilt3697, tilt3698, tilt3699, tilt3700, tilt3701, tilt3702, tilt3703, tilt3704, tilt3705]

theorem block24_accepted : block24.all groupCheck = true := by
  simp only [block24, List.all_cons, List.all_nil, tilt3663_accepted, tilt3664_accepted, tilt3665_accepted, tilt3666_accepted, tilt3667_accepted, tilt3668_accepted, tilt3669_accepted, tilt3670_accepted, tilt3671_accepted, tilt3672_accepted, tilt3673_accepted, tilt3674_accepted, tilt3675_accepted, tilt3676_accepted, tilt3677_accepted, tilt3678_accepted, tilt3679_accepted, tilt3680_accepted, tilt3681_accepted, tilt3682_accepted, tilt3683_accepted, tilt3684_accepted, tilt3685_accepted, tilt3686_accepted, tilt3690_accepted, tilt3691_accepted, tilt3692_accepted, tilt3693_accepted, tilt3694_accepted, tilt3695_accepted, tilt3696_accepted, tilt3697_accepted, tilt3698_accepted, tilt3699_accepted, tilt3700_accepted, tilt3701_accepted, tilt3702_accepted, tilt3703_accepted, tilt3704_accepted, tilt3705_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
