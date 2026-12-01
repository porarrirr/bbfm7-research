import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 25, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3706 : ℕ × List Task := (3706, [(303,9), (305,9), (306,9), (307,9), (375,10), (376,10)])

theorem tilt3706_accepted : groupCheck tilt3706 = true := by
  decide +kernel

def tilt3707 : ℕ × List Task := (3707, [(308,9), (377,10), (378,10), (379,10)])

theorem tilt3707_accepted : groupCheck tilt3707 = true := by
  decide +kernel

def tilt3708 : ℕ × List Task := (3708, [(309,9), (380,10)])

theorem tilt3708_accepted : groupCheck tilt3708 = true := by
  decide +kernel

def tilt3709 : ℕ × List Task := (3709, [(310,9), (311,9), (312,9), (313,9), (315,9), (370,9), (371,9), (372,9), (373,9)])

theorem tilt3709_accepted : groupCheck tilt3709 = true := by
  decide +kernel

def tilt3710 : ℕ × List Task := (3710, [(316,9), (317,9), (374,9), (384,10)])

theorem tilt3710_accepted : groupCheck tilt3710 = true := by
  decide +kernel

def tilt3711 : ℕ × List Task := (3711, [(318,9), (319,9), (320,9), (321,9), (323,9), (385,10), (387,10)])

theorem tilt3711_accepted : groupCheck tilt3711 = true := by
  decide +kernel

def tilt3712 : ℕ × List Task := (3712, [(322,9), (386,10), (388,10), (389,10), (391,10), (432,11), (433,11)])

theorem tilt3712_accepted : groupCheck tilt3712 = true := by
  decide +kernel

def tilt3713 : ℕ × List Task := (3713, [(324,9), (325,9), (326,9), (327,9), (329,9), (381,9), (390,10), (395,10)])

theorem tilt3713_accepted : groupCheck tilt3713 = true := by
  decide +kernel

def tilt3714 : ℕ × List Task := (3714, [(330,9), (382,9), (392,10), (393,10), (396,10), (397,10), (398,10)])

theorem tilt3714_accepted : groupCheck tilt3714 = true := by
  decide +kernel

def tilt3715 : ℕ × List Task := (3715, [(331,9), (333,9), (334,9), (335,9), (383,9), (394,10), (399,10), (400,10)])

theorem tilt3715_accepted : groupCheck tilt3715 = true := by
  decide +kernel

def tilt3716 : ℕ × List Task := (3716, [(401,10), (402,10), (403,10), (404,10), (405,10), (406,10), (407,10), (411,10), (412,10), (448,11), (449,11)])

theorem tilt3716_accepted : groupCheck tilt3716 = true := by
  decide +kernel

def tilt3717 : ℕ × List Task := (3717, [(339,9), (341,9), (343,9), (408,10), (409,10), (410,10), (413,10), (416,10), (417,10), (450,11), (451,11)])

theorem tilt3717_accepted : groupCheck tilt3717 = true := by
  decide +kernel

def tilt3718 : ℕ × List Task := (3718, [(342,9), (345,9), (346,9), (347,9), (414,10), (415,10), (418,10), (419,10), (423,10), (452,11), (453,11), (454,11), (455,11)])

theorem tilt3718_accepted : groupCheck tilt3718 = true := by
  decide +kernel

def tilt3719 : ℕ × List Task := (3719, [(348,9), (349,9), (350,9), (420,10), (421,10), (422,10), (425,10), (456,11), (457,11)])

theorem tilt3719_accepted : groupCheck tilt3719 = true := by
  decide +kernel

def tilt3720 : ℕ × List Task := (3720, [(351,9), (424,10), (426,10), (427,10), (428,10), (429,10), (458,11), (459,11), (460,11), (461,11), (462,11), (463,11), (464,11)])

theorem tilt3720_accepted : groupCheck tilt3720 = true := by
  decide +kernel

def tilt3721 : ℕ × List Task := (3721, [(430,10), (431,10), (465,11), (466,11)])

theorem tilt3721_accepted : groupCheck tilt3721 = true := by
  decide +kernel

def tilt3722 : ℕ × List Task := (3722, [(434,10), (435,10), (436,10), (437,10), (438,10), (439,10), (440,10), (441,10), (467,11), (468,11), (469,11), (470,11), (471,11), (472,11), (473,11)])

theorem tilt3722_accepted : groupCheck tilt3722 = true := by
  decide +kernel

def tilt3723 : ℕ × List Task := (3723, [(442,10), (443,10), (474,11), (475,11), (476,11)])

theorem tilt3723_accepted : groupCheck tilt3723 = true := by
  decide +kernel

def tilt3724 : ℕ × List Task := (3724, [(444,10), (445,10), (477,11), (480,11)])

theorem tilt3724_accepted : groupCheck tilt3724 = true := by
  decide +kernel

def tilt3725 : ℕ × List Task := (3725, [(446,10), (478,11), (479,11), (481,11), (482,11), (483,11)])

theorem tilt3725_accepted : groupCheck tilt3725 = true := by
  decide +kernel

def tilt3726 : ℕ × List Task := (3726, [(447,10), (484,11), (485,11), (486,11)])

theorem tilt3726_accepted : groupCheck tilt3726 = true := by
  decide +kernel

def tilt3730 : ℕ × List Task := (3730, [(487,10)])

theorem tilt3730_accepted : groupCheck tilt3730 = true := by
  decide +kernel

def tilt3731 : ℕ × List Task := (3731, [(488,10), (489,10), (490,10), (491,10)])

theorem tilt3731_accepted : groupCheck tilt3731 = true := by
  decide +kernel

def tilt3732 : ℕ × List Task := (3732, [(492,10), (493,10), (494,10), (495,10), (496,10)])

theorem tilt3732_accepted : groupCheck tilt3732 = true := by
  decide +kernel

def tilt3733 : ℕ × List Task := (3733, [(497,10), (498,10), (499,10), (500,10), (501,10), (502,10)])

theorem tilt3733_accepted : groupCheck tilt3733 = true := by
  decide +kernel

def tilt3734 : ℕ × List Task := (3734, [(503,10), (504,10), (505,10)])

theorem tilt3734_accepted : groupCheck tilt3734 = true := by
  decide +kernel

def tilt3735 : ℕ × List Task := (3735, [(506,10), (507,10), (508,10)])

theorem tilt3735_accepted : groupCheck tilt3735 = true := by
  decide +kernel

def tilt3736 : ℕ × List Task := (3736, [(509,10), (510,10)])

theorem tilt3736_accepted : groupCheck tilt3736 = true := by
  decide +kernel

def tilt3737 : ℕ × List Task := (3737, [(511,10)])

theorem tilt3737_accepted : groupCheck tilt3737 = true := by
  decide +kernel

def tilt3741 : ℕ × List Task := (3741, [(328,9), (332,9)])

theorem tilt3741_accepted : groupCheck tilt3741 = true := by
  decide +kernel

def tilt3742 : ℕ × List Task := (3742, [(337,9)])

theorem tilt3742_accepted : groupCheck tilt3742 = true := by
  decide +kernel

def tilt3743 : ℕ × List Task := (3743, [(336,9), (338,9)])

theorem tilt3743_accepted : groupCheck tilt3743 = true := by
  decide +kernel

def tilt3744 : ℕ × List Task := (3744, [(340,9), (344,9)])

theorem tilt3744_accepted : groupCheck tilt3744 = true := by
  decide +kernel

def tilt3746 : ℕ × List Task := (3746, [(314,8)])

theorem tilt3746_accepted : groupCheck tilt3746 = true := by
  decide +kernel

def tilt3747 : ℕ × List Task := (3747, [(352,9), (353,9), (354,9)])

theorem tilt3747_accepted : groupCheck tilt3747 = true := by
  decide +kernel

def tilt3748 : ℕ × List Task := (3748, [(355,9), (356,9), (357,9), (358,9), (359,9), (360,9), (361,9)])

theorem tilt3748_accepted : groupCheck tilt3748 = true := by
  decide +kernel

def tilt3749 : ℕ × List Task := (3749, [(256,9), (362,9), (363,9), (364,9), (365,9), (368,9)])

theorem tilt3749_accepted : groupCheck tilt3749 = true := by
  decide +kernel

def tilt3750 : ℕ × List Task := (3750, [(257,9), (366,9), (367,9), (369,9)])

theorem tilt3750_accepted : groupCheck tilt3750 = true := by
  decide +kernel

def tilt3751 : ℕ × List Task := (3751, [(259,9)])

theorem tilt3751_accepted : groupCheck tilt3751 = true := by
  decide +kernel

def tilt3752 : ℕ × List Task := (3752, [(258,9)])

theorem tilt3752_accepted : groupCheck tilt3752 = true := by
  decide +kernel

def block25 : List (ℕ × List Task) := [tilt3706, tilt3707, tilt3708, tilt3709, tilt3710, tilt3711, tilt3712, tilt3713, tilt3714, tilt3715, tilt3716, tilt3717, tilt3718, tilt3719, tilt3720, tilt3721, tilt3722, tilt3723, tilt3724, tilt3725, tilt3726, tilt3730, tilt3731, tilt3732, tilt3733, tilt3734, tilt3735, tilt3736, tilt3737, tilt3741, tilt3742, tilt3743, tilt3744, tilt3746, tilt3747, tilt3748, tilt3749, tilt3750, tilt3751, tilt3752]

theorem block25_accepted : block25.all groupCheck = true := by
  simp only [block25, List.all_cons, List.all_nil, tilt3706_accepted, tilt3707_accepted, tilt3708_accepted, tilt3709_accepted, tilt3710_accepted, tilt3711_accepted, tilt3712_accepted, tilt3713_accepted, tilt3714_accepted, tilt3715_accepted, tilt3716_accepted, tilt3717_accepted, tilt3718_accepted, tilt3719_accepted, tilt3720_accepted, tilt3721_accepted, tilt3722_accepted, tilt3723_accepted, tilt3724_accepted, tilt3725_accepted, tilt3726_accepted, tilt3730_accepted, tilt3731_accepted, tilt3732_accepted, tilt3733_accepted, tilt3734_accepted, tilt3735_accepted, tilt3736_accepted, tilt3737_accepted, tilt3741_accepted, tilt3742_accepted, tilt3743_accepted, tilt3744_accepted, tilt3746_accepted, tilt3747_accepted, tilt3748_accepted, tilt3749_accepted, tilt3750_accepted, tilt3751_accepted, tilt3752_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
