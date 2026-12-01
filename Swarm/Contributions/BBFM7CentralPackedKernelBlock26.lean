import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 26, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3753 : ℕ × List Task := (3753, [(260,9), (263,9), (288,8), (289,8), (375,9), (376,9)])

theorem tilt3753_accepted : groupCheck tilt3753 = true := by
  decide +kernel

def tilt3754 : ℕ × List Task := (3754, [(261,9), (262,9), (377,9), (378,9), (379,9)])

theorem tilt3754_accepted : groupCheck tilt3754 = true := by
  decide +kernel

def tilt3755 : ℕ × List Task := (3755, [(265,9), (267,9), (268,9), (271,9), (273,9), (290,8), (291,8), (292,8), (293,8), (294,8), (295,8), (380,9)])

theorem tilt3755_accepted : groupCheck tilt3755 = true := by
  decide +kernel

def tilt3756 : ℕ × List Task := (3756, [(264,9), (266,9), (269,9), (270,9), (272,9), (274,9), (275,9)])

theorem tilt3756_accepted : groupCheck tilt3756 = true := by
  decide +kernel

def tilt3757 : ℕ × List Task := (3757, [(278,9), (279,9), (280,9), (281,9), (282,9), (283,9), (284,9), (285,9), (286,9), (287,9), (296,8), (297,8), (298,8), (299,8), (300,8), (370,8), (371,8), (372,8), (373,8), (384,9), (432,10), (433,10)])

theorem tilt3757_accepted : groupCheck tilt3757 = true := by
  decide +kernel

def tilt3758 : ℕ × List Task := (3758, [(276,9), (277,9), (301,8), (302,8), (304,8), (374,8), (385,9), (387,9)])

theorem tilt3758_accepted : groupCheck tilt3758 = true := by
  decide +kernel

def tilt3759 : ℕ × List Task := (3759, [(303,8), (305,8), (306,8), (307,8), (308,8), (386,9), (388,9), (389,9), (391,9)])

theorem tilt3759_accepted : groupCheck tilt3759 = true := by
  decide +kernel

def tilt3760 : ℕ × List Task := (3760, [(390,9), (395,9)])

theorem tilt3760_accepted : groupCheck tilt3760 = true := by
  decide +kernel

def tilt3761 : ℕ × List Task := (3761, [(309,8), (310,8), (312,8), (313,8), (315,8), (381,8), (392,9), (393,9), (396,9), (397,9), (398,9), (448,10), (449,10), (450,10), (451,10)])

theorem tilt3761_accepted : groupCheck tilt3761 = true := by
  decide +kernel

def tilt3762 : ℕ × List Task := (3762, [(311,8), (316,8), (317,8), (382,8), (394,9), (399,9), (400,9), (452,10), (453,10), (454,10), (455,10)])

theorem tilt3762_accepted : groupCheck tilt3762 = true := by
  decide +kernel

def tilt3763 : ℕ × List Task := (3763, [(318,8), (319,8), (320,8), (321,8), (323,8), (383,8), (401,9), (402,9), (403,9), (404,9), (405,9), (406,9), (407,9), (411,9), (412,9), (416,9), (417,9), (456,10), (457,10)])

theorem tilt3763_accepted : groupCheck tilt3763 = true := by
  decide +kernel

def tilt3764 : ℕ × List Task := (3764, [(322,8), (326,8), (327,8), (408,9), (409,9), (410,9), (413,9), (414,9), (415,9), (418,9), (419,9), (423,9), (458,10), (459,10), (460,10), (461,10), (462,10), (463,10), (464,10)])

theorem tilt3764_accepted : groupCheck tilt3764 = true := by
  decide +kernel

def tilt3765 : ℕ × List Task := (3765, [(324,8), (325,8), (329,8), (330,8), (420,9), (421,9), (422,9), (425,9), (465,10), (466,10)])

theorem tilt3765_accepted : groupCheck tilt3765 = true := by
  decide +kernel

def tilt3766 : ℕ × List Task := (3766, [(331,8), (333,8), (334,8), (335,8), (424,9), (426,9), (427,9), (428,9), (429,9), (467,10), (468,10), (469,10), (470,10), (471,10), (472,10), (473,10)])

theorem tilt3766_accepted : groupCheck tilt3766 = true := by
  decide +kernel

def tilt3767 : ℕ × List Task := (3767, [(430,9), (431,9), (474,10), (475,10), (476,10)])

theorem tilt3767_accepted : groupCheck tilt3767 = true := by
  decide +kernel

def tilt3768 : ℕ × List Task := (3768, [(339,8), (341,8), (343,8), (434,9), (435,9), (436,9), (437,9), (438,9), (439,9), (440,9), (441,9), (477,10), (480,10)])

theorem tilt3768_accepted : groupCheck tilt3768 = true := by
  decide +kernel

def tilt3769 : ℕ × List Task := (3769, [(342,8), (345,8), (346,8), (347,8), (442,9), (443,9), (478,10), (479,10), (481,10), (482,10), (483,10)])

theorem tilt3769_accepted : groupCheck tilt3769 = true := by
  decide +kernel

def tilt3770 : ℕ × List Task := (3770, [(348,8), (349,8), (350,8), (444,9), (445,9), (484,10), (485,10), (486,10)])

theorem tilt3770_accepted : groupCheck tilt3770 = true := by
  decide +kernel

def tilt3771 : ℕ × List Task := (3771, [(351,8), (446,9)])

theorem tilt3771_accepted : groupCheck tilt3771 = true := by
  decide +kernel

def tilt3772 : ℕ × List Task := (3772, [(447,9)])

theorem tilt3772_accepted : groupCheck tilt3772 = true := by
  decide +kernel

def tilt3774 : ℕ × List Task := (3774, [(487,9)])

theorem tilt3774_accepted : groupCheck tilt3774 = true := by
  decide +kernel

def tilt3775 : ℕ × List Task := (3775, [(488,9), (489,9), (490,9), (491,9)])

theorem tilt3775_accepted : groupCheck tilt3775 = true := by
  decide +kernel

def tilt3776 : ℕ × List Task := (3776, [(492,9), (493,9), (494,9), (495,9), (496,9)])

theorem tilt3776_accepted : groupCheck tilt3776 = true := by
  decide +kernel

def tilt3777 : ℕ × List Task := (3777, [(497,9), (498,9), (499,9), (500,9), (501,9), (502,9)])

theorem tilt3777_accepted : groupCheck tilt3777 = true := by
  decide +kernel

def tilt3778 : ℕ × List Task := (3778, [(503,9), (504,9), (505,9)])

theorem tilt3778_accepted : groupCheck tilt3778 = true := by
  decide +kernel

def tilt3779 : ℕ × List Task := (3779, [(506,9), (507,9), (508,9)])

theorem tilt3779_accepted : groupCheck tilt3779 = true := by
  decide +kernel

def tilt3780 : ℕ × List Task := (3780, [(509,9), (510,9)])

theorem tilt3780_accepted : groupCheck tilt3780 = true := by
  decide +kernel

def tilt3781 : ℕ × List Task := (3781, [(511,9)])

theorem tilt3781_accepted : groupCheck tilt3781 = true := by
  decide +kernel

def tilt3796 : ℕ × List Task := (3796, [(328,8), (332,8)])

theorem tilt3796_accepted : groupCheck tilt3796 = true := by
  decide +kernel

def tilt3797 : ℕ × List Task := (3797, [(337,8)])

theorem tilt3797_accepted : groupCheck tilt3797 = true := by
  decide +kernel

def tilt3798 : ℕ × List Task := (3798, [(336,8), (338,8)])

theorem tilt3798_accepted : groupCheck tilt3798 = true := by
  decide +kernel

def tilt3799 : ℕ × List Task := (3799, [(340,8), (344,8)])

theorem tilt3799_accepted : groupCheck tilt3799 = true := by
  decide +kernel

def tilt3801 : ℕ × List Task := (3801, [(352,8), (353,8), (354,8)])

theorem tilt3801_accepted : groupCheck tilt3801 = true := by
  decide +kernel

def tilt3802 : ℕ × List Task := (3802, [(355,8), (356,8), (357,8), (358,8), (359,8), (360,8), (361,8)])

theorem tilt3802_accepted : groupCheck tilt3802 = true := by
  decide +kernel

def tilt3803 : ℕ × List Task := (3803, [(362,8), (363,8), (364,8), (365,8), (368,8)])

theorem tilt3803_accepted : groupCheck tilt3803 = true := by
  decide +kernel

def tilt3804 : ℕ × List Task := (3804, [(314,7), (366,8), (367,8), (369,8)])

theorem tilt3804_accepted : groupCheck tilt3804 = true := by
  decide +kernel

def tilt3807 : ℕ × List Task := (3807, [(375,8), (376,8), (432,9), (433,9)])

theorem tilt3807_accepted : groupCheck tilt3807 = true := by
  decide +kernel

def tilt3808 : ℕ × List Task := (3808, [(377,8), (378,8), (379,8)])

theorem tilt3808_accepted : groupCheck tilt3808 = true := by
  decide +kernel

def tilt3809 : ℕ × List Task := (3809, [(380,8)])

theorem tilt3809_accepted : groupCheck tilt3809 = true := by
  decide +kernel

def tilt3811 : ℕ × List Task := (3811, [(370,7), (371,7), (372,7), (384,8), (385,8), (387,8), (448,9), (449,9), (450,9), (451,9)])

theorem tilt3811_accepted : groupCheck tilt3811 = true := by
  decide +kernel

def block26 : List (ℕ × List Task) := [tilt3753, tilt3754, tilt3755, tilt3756, tilt3757, tilt3758, tilt3759, tilt3760, tilt3761, tilt3762, tilt3763, tilt3764, tilt3765, tilt3766, tilt3767, tilt3768, tilt3769, tilt3770, tilt3771, tilt3772, tilt3774, tilt3775, tilt3776, tilt3777, tilt3778, tilt3779, tilt3780, tilt3781, tilt3796, tilt3797, tilt3798, tilt3799, tilt3801, tilt3802, tilt3803, tilt3804, tilt3807, tilt3808, tilt3809, tilt3811]

theorem block26_accepted : block26.all groupCheck = true := by
  simp only [block26, List.all_cons, List.all_nil, tilt3753_accepted, tilt3754_accepted, tilt3755_accepted, tilt3756_accepted, tilt3757_accepted, tilt3758_accepted, tilt3759_accepted, tilt3760_accepted, tilt3761_accepted, tilt3762_accepted, tilt3763_accepted, tilt3764_accepted, tilt3765_accepted, tilt3766_accepted, tilt3767_accepted, tilt3768_accepted, tilt3769_accepted, tilt3770_accepted, tilt3771_accepted, tilt3772_accepted, tilt3774_accepted, tilt3775_accepted, tilt3776_accepted, tilt3777_accepted, tilt3778_accepted, tilt3779_accepted, tilt3780_accepted, tilt3781_accepted, tilt3796_accepted, tilt3797_accepted, tilt3798_accepted, tilt3799_accepted, tilt3801_accepted, tilt3802_accepted, tilt3803_accepted, tilt3804_accepted, tilt3807_accepted, tilt3808_accepted, tilt3809_accepted, tilt3811_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
