import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 27, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3812 : ℕ × List Task := (3812, [(373,7), (374,7), (386,8), (388,8), (389,8), (391,8), (452,9), (453,9), (454,9), (455,9)])

theorem tilt3812_accepted : groupCheck tilt3812 = true := by
  decide +kernel

def tilt3813 : ℕ × List Task := (3813, [(256,8), (390,8), (395,8), (456,9), (457,9)])

theorem tilt3813_accepted : groupCheck tilt3813 = true := by
  decide +kernel

def tilt3814 : ℕ × List Task := (3814, [(257,8), (288,7), (289,7), (392,8), (393,8), (396,8), (397,8), (398,8), (458,9), (459,9), (460,9), (461,9), (462,9), (463,9), (464,9)])

theorem tilt3814_accepted : groupCheck tilt3814 = true := by
  decide +kernel

def tilt3815 : ℕ × List Task := (3815, [(258,8), (259,8), (381,7), (394,8), (399,8), (400,8), (416,8), (417,8), (465,9), (466,9), (469,9)])

theorem tilt3815_accepted : groupCheck tilt3815 = true := by
  decide +kernel

def tilt3816 : ℕ × List Task := (3816, [(260,8), (263,8), (290,7), (291,7), (292,7), (293,7), (294,7), (295,7), (382,7), (401,8), (402,8), (403,8), (404,8), (405,8), (406,8), (407,8), (411,8), (412,8), (418,8), (419,8), (423,8), (467,9), (468,9), (470,9), (471,9), (472,9), (473,9), (474,9), (476,9)])

theorem tilt3816_accepted : groupCheck tilt3816 = true := by
  decide +kernel

def tilt3817 : ℕ × List Task := (3817, [(261,8), (262,8), (383,7), (408,8), (409,8), (410,8), (413,8), (414,8), (415,8), (420,8), (421,8), (422,8), (425,8), (475,9), (477,9), (480,9)])

theorem tilt3817_accepted : groupCheck tilt3817 = true := by
  decide +kernel

def tilt3818 : ℕ × List Task := (3818, [(265,8), (267,8), (268,8), (271,8), (273,8), (296,7), (297,7), (298,7), (299,7), (300,7), (301,7), (424,8), (426,8), (427,8), (428,8), (429,8), (478,9), (479,9), (481,9), (482,9), (483,9)])

theorem tilt3818_accepted : groupCheck tilt3818 = true := by
  decide +kernel

def tilt3819 : ℕ × List Task := (3819, [(264,8), (266,8), (269,8), (270,8), (272,8), (274,8), (275,8), (280,8), (281,8), (282,8), (283,8), (284,8), (285,8), (286,8), (287,8), (302,7), (303,7), (304,7), (430,8), (431,8), (484,9), (485,9), (486,9)])

theorem tilt3819_accepted : groupCheck tilt3819 = true := by
  decide +kernel

def tilt3820 : ℕ × List Task := (3820, [(278,8), (279,8), (305,7), (306,7), (307,7), (308,7), (434,8), (435,8), (436,8), (437,8), (438,8), (439,8), (440,8), (441,8)])

theorem tilt3820_accepted : groupCheck tilt3820 = true := by
  decide +kernel

def tilt3821 : ℕ × List Task := (3821, [(276,8), (277,8), (309,7), (310,7), (315,7), (442,8), (443,8)])

theorem tilt3821_accepted : groupCheck tilt3821 = true := by
  decide +kernel

def tilt3822 : ℕ × List Task := (3822, [(311,7), (312,7), (313,7), (316,7), (317,7), (320,7), (321,7), (323,7), (444,8), (445,8)])

theorem tilt3822_accepted : groupCheck tilt3822 = true := by
  decide +kernel

def tilt3823 : ℕ × List Task := (3823, [(318,7), (319,7), (322,7), (326,7), (327,7), (446,8)])

theorem tilt3823_accepted : groupCheck tilt3823 = true := by
  decide +kernel

def tilt3824 : ℕ × List Task := (3824, [(324,7), (325,7), (329,7), (330,7), (447,8), (487,8)])

theorem tilt3824_accepted : groupCheck tilt3824 = true := by
  decide +kernel

def tilt3825 : ℕ × List Task := (3825, [(331,7), (333,7), (334,7), (335,7), (488,8), (489,8), (490,8), (491,8)])

theorem tilt3825_accepted : groupCheck tilt3825 = true := by
  decide +kernel

def tilt3826 : ℕ × List Task := (3826, [(492,8), (493,8), (494,8), (495,8), (496,8)])

theorem tilt3826_accepted : groupCheck tilt3826 = true := by
  decide +kernel

def tilt3827 : ℕ × List Task := (3827, [(339,7), (341,7), (343,7), (497,8), (498,8), (499,8), (500,8), (501,8), (502,8), (503,8)])

theorem tilt3827_accepted : groupCheck tilt3827 = true := by
  decide +kernel

def tilt3828 : ℕ × List Task := (3828, [(342,7), (345,7), (346,7), (347,7), (348,7), (349,7), (350,7), (504,8), (505,8)])

theorem tilt3828_accepted : groupCheck tilt3828 = true := by
  decide +kernel

def tilt3829 : ℕ × List Task := (3829, [(351,7), (506,8), (507,8), (508,8)])

theorem tilt3829_accepted : groupCheck tilt3829 = true := by
  decide +kernel

def tilt3830 : ℕ × List Task := (3830, [(509,8), (510,8), (511,8)])

theorem tilt3830_accepted : groupCheck tilt3830 = true := by
  decide +kernel

def tilt3861 : ℕ × List Task := (3861, [(328,7), (332,7)])

theorem tilt3861_accepted : groupCheck tilt3861 = true := by
  decide +kernel

def tilt3862 : ℕ × List Task := (3862, [(337,7)])

theorem tilt3862_accepted : groupCheck tilt3862 = true := by
  decide +kernel

def tilt3863 : ℕ × List Task := (3863, [(336,7), (338,7), (340,7), (344,7)])

theorem tilt3863_accepted : groupCheck tilt3863 = true := by
  decide +kernel

def tilt3865 : ℕ × List Task := (3865, [(352,7), (353,7), (354,7)])

theorem tilt3865_accepted : groupCheck tilt3865 = true := by
  decide +kernel

def tilt3866 : ℕ × List Task := (3866, [(355,7), (356,7), (357,7), (358,7), (359,7), (360,7), (361,7), (432,8), (433,8)])

theorem tilt3866_accepted : groupCheck tilt3866 = true := by
  decide +kernel

def tilt3867 : ℕ × List Task := (3867, [(362,7), (363,7), (364,7), (365,7), (366,7), (367,7), (368,7)])

theorem tilt3867_accepted : groupCheck tilt3867 = true := by
  decide +kernel

def tilt3868 : ℕ × List Task := (3868, [(369,7)])

theorem tilt3868_accepted : groupCheck tilt3868 = true := by
  decide +kernel

def tilt3869 : ℕ × List Task := (3869, [(448,8), (449,8), (450,8), (451,8)])

theorem tilt3869_accepted : groupCheck tilt3869 = true := by
  decide +kernel

def tilt3870 : ℕ × List Task := (3870, [(375,7), (376,7), (452,8), (453,8), (454,8), (455,8)])

theorem tilt3870_accepted : groupCheck tilt3870 = true := by
  decide +kernel

def tilt3871 : ℕ × List Task := (3871, [(377,7), (378,7), (379,7), (456,8), (457,8)])

theorem tilt3871_accepted : groupCheck tilt3871 = true := by
  decide +kernel

def tilt3872 : ℕ × List Task := (3872, [(380,7), (458,8), (459,8), (460,8), (461,8), (462,8), (463,8), (464,8)])

theorem tilt3872_accepted : groupCheck tilt3872 = true := by
  decide +kernel

def tilt3873 : ℕ × List Task := (3873, [(314,6), (465,8), (466,8), (469,8)])

theorem tilt3873_accepted : groupCheck tilt3873 = true := by
  decide +kernel

def tilt3874 : ℕ × List Task := (3874, [(384,7), (385,7), (387,7), (467,8), (468,8), (470,8), (471,8), (472,8), (473,8), (474,8), (476,8)])

theorem tilt3874_accepted : groupCheck tilt3874 = true := by
  decide +kernel

def tilt3875 : ℕ × List Task := (3875, [(386,7), (388,7), (389,7), (390,7), (391,7), (475,8), (477,8), (478,8), (479,8), (480,8)])

theorem tilt3875_accepted : groupCheck tilt3875 = true := by
  decide +kernel

def tilt3876 : ℕ × List Task := (3876, [(370,6), (371,6), (372,6), (392,7), (395,7), (398,7), (481,8), (482,8), (483,8), (484,8), (485,8), (486,8)])

theorem tilt3876_accepted : groupCheck tilt3876 = true := by
  decide +kernel

def tilt3877 : ℕ × List Task := (3877, [(373,6), (374,6), (393,7), (394,7), (396,7), (397,7), (399,7), (416,7), (417,7), (418,7), (419,7)])

theorem tilt3877_accepted : groupCheck tilt3877 = true := by
  decide +kernel

def tilt3878 : ℕ × List Task := (3878, [(400,7), (401,7), (402,7), (403,7), (404,7), (405,7), (406,7), (407,7), (411,7), (412,7), (420,7), (421,7), (422,7), (423,7)])

theorem tilt3878_accepted : groupCheck tilt3878 = true := by
  decide +kernel

def tilt3879 : ℕ × List Task := (3879, [(408,7), (409,7), (410,7), (413,7), (414,7), (415,7), (424,7), (425,7), (426,7), (427,7)])

theorem tilt3879_accepted : groupCheck tilt3879 = true := by
  decide +kernel

def tilt3880 : ℕ × List Task := (3880, [(381,6), (382,6), (428,7), (429,7), (430,7)])

theorem tilt3880_accepted : groupCheck tilt3880 = true := by
  decide +kernel

def tilt3881 : ℕ × List Task := (3881, [(383,6), (431,7), (434,7), (435,7), (436,7), (437,7), (438,7), (439,7), (440,7), (441,7)])

theorem tilt3881_accepted : groupCheck tilt3881 = true := by
  decide +kernel

def tilt3882 : ℕ × List Task := (3882, [(442,7), (443,7)])

theorem tilt3882_accepted : groupCheck tilt3882 = true := by
  decide +kernel

def block27 : List (ℕ × List Task) := [tilt3812, tilt3813, tilt3814, tilt3815, tilt3816, tilt3817, tilt3818, tilt3819, tilt3820, tilt3821, tilt3822, tilt3823, tilt3824, tilt3825, tilt3826, tilt3827, tilt3828, tilt3829, tilt3830, tilt3861, tilt3862, tilt3863, tilt3865, tilt3866, tilt3867, tilt3868, tilt3869, tilt3870, tilt3871, tilt3872, tilt3873, tilt3874, tilt3875, tilt3876, tilt3877, tilt3878, tilt3879, tilt3880, tilt3881, tilt3882]

theorem block27_accepted : block27.all groupCheck = true := by
  simp only [block27, List.all_cons, List.all_nil, tilt3812_accepted, tilt3813_accepted, tilt3814_accepted, tilt3815_accepted, tilt3816_accepted, tilt3817_accepted, tilt3818_accepted, tilt3819_accepted, tilt3820_accepted, tilt3821_accepted, tilt3822_accepted, tilt3823_accepted, tilt3824_accepted, tilt3825_accepted, tilt3826_accepted, tilt3827_accepted, tilt3828_accepted, tilt3829_accepted, tilt3830_accepted, tilt3861_accepted, tilt3862_accepted, tilt3863_accepted, tilt3865_accepted, tilt3866_accepted, tilt3867_accepted, tilt3868_accepted, tilt3869_accepted, tilt3870_accepted, tilt3871_accepted, tilt3872_accepted, tilt3873_accepted, tilt3874_accepted, tilt3875_accepted, tilt3876_accepted, tilt3877_accepted, tilt3878_accepted, tilt3879_accepted, tilt3880_accepted, tilt3881_accepted, tilt3882_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
