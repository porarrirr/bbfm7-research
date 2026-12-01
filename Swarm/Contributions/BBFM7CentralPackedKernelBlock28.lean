import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 28, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3883 : ℕ × List Task := (3883, [(444,7), (445,7), (487,7), (488,7), (489,7), (490,7), (491,7)])

theorem tilt3883_accepted : groupCheck tilt3883 = true := by
  decide +kernel

def tilt3884 : ℕ × List Task := (3884, [(446,7), (492,7), (493,7), (494,7), (495,7), (496,7)])

theorem tilt3884_accepted : groupCheck tilt3884 = true := by
  decide +kernel

def tilt3885 : ℕ × List Task := (3885, [(447,7), (497,7), (498,7), (499,7), (500,7), (501,7), (502,7), (503,7)])

theorem tilt3885_accepted : groupCheck tilt3885 = true := by
  decide +kernel

def tilt3886 : ℕ × List Task := (3886, [(504,7), (505,7)])

theorem tilt3886_accepted : groupCheck tilt3886 = true := by
  decide +kernel

def tilt3887 : ℕ × List Task := (3887, [(506,7), (507,7), (508,7)])

theorem tilt3887_accepted : groupCheck tilt3887 = true := by
  decide +kernel

def tilt3888 : ℕ × List Task := (3888, [(509,7), (510,7), (511,7)])

theorem tilt3888_accepted : groupCheck tilt3888 = true := by
  decide +kernel

def tilt3889 : ℕ × List Task := (3889, [(288,6), (289,6)])

theorem tilt3889_accepted : groupCheck tilt3889 = true := by
  decide +kernel

def tilt3890 : ℕ × List Task := (3890, [(290,6), (291,6)])

theorem tilt3890_accepted : groupCheck tilt3890 = true := by
  decide +kernel

def tilt3891 : ℕ × List Task := (3891, [(256,7), (292,6), (293,6), (294,6), (295,6)])

theorem tilt3891_accepted : groupCheck tilt3891 = true := by
  decide +kernel

def tilt3892 : ℕ × List Task := (3892, [(257,7), (259,7), (296,6), (297,6)])

theorem tilt3892_accepted : groupCheck tilt3892 = true := by
  decide +kernel

def tilt3893 : ℕ × List Task := (3893, [(258,7), (298,6), (299,6), (300,6), (301,6), (302,6), (303,6), (304,6)])

theorem tilt3893_accepted : groupCheck tilt3893 = true := by
  decide +kernel

def tilt3894 : ℕ × List Task := (3894, [(260,7), (261,7), (262,7), (263,7), (305,6), (306,6), (307,6), (308,6), (315,6), (320,6), (321,6), (322,6), (323,6)])

theorem tilt3894_accepted : groupCheck tilt3894 = true := by
  decide +kernel

def tilt3895 : ℕ × List Task := (3895, [(265,7), (267,7), (268,7), (271,7), (273,7), (280,7), (281,7), (282,7), (283,7), (284,7), (285,7), (286,7), (287,7), (309,6), (310,6), (316,6), (317,6), (324,6), (326,6), (327,6)])

theorem tilt3895_accepted : groupCheck tilt3895 = true := by
  decide +kernel

def tilt3896 : ℕ × List Task := (3896, [(264,7), (266,7), (269,7), (270,7), (272,7), (274,7), (275,7), (311,6), (312,6), (313,6), (318,6), (319,6), (325,6), (329,6), (330,6)])

theorem tilt3896_accepted : groupCheck tilt3896 = true := by
  decide +kernel

def tilt3897 : ℕ × List Task := (3897, [(276,7), (277,7), (278,7), (279,7), (328,6), (331,6), (332,6), (333,6), (334,6), (335,6)])

theorem tilt3897_accepted : groupCheck tilt3897 = true := by
  decide +kernel

def tilt3898 : ℕ × List Task := (3898, [(336,6), (337,6), (338,6), (339,6), (340,6), (341,6), (343,6), (344,6), (432,7), (433,7)])

theorem tilt3898_accepted : groupCheck tilt3898 = true := by
  decide +kernel

def tilt3899 : ℕ × List Task := (3899, [(342,6), (345,6), (346,6), (347,6), (348,6), (349,6), (350,6)])

theorem tilt3899_accepted : groupCheck tilt3899 = true := by
  decide +kernel

def tilt3900 : ℕ × List Task := (3900, [(351,6), (352,6), (353,6), (354,6)])

theorem tilt3900_accepted : groupCheck tilt3900 = true := by
  decide +kernel

def tilt3901 : ℕ × List Task := (3901, [(355,6), (356,6), (357,6), (358,6), (359,6), (360,6), (361,6), (448,7), (449,7), (450,7), (451,7)])

theorem tilt3901_accepted : groupCheck tilt3901 = true := by
  decide +kernel

def tilt3902 : ℕ × List Task := (3902, [(362,6), (363,6), (364,6), (365,6), (366,6), (367,6), (368,6), (452,7), (453,7), (454,7), (455,7)])

theorem tilt3902_accepted : groupCheck tilt3902 = true := by
  decide +kernel

def tilt3903 : ℕ × List Task := (3903, [(369,6), (456,7), (457,7), (459,7), (460,7)])

theorem tilt3903_accepted : groupCheck tilt3903 = true := by
  decide +kernel

def tilt3904 : ℕ × List Task := (3904, [(458,7), (461,7), (462,7), (463,7), (464,7), (465,7), (466,7), (469,7)])

theorem tilt3904_accepted : groupCheck tilt3904 = true := by
  decide +kernel

def tilt3905 : ℕ × List Task := (3905, [(375,6), (376,6), (467,7), (468,7), (470,7), (471,7), (472,7), (473,7), (474,7), (476,7)])

theorem tilt3905_accepted : groupCheck tilt3905 = true := by
  decide +kernel

def tilt3906 : ℕ × List Task := (3906, [(377,6), (378,6), (379,6), (475,7), (477,7), (478,7), (479,7), (480,7)])

theorem tilt3906_accepted : groupCheck tilt3906 = true := by
  decide +kernel

def tilt3907 : ℕ × List Task := (3907, [(380,6), (481,7), (482,7), (483,7), (484,7), (485,7), (486,7)])

theorem tilt3907_accepted : groupCheck tilt3907 = true := by
  decide +kernel

def tilt3908 : ℕ × List Task := (3908, [(384,6), (385,6)])

theorem tilt3908_accepted : groupCheck tilt3908 = true := by
  decide +kernel

def tilt3909 : ℕ × List Task := (3909, [(386,6), (387,6), (388,6), (389,6), (390,6), (391,6)])

theorem tilt3909_accepted : groupCheck tilt3909 = true := by
  decide +kernel

def tilt3910 : ℕ × List Task := (3910, [(392,6), (395,6), (398,6)])

theorem tilt3910_accepted : groupCheck tilt3910 = true := by
  decide +kernel

def tilt3911 : ℕ × List Task := (3911, [(314,5), (393,6), (394,6), (396,6), (397,6), (399,6), (416,6), (417,6), (418,6), (419,6)])

theorem tilt3911_accepted : groupCheck tilt3911 = true := by
  decide +kernel

def tilt3912 : ℕ × List Task := (3912, [(370,5), (371,5), (372,5), (400,6), (401,6), (402,6), (403,6), (404,6), (405,6), (406,6), (407,6), (411,6), (412,6), (420,6), (421,6), (422,6), (423,6)])

theorem tilt3912_accepted : groupCheck tilt3912 = true := by
  decide +kernel

def tilt3913 : ℕ × List Task := (3913, [(373,5), (374,5), (408,6), (409,6), (410,6), (413,6), (414,6), (415,6), (424,6), (425,6), (426,6), (427,6)])

theorem tilt3913_accepted : groupCheck tilt3913 = true := by
  decide +kernel

def tilt3914 : ℕ × List Task := (3914, [(428,6), (429,6), (430,6)])

theorem tilt3914_accepted : groupCheck tilt3914 = true := by
  decide +kernel

def tilt3915 : ℕ × List Task := (3915, [(431,6), (434,6), (435,6), (436,6), (437,6), (438,6), (439,6), (440,6), (441,6), (487,6), (488,6), (489,6), (490,6), (491,6)])

theorem tilt3915_accepted : groupCheck tilt3915 = true := by
  decide +kernel

def tilt3916 : ℕ × List Task := (3916, [(381,5), (382,5), (383,5), (442,6), (443,6), (444,6), (492,6), (493,6), (494,6), (495,6), (496,6)])

theorem tilt3916_accepted : groupCheck tilt3916 = true := by
  decide +kernel

def tilt3917 : ℕ × List Task := (3917, [(445,6), (497,6), (498,6), (499,6), (500,6), (501,6), (502,6), (503,6)])

theorem tilt3917_accepted : groupCheck tilt3917 = true := by
  decide +kernel

def tilt3918 : ℕ × List Task := (3918, [(446,6), (447,6), (504,6), (505,6)])

theorem tilt3918_accepted : groupCheck tilt3918 = true := by
  decide +kernel

def tilt3919 : ℕ × List Task := (3919, [(506,6), (507,6), (508,6)])

theorem tilt3919_accepted : groupCheck tilt3919 = true := by
  decide +kernel

def tilt3920 : ℕ × List Task := (3920, [(509,6), (510,6), (511,6)])

theorem tilt3920_accepted : groupCheck tilt3920 = true := by
  decide +kernel

def tilt3932 : ℕ × List Task := (3932, [(288,5), (289,5), (290,5), (291,5)])

theorem tilt3932_accepted : groupCheck tilt3932 = true := by
  decide +kernel

def tilt3933 : ℕ × List Task := (3933, [(292,5), (293,5)])

theorem tilt3933_accepted : groupCheck tilt3933 = true := by
  decide +kernel

def block28 : List (ℕ × List Task) := [tilt3883, tilt3884, tilt3885, tilt3886, tilt3887, tilt3888, tilt3889, tilt3890, tilt3891, tilt3892, tilt3893, tilt3894, tilt3895, tilt3896, tilt3897, tilt3898, tilt3899, tilt3900, tilt3901, tilt3902, tilt3903, tilt3904, tilt3905, tilt3906, tilt3907, tilt3908, tilt3909, tilt3910, tilt3911, tilt3912, tilt3913, tilt3914, tilt3915, tilt3916, tilt3917, tilt3918, tilt3919, tilt3920, tilt3932, tilt3933]

theorem block28_accepted : block28.all groupCheck = true := by
  simp only [block28, List.all_cons, List.all_nil, tilt3883_accepted, tilt3884_accepted, tilt3885_accepted, tilt3886_accepted, tilt3887_accepted, tilt3888_accepted, tilt3889_accepted, tilt3890_accepted, tilt3891_accepted, tilt3892_accepted, tilt3893_accepted, tilt3894_accepted, tilt3895_accepted, tilt3896_accepted, tilt3897_accepted, tilt3898_accepted, tilt3899_accepted, tilt3900_accepted, tilt3901_accepted, tilt3902_accepted, tilt3903_accepted, tilt3904_accepted, tilt3905_accepted, tilt3906_accepted, tilt3907_accepted, tilt3908_accepted, tilt3909_accepted, tilt3910_accepted, tilt3911_accepted, tilt3912_accepted, tilt3913_accepted, tilt3914_accepted, tilt3915_accepted, tilt3916_accepted, tilt3917_accepted, tilt3918_accepted, tilt3919_accepted, tilt3920_accepted, tilt3932_accepted, tilt3933_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
