import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 30, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3996 : ℕ × List Task := (3996, [(380,4), (384,4), (385,4)])

theorem tilt3996_accepted : groupCheck tilt3996 = true := by
  decide +kernel

def tilt3997 : ℕ × List Task := (3997, [(386,4), (387,4), (388,4), (389,4), (390,4), (391,4), (392,4), (487,4)])

theorem tilt3997_accepted : groupCheck tilt3997 = true := by
  decide +kernel

def tilt3998 : ℕ × List Task := (3998, [(393,4), (394,4), (395,4), (396,4), (397,4), (398,4), (488,4), (489,4), (490,4), (491,4), (492,4), (493,4), (494,4)])

theorem tilt3998_accepted : groupCheck tilt3998 = true := by
  decide +kernel

def tilt3999 : ℕ × List Task := (3999, [(399,4), (400,4), (495,4), (496,4), (497,4), (498,4), (499,4), (500,4), (501,4), (502,4), (503,4), (504,4), (505,4)])

theorem tilt3999_accepted : groupCheck tilt3999 = true := by
  decide +kernel

def tilt4000 : ℕ × List Task := (4000, [(401,4), (402,4), (403,4), (404,4), (405,4), (406,4), (407,4), (408,4), (409,4), (410,4), (411,4), (412,4), (416,4), (417,4), (418,4), (419,4), (420,4), (506,4), (507,4), (508,4)])

theorem tilt4000_accepted : groupCheck tilt4000 = true := by
  decide +kernel

def tilt4001 : ℕ × List Task := (4001, [(413,4), (414,4), (415,4), (421,4), (422,4), (423,4), (424,4), (425,4), (426,4), (427,4), (509,4), (510,4), (511,4)])

theorem tilt4001_accepted : groupCheck tilt4001 = true := by
  decide +kernel

def tilt4002 : ℕ × List Task := (4002, [(428,4)])

theorem tilt4002_accepted : groupCheck tilt4002 = true := by
  decide +kernel

def tilt4003 : ℕ × List Task := (4003, [(429,4), (430,4), (431,4), (432,4), (433,4), (434,4), (435,4), (436,4), (437,4), (438,4), (439,4), (440,4), (441,4), (442,4), (443,4)])

theorem tilt4003_accepted : groupCheck tilt4003 = true := by
  decide +kernel

def tilt4004 : ℕ × List Task := (4004, [(444,4), (445,4), (446,4), (448,4), (449,4), (450,4), (451,4)])

theorem tilt4004_accepted : groupCheck tilt4004 = true := by
  decide +kernel

def tilt4005 : ℕ × List Task := (4005, [(447,4), (452,4), (453,4), (454,4), (455,4), (456,4), (457,4), (458,4), (459,4)])

theorem tilt4005_accepted : groupCheck tilt4005 = true := by
  decide +kernel

def tilt4006 : ℕ × List Task := (4006, [(460,4)])

theorem tilt4006_accepted : groupCheck tilt4006 = true := by
  decide +kernel

def tilt4007 : ℕ × List Task := (4007, [(461,4), (462,4), (463,4), (464,4), (465,4), (466,4), (467,4), (468,4), (469,4), (470,4), (471,4), (472,4), (473,4), (474,4), (475,4), (476,4), (477,4)])

theorem tilt4007_accepted : groupCheck tilt4007 = true := by
  decide +kernel

def tilt4008 : ℕ × List Task := (4008, [(370,3), (371,3), (372,3), (373,3), (374,3), (478,4), (479,4)])

theorem tilt4008_accepted : groupCheck tilt4008 = true := by
  decide +kernel

def tilt4009 : ℕ × List Task := (4009, [(480,4), (481,4), (482,4), (483,4), (484,4), (485,4), (486,4)])

theorem tilt4009_accepted : groupCheck tilt4009 = true := by
  decide +kernel

def tilt4010 : ℕ × List Task := (4010, [(381,3), (382,3), (383,3)])

theorem tilt4010_accepted : groupCheck tilt4010 = true := by
  decide +kernel

def tilt4014 : ℕ × List Task := (4014, [(320,3), (321,3), (322,3), (323,3)])

theorem tilt4014_accepted : groupCheck tilt4014 = true := by
  decide +kernel

def tilt4015 : ℕ × List Task := (4015, [(314,3), (324,3), (325,3), (326,3), (327,3), (328,3), (329,3), (330,3)])

theorem tilt4015_accepted : groupCheck tilt4015 = true := by
  decide +kernel

def tilt4016 : ℕ × List Task := (4016, [(288,3), (315,3), (316,3), (317,3), (318,3), (319,3), (331,3), (332,3), (333,3), (334,3), (335,3), (336,3), (337,3)])

theorem tilt4016_accepted : groupCheck tilt4016 = true := by
  decide +kernel

def tilt4017 : ℕ × List Task := (4017, [(289,3), (290,3), (291,3), (292,3), (293,3), (338,3), (339,3), (340,3), (341,3), (342,3), (343,3), (344,3), (345,3), (346,3)])

theorem tilt4017_accepted : groupCheck tilt4017 = true := by
  decide +kernel

def tilt4018 : ℕ × List Task := (4018, [(294,3), (295,3), (296,3), (347,3), (348,3), (349,3), (350,3)])

theorem tilt4018_accepted : groupCheck tilt4018 = true := by
  decide +kernel

def tilt4019 : ℕ × List Task := (4019, [(297,3), (298,3), (299,3), (300,3), (301,3), (302,3), (303,3), (304,3), (351,3), (352,3)])

theorem tilt4019_accepted : groupCheck tilt4019 = true := by
  decide +kernel

def tilt4020 : ℕ × List Task := (4020, [(256,4), (280,4), (281,4), (282,4), (283,4), (284,4), (285,4), (286,4), (287,4), (305,3), (306,3), (307,3), (308,3), (309,3), (310,3), (353,3), (354,3), (355,3), (356,3), (357,3), (358,3), (359,3), (360,3), (361,3)])

theorem tilt4020_accepted : groupCheck tilt4020 = true := by
  decide +kernel

def tilt4021 : ℕ × List Task := (4021, [(257,4), (259,4), (311,3), (312,3), (313,3), (362,3), (363,3), (364,3), (365,3), (366,3), (367,3), (368,3)])

theorem tilt4021_accepted : groupCheck tilt4021 = true := by
  decide +kernel

def tilt4022 : ℕ × List Task := (4022, [(258,4), (260,4), (261,4), (272,4), (273,4), (369,3)])

theorem tilt4022_accepted : groupCheck tilt4022 = true := by
  decide +kernel

def tilt4023 : ℕ × List Task := (4023, [(262,4), (263,4), (264,4), (265,4), (266,4), (267,4), (268,4), (269,4), (270,4), (271,4), (274,4), (275,4), (276,4), (277,4), (278,4), (375,3), (487,3)])

theorem tilt4023_accepted : groupCheck tilt4023 = true := by
  decide +kernel

def tilt4024 : ℕ × List Task := (4024, [(279,4), (376,3), (377,3), (378,3), (379,3), (380,3), (384,3), (385,3), (488,3), (489,3), (490,3), (491,3), (492,3), (493,3), (494,3)])

theorem tilt4024_accepted : groupCheck tilt4024 = true := by
  decide +kernel

def tilt4025 : ℕ × List Task := (4025, [(386,3), (387,3), (388,3), (389,3), (390,3), (391,3), (392,3), (495,3), (496,3), (497,3), (498,3), (499,3), (500,3), (501,3), (502,3), (503,3), (504,3), (505,3)])

theorem tilt4025_accepted : groupCheck tilt4025 = true := by
  decide +kernel

def tilt4026 : ℕ × List Task := (4026, [(393,3), (394,3), (395,3), (396,3), (397,3), (398,3), (506,3), (507,3), (508,3)])

theorem tilt4026_accepted : groupCheck tilt4026 = true := by
  decide +kernel

def tilt4027 : ℕ × List Task := (4027, [(399,3), (400,3), (509,3), (510,3), (511,3)])

theorem tilt4027_accepted : groupCheck tilt4027 = true := by
  decide +kernel

def tilt4028 : ℕ × List Task := (4028, [(401,3), (402,3), (403,3), (404,3), (405,3), (406,3), (407,3), (408,3), (409,3), (410,3), (411,3), (412,3)])

theorem tilt4028_accepted : groupCheck tilt4028 = true := by
  decide +kernel

def tilt4029 : ℕ × List Task := (4029, [(413,3), (414,3), (415,3), (416,3), (417,3), (418,3), (419,3), (420,3)])

theorem tilt4029_accepted : groupCheck tilt4029 = true := by
  decide +kernel

def tilt4030 : ℕ × List Task := (4030, [(421,3), (422,3), (423,3), (424,3), (425,3), (426,3), (427,3)])

theorem tilt4030_accepted : groupCheck tilt4030 = true := by
  decide +kernel

def tilt4031 : ℕ × List Task := (4031, [(428,3)])

theorem tilt4031_accepted : groupCheck tilt4031 = true := by
  decide +kernel

def tilt4032 : ℕ × List Task := (4032, [(429,3), (430,3), (431,3), (432,3), (433,3), (434,3), (435,3), (436,3), (437,3), (438,3), (439,3), (440,3), (441,3), (442,3), (443,3)])

theorem tilt4032_accepted : groupCheck tilt4032 = true := by
  decide +kernel

def tilt4033 : ℕ × List Task := (4033, [(444,3), (445,3), (446,3), (447,3), (448,3), (449,3), (450,3), (451,3)])

theorem tilt4033_accepted : groupCheck tilt4033 = true := by
  decide +kernel

def tilt4034 : ℕ × List Task := (4034, [(452,3), (453,3), (454,3), (455,3), (456,3), (457,3), (458,3), (459,3)])

theorem tilt4034_accepted : groupCheck tilt4034 = true := by
  decide +kernel

def tilt4035 : ℕ × List Task := (4035, [(460,3)])

theorem tilt4035_accepted : groupCheck tilt4035 = true := by
  decide +kernel

def tilt4036 : ℕ × List Task := (4036, [(461,3), (462,3), (463,3), (464,3), (465,3), (466,3), (467,3), (468,3), (469,3), (470,3), (471,3), (472,3), (473,3), (474,3), (475,3), (476,3), (477,3)])

theorem tilt4036_accepted : groupCheck tilt4036 = true := by
  decide +kernel

def tilt4037 : ℕ × List Task := (4037, [(478,3), (479,3), (480,3), (481,3), (482,3), (483,3), (484,3), (485,3), (486,3)])

theorem tilt4037_accepted : groupCheck tilt4037 = true := by
  decide +kernel

def tilt4040 : ℕ × List Task := (4040, [(370,2), (371,2), (372,2), (373,2), (374,2)])

theorem tilt4040_accepted : groupCheck tilt4040 = true := by
  decide +kernel

def block30 : List (ℕ × List Task) := [tilt3996, tilt3997, tilt3998, tilt3999, tilt4000, tilt4001, tilt4002, tilt4003, tilt4004, tilt4005, tilt4006, tilt4007, tilt4008, tilt4009, tilt4010, tilt4014, tilt4015, tilt4016, tilt4017, tilt4018, tilt4019, tilt4020, tilt4021, tilt4022, tilt4023, tilt4024, tilt4025, tilt4026, tilt4027, tilt4028, tilt4029, tilt4030, tilt4031, tilt4032, tilt4033, tilt4034, tilt4035, tilt4036, tilt4037, tilt4040]

theorem block30_accepted : block30.all groupCheck = true := by
  simp only [block30, List.all_cons, List.all_nil, tilt3996_accepted, tilt3997_accepted, tilt3998_accepted, tilt3999_accepted, tilt4000_accepted, tilt4001_accepted, tilt4002_accepted, tilt4003_accepted, tilt4004_accepted, tilt4005_accepted, tilt4006_accepted, tilt4007_accepted, tilt4008_accepted, tilt4009_accepted, tilt4010_accepted, tilt4014_accepted, tilt4015_accepted, tilt4016_accepted, tilt4017_accepted, tilt4018_accepted, tilt4019_accepted, tilt4020_accepted, tilt4021_accepted, tilt4022_accepted, tilt4023_accepted, tilt4024_accepted, tilt4025_accepted, tilt4026_accepted, tilt4027_accepted, tilt4028_accepted, tilt4029_accepted, tilt4030_accepted, tilt4031_accepted, tilt4032_accepted, tilt4033_accepted, tilt4034_accepted, tilt4035_accepted, tilt4036_accepted, tilt4037_accepted, tilt4040_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
