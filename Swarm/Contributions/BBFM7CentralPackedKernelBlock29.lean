import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 29, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3934 : ℕ × List Task := (3934, [(294,5), (295,5), (296,5), (432,6), (433,6)])

theorem tilt3934_accepted : groupCheck tilt3934 = true := by
  decide +kernel

def tilt3935 : ℕ × List Task := (3935, [(256,6), (297,5), (298,5), (299,5), (300,5), (301,5), (302,5), (303,5), (304,5), (320,5), (321,5), (322,5), (323,5)])

theorem tilt3935_accepted : groupCheck tilt3935 = true := by
  decide +kernel

def tilt3936 : ℕ × List Task := (3936, [(257,6), (259,6), (305,5), (306,5), (307,5), (308,5), (315,5), (316,5), (317,5), (324,5), (325,5), (326,5), (327,5), (329,5), (330,5)])

theorem tilt3936_accepted : groupCheck tilt3936 = true := by
  decide +kernel

def tilt3937 : ℕ × List Task := (3937, [(258,6), (309,5), (310,5), (318,5), (319,5), (328,5), (331,5), (332,5), (333,5), (334,5), (335,5), (448,6), (449,6), (450,6), (451,6)])

theorem tilt3937_accepted : groupCheck tilt3937 = true := by
  decide +kernel

def tilt3938 : ℕ × List Task := (3938, [(260,6), (261,6), (262,6), (263,6), (280,6), (281,6), (282,6), (283,6), (284,6), (285,6), (286,6), (287,6), (311,5), (312,5), (313,5), (336,5), (337,5), (338,5), (339,5), (340,5), (341,5), (343,5), (344,5), (452,6), (453,6), (454,6), (455,6)])

theorem tilt3938_accepted : groupCheck tilt3938 = true := by
  decide +kernel

def tilt3939 : ℕ × List Task := (3939, [(265,6), (267,6), (268,6), (271,6), (272,6), (273,6), (342,5), (345,5), (346,5), (347,5), (348,5), (349,5), (350,5), (456,6), (457,6), (458,6), (459,6), (460,6)])

theorem tilt3939_accepted : groupCheck tilt3939 = true := by
  decide +kernel

def tilt3940 : ℕ × List Task := (3940, [(264,6), (266,6), (269,6), (270,6), (274,6), (275,6), (276,6), (277,6), (278,6), (351,5), (352,5), (353,5), (354,5), (461,6), (462,6), (463,6), (464,6), (465,6), (466,6), (467,6), (468,6), (469,6), (470,6), (471,6), (472,6), (473,6), (474,6), (476,6)])

theorem tilt3940_accepted : groupCheck tilt3940 = true := by
  decide +kernel

def tilt3941 : ℕ × List Task := (3941, [(279,6), (355,5), (356,5), (357,5), (358,5), (359,5), (360,5), (361,5), (475,6), (477,6), (478,6), (479,6)])

theorem tilt3941_accepted : groupCheck tilt3941 = true := by
  decide +kernel

def tilt3942 : ℕ × List Task := (3942, [(362,5), (363,5), (364,5), (365,5), (366,5), (367,5), (368,5), (480,6), (481,6), (482,6), (483,6), (484,6), (485,6), (486,6)])

theorem tilt3942_accepted : groupCheck tilt3942 = true := by
  decide +kernel

def tilt3943 : ℕ × List Task := (3943, [(369,5)])

theorem tilt3943_accepted : groupCheck tilt3943 = true := by
  decide +kernel

def tilt3945 : ℕ × List Task := (3945, [(375,5), (376,5)])

theorem tilt3945_accepted : groupCheck tilt3945 = true := by
  decide +kernel

def tilt3946 : ℕ × List Task := (3946, [(377,5), (378,5), (379,5)])

theorem tilt3946_accepted : groupCheck tilt3946 = true := by
  decide +kernel

def tilt3947 : ℕ × List Task := (3947, [(380,5), (384,5), (385,5)])

theorem tilt3947_accepted : groupCheck tilt3947 = true := by
  decide +kernel

def tilt3948 : ℕ × List Task := (3948, [(386,5), (387,5), (388,5), (389,5), (390,5), (391,5)])

theorem tilt3948_accepted : groupCheck tilt3948 = true := by
  decide +kernel

def tilt3949 : ℕ × List Task := (3949, [(392,5), (395,5), (398,5)])

theorem tilt3949_accepted : groupCheck tilt3949 = true := by
  decide +kernel

def tilt3950 : ℕ × List Task := (3950, [(393,5), (394,5), (396,5), (397,5), (399,5), (416,5), (417,5), (418,5), (419,5)])

theorem tilt3950_accepted : groupCheck tilt3950 = true := by
  decide +kernel

def tilt3951 : ℕ × List Task := (3951, [(400,5), (401,5), (402,5), (403,5), (404,5), (405,5), (406,5), (407,5), (411,5), (412,5), (420,5), (421,5), (422,5), (423,5)])

theorem tilt3951_accepted : groupCheck tilt3951 = true := by
  decide +kernel

def tilt3952 : ℕ × List Task := (3952, [(408,5), (409,5), (410,5), (413,5), (414,5), (415,5), (424,5), (425,5), (426,5), (427,5), (487,5), (488,5), (489,5), (490,5), (491,5)])

theorem tilt3952_accepted : groupCheck tilt3952 = true := by
  decide +kernel

def tilt3953 : ℕ × List Task := (3953, [(428,5), (429,5), (430,5), (492,5), (493,5), (494,5), (495,5), (496,5)])

theorem tilt3953_accepted : groupCheck tilt3953 = true := by
  decide +kernel

def tilt3954 : ℕ × List Task := (3954, [(370,4), (371,4), (372,4), (431,5), (434,5), (435,5), (436,5), (437,5), (438,5), (439,5), (440,5), (441,5), (497,5), (498,5), (499,5), (500,5), (501,5), (502,5), (503,5), (504,5), (505,5)])

theorem tilt3954_accepted : groupCheck tilt3954 = true := by
  decide +kernel

def tilt3955 : ℕ × List Task := (3955, [(373,4), (374,4), (442,5), (443,5), (444,5), (506,5), (507,5), (508,5)])

theorem tilt3955_accepted : groupCheck tilt3955 = true := by
  decide +kernel

def tilt3956 : ℕ × List Task := (3956, [(314,4), (445,5), (446,5), (509,5), (510,5), (511,5)])

theorem tilt3956_accepted : groupCheck tilt3956 = true := by
  decide +kernel

def tilt3957 : ℕ × List Task := (3957, [(381,4), (382,4), (383,4), (447,5)])

theorem tilt3957_accepted : groupCheck tilt3957 = true := by
  decide +kernel

def tilt3978 : ℕ × List Task := (3978, [(432,5), (433,5)])

theorem tilt3978_accepted : groupCheck tilt3978 = true := by
  decide +kernel

def tilt3980 : ℕ × List Task := (3980, [(448,5), (449,5), (450,5), (451,5)])

theorem tilt3980_accepted : groupCheck tilt3980 = true := by
  decide +kernel

def tilt3981 : ℕ × List Task := (3981, [(452,5), (453,5), (454,5), (455,5), (456,5), (457,5), (458,5), (459,5)])

theorem tilt3981_accepted : groupCheck tilt3981 = true := by
  decide +kernel

def tilt3982 : ℕ × List Task := (3982, [(460,5)])

theorem tilt3982_accepted : groupCheck tilt3982 = true := by
  decide +kernel

def tilt3983 : ℕ × List Task := (3983, [(461,5), (462,5), (463,5), (464,5), (465,5), (466,5), (467,5), (468,5), (469,5), (470,5), (471,5), (472,5), (473,5), (474,5), (475,5), (476,5), (477,5)])

theorem tilt3983_accepted : groupCheck tilt3983 = true := by
  decide +kernel

def tilt3984 : ℕ × List Task := (3984, [(478,5), (479,5)])

theorem tilt3984_accepted : groupCheck tilt3984 = true := by
  decide +kernel

def tilt3985 : ℕ × List Task := (3985, [(288,4), (289,4), (290,4), (291,4), (320,4), (321,4), (322,4), (323,4), (480,5), (481,5), (482,5), (483,5), (484,5), (485,5), (486,5)])

theorem tilt3985_accepted : groupCheck tilt3985 = true := by
  decide +kernel

def tilt3986 : ℕ × List Task := (3986, [(292,4), (293,4), (324,4), (325,4), (326,4), (327,4), (328,4), (329,4), (330,4)])

theorem tilt3986_accepted : groupCheck tilt3986 = true := by
  decide +kernel

def tilt3987 : ℕ × List Task := (3987, [(294,4), (295,4), (296,4), (315,4), (316,4), (317,4), (318,4), (319,4), (331,4), (332,4), (333,4), (334,4), (335,4), (336,4), (337,4)])

theorem tilt3987_accepted : groupCheck tilt3987 = true := by
  decide +kernel

def tilt3988 : ℕ × List Task := (3988, [(297,4), (298,4), (299,4), (300,4), (301,4), (302,4), (303,4), (304,4), (338,4), (339,4), (340,4), (341,4), (342,4), (343,4), (344,4), (345,4), (346,4)])

theorem tilt3988_accepted : groupCheck tilt3988 = true := by
  decide +kernel

def tilt3989 : ℕ × List Task := (3989, [(256,5), (305,4), (306,4), (307,4), (308,4), (309,4), (310,4), (347,4), (348,4), (349,4), (350,4)])

theorem tilt3989_accepted : groupCheck tilt3989 = true := by
  decide +kernel

def tilt3990 : ℕ × List Task := (3990, [(257,5), (259,5), (280,5), (281,5), (282,5), (283,5), (284,5), (285,5), (286,5), (287,5), (311,4), (312,4), (313,4), (351,4), (352,4), (353,4)])

theorem tilt3990_accepted : groupCheck tilt3990 = true := by
  decide +kernel

def tilt3991 : ℕ × List Task := (3991, [(258,5), (260,5), (261,5), (354,4), (355,4), (356,4), (357,4), (358,4), (359,4), (360,4), (361,4)])

theorem tilt3991_accepted : groupCheck tilt3991 = true := by
  decide +kernel

def tilt3992 : ℕ × List Task := (3992, [(262,5), (263,5), (267,5), (268,5), (271,5), (272,5), (273,5), (362,4), (363,4), (364,4), (365,4), (366,4), (367,4), (368,4)])

theorem tilt3992_accepted : groupCheck tilt3992 = true := by
  decide +kernel

def tilt3993 : ℕ × List Task := (3993, [(264,5), (265,5), (266,5), (269,5), (270,5), (274,5), (275,5), (276,5), (277,5), (278,5), (369,4)])

theorem tilt3993_accepted : groupCheck tilt3993 = true := by
  decide +kernel

def tilt3994 : ℕ × List Task := (3994, [(279,5), (375,4)])

theorem tilt3994_accepted : groupCheck tilt3994 = true := by
  decide +kernel

def tilt3995 : ℕ × List Task := (3995, [(376,4), (377,4), (378,4), (379,4)])

theorem tilt3995_accepted : groupCheck tilt3995 = true := by
  decide +kernel

def block29 : List (ℕ × List Task) := [tilt3934, tilt3935, tilt3936, tilt3937, tilt3938, tilt3939, tilt3940, tilt3941, tilt3942, tilt3943, tilt3945, tilt3946, tilt3947, tilt3948, tilt3949, tilt3950, tilt3951, tilt3952, tilt3953, tilt3954, tilt3955, tilt3956, tilt3957, tilt3978, tilt3980, tilt3981, tilt3982, tilt3983, tilt3984, tilt3985, tilt3986, tilt3987, tilt3988, tilt3989, tilt3990, tilt3991, tilt3992, tilt3993, tilt3994, tilt3995]

theorem block29_accepted : block29.all groupCheck = true := by
  simp only [block29, List.all_cons, List.all_nil, tilt3934_accepted, tilt3935_accepted, tilt3936_accepted, tilt3937_accepted, tilt3938_accepted, tilt3939_accepted, tilt3940_accepted, tilt3941_accepted, tilt3942_accepted, tilt3943_accepted, tilt3945_accepted, tilt3946_accepted, tilt3947_accepted, tilt3948_accepted, tilt3949_accepted, tilt3950_accepted, tilt3951_accepted, tilt3952_accepted, tilt3953_accepted, tilt3954_accepted, tilt3955_accepted, tilt3956_accepted, tilt3957_accepted, tilt3978_accepted, tilt3980_accepted, tilt3981_accepted, tilt3982_accepted, tilt3983_accepted, tilt3984_accepted, tilt3985_accepted, tilt3986_accepted, tilt3987_accepted, tilt3988_accepted, tilt3989_accepted, tilt3990_accepted, tilt3991_accepted, tilt3992_accepted, tilt3993_accepted, tilt3994_accepted, tilt3995_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
