import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 13, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3140 : ℕ × List Task := (3140, [(390,20), (391,20), (424,21), (497,21)])

theorem tilt3140_accepted : groupCheck tilt3140 = true := by
  decide +kernel

def tilt3141 : ℕ × List Task := (3141, [(257,18), (332,19)])

theorem tilt3141_accepted : groupCheck tilt3141 = true := by
  decide +kernel

def tilt3142 : ℕ × List Task := (3142, [(259,18), (320,18), (321,18), (392,20), (393,20), (498,21)])

theorem tilt3142_accepted : groupCheck tilt3142 = true := by
  decide +kernel

def tilt3143 : ℕ × List Task := (3143, [(258,18), (260,18), (261,18), (323,18), (337,19), (394,20), (396,20), (499,21)])

theorem tilt3143_accepted : groupCheck tilt3143 = true := by
  decide +kernel

def tilt3144 : ℕ × List Task := (3144, [(262,18), (322,18), (336,19), (398,20), (430,21)])

theorem tilt3144_accepted : groupCheck tilt3144 = true := by
  decide +kernel

def tilt3145 : ℕ × List Task := (3145, [(325,18), (326,18), (338,19), (500,21)])

theorem tilt3145_accepted : groupCheck tilt3145 = true := by
  decide +kernel

def tilt3146 : ℕ × List Task := (3146, [(264,18), (324,18), (340,19), (402,20), (404,20), (435,21)])

theorem tilt3146_accepted : groupCheck tilt3146 = true := by
  decide +kernel

def tilt3147 : ℕ × List Task := (3147, [(263,18), (265,18), (327,18), (501,21)])

theorem tilt3147_accepted : groupCheck tilt3147 = true := by
  decide +kernel

def tilt3148 : ℕ × List Task := (3148, [(266,18), (267,18), (329,18), (438,21), (439,21), (440,21), (441,21), (502,21)])

theorem tilt3148_accepted : groupCheck tilt3148 = true := by
  decide +kernel

def tilt3149 : ℕ × List Task := (3149, [(268,18), (330,18), (333,18), (344,19), (406,20), (442,21), (443,21), (449,22)])

theorem tilt3149_accepted : groupCheck tilt3149 = true := by
  decide +kernel

def tilt3150 : ℕ × List Task := (3150, [(269,18), (331,18), (412,20), (444,21), (503,21)])

theorem tilt3150_accepted : groupCheck tilt3150 = true := by
  decide +kernel

def tilt3151 : ℕ × List Task := (3151, [(270,18), (271,18), (334,18), (410,20), (445,21)])

theorem tilt3151_accepted : groupCheck tilt3151 = true := by
  decide +kernel

def tilt3152 : ℕ × List Task := (3152, [(272,18), (273,18), (335,18), (413,20), (414,20), (451,22), (452,22), (454,22), (504,21)])

theorem tilt3152_accepted : groupCheck tilt3152 = true := by
  decide +kernel

def tilt3153 : ℕ × List Task := (3153, [(274,18), (415,20), (447,21), (455,22), (457,22), (505,21)])

theorem tilt3153_accepted : groupCheck tilt3153 = true := by
  decide +kernel

def tilt3154 : ℕ × List Task := (3154, [(275,18), (339,18), (352,19), (353,19), (456,22)])

theorem tilt3154_accepted : groupCheck tilt3154 = true := by
  decide +kernel

def tilt3155 : ℕ × List Task := (3155, [(276,18), (277,18), (278,18), (354,19), (458,22), (506,21)])

theorem tilt3155_accepted : groupCheck tilt3155 = true := by
  decide +kernel

def tilt3156 : ℕ × List Task := (3156, [(280,18), (341,18), (342,18), (355,19), (356,19), (459,22), (460,22), (461,22), (462,22)])

theorem tilt3156_accepted : groupCheck tilt3156 = true := by
  decide +kernel

def tilt3157 : ℕ × List Task := (3157, [(279,18), (343,18), (345,18), (346,18), (357,19), (358,19), (359,19), (463,22), (464,22), (507,21)])

theorem tilt3157_accepted : groupCheck tilt3157 = true := by
  decide +kernel

def tilt3158 : ℕ × List Task := (3158, [(281,18), (360,19), (361,19), (433,21), (465,22), (508,21)])

theorem tilt3158_accepted : groupCheck tilt3158 = true := by
  decide +kernel

def tilt3159 : ℕ × List Task := (3159, [(347,18), (364,19), (429,20), (466,22)])

theorem tilt3159_accepted : groupCheck tilt3159 = true := by
  decide +kernel

def tilt3160 : ℕ × List Task := (3160, [(283,18), (284,18), (286,18), (349,18), (350,18), (362,19), (363,19), (365,19), (509,21)])

theorem tilt3160_accepted : groupCheck tilt3160 = true := by
  decide +kernel

def tilt3161 : ℕ × List Task := (3161, [(282,18), (285,18), (288,17), (348,18), (366,19), (367,19), (467,22), (510,21)])

theorem tilt3161_accepted : groupCheck tilt3161 = true := by
  decide +kernel

def tilt3162 : ℕ × List Task := (3162, [(287,18), (289,17), (351,18), (368,19), (468,22)])

theorem tilt3162_accepted : groupCheck tilt3162 = true := by
  decide +kernel

def tilt3163 : ℕ × List Task := (3163, [(291,17), (293,17), (369,19), (469,22), (511,21)])

theorem tilt3163_accepted : groupCheck tilt3163 = true := by
  decide +kernel

def tilt3164 : ℕ × List Task := (3164, [(290,17), (470,22)])

theorem tilt3164_accepted : groupCheck tilt3164 = true := by
  decide +kernel

def tilt3165 : ℕ × List Task := (3165, [(400,20), (401,20), (403,20), (471,22)])

theorem tilt3165_accepted : groupCheck tilt3165 = true := by
  decide +kernel

def tilt3166 : ℕ × List Task := (3166, [(295,17), (370,18), (371,18), (405,20), (472,22)])

theorem tilt3166_accepted : groupCheck tilt3166 = true := by
  decide +kernel

def tilt3167 : ℕ × List Task := (3167, [(372,18), (376,19), (448,21), (473,22)])

theorem tilt3167_accepted : groupCheck tilt3167 = true := by
  decide +kernel

def tilt3168 : ℕ × List Task := (3168, [(296,17), (299,17), (373,18), (374,18), (375,19), (411,20), (474,22)])

theorem tilt3168_accepted : groupCheck tilt3168 = true := by
  decide +kernel

def tilt3169 : ℕ × List Task := (3169, [(377,19), (378,19), (379,19), (380,19), (408,20), (409,20), (475,22)])

theorem tilt3169_accepted : groupCheck tilt3169 = true := by
  decide +kernel

def tilt3170 : ℕ × List Task := (3170, [(302,17)])

theorem tilt3170_accepted : groupCheck tilt3170 = true := by
  decide +kernel

def tilt3171 : ℕ × List Task := (3171, [(381,18), (416,20), (418,20), (476,22), (477,22)])

theorem tilt3171_accepted : groupCheck tilt3171 = true := by
  decide +kernel

def tilt3172 : ℕ × List Task := (3172, [(304,17), (417,20), (419,20), (420,20)])

theorem tilt3172_accepted : groupCheck tilt3172 = true := by
  decide +kernel

def tilt3173 : ℕ × List Task := (3173, [(478,22), (494,21)])

theorem tilt3173_accepted : groupCheck tilt3173 = true := by
  decide +kernel

def tilt3174 : ℕ × List Task := (3174, [(382,18), (421,20), (422,20), (479,22)])

theorem tilt3174_accepted : groupCheck tilt3174 = true := by
  decide +kernel

def tilt3175 : ℕ × List Task := (3175, [(388,19), (423,20), (425,20), (480,22), (481,22)])

theorem tilt3175_accepted : groupCheck tilt3175 = true := by
  decide +kernel

def tilt3176 : ℕ × List Task := (3176, [(383,18), (389,19), (432,21), (496,21)])

theorem tilt3176_accepted : groupCheck tilt3176 = true := by
  decide +kernel

def tilt3177 : ℕ × List Task := (3177, [(426,20), (482,22)])

theorem tilt3177_accepted : groupCheck tilt3177 = true := by
  decide +kernel

def tilt3178 : ℕ × List Task := (3178, [(311,17), (313,17), (428,20), (483,22)])

theorem tilt3178_accepted : groupCheck tilt3178 = true := by
  decide +kernel

def tilt3179 : ℕ × List Task := (3179, [(395,19), (427,20)])

theorem tilt3179_accepted : groupCheck tilt3179 = true := by
  decide +kernel

def block13 : List (ℕ × List Task) := [tilt3140, tilt3141, tilt3142, tilt3143, tilt3144, tilt3145, tilt3146, tilt3147, tilt3148, tilt3149, tilt3150, tilt3151, tilt3152, tilt3153, tilt3154, tilt3155, tilt3156, tilt3157, tilt3158, tilt3159, tilt3160, tilt3161, tilt3162, tilt3163, tilt3164, tilt3165, tilt3166, tilt3167, tilt3168, tilt3169, tilt3170, tilt3171, tilt3172, tilt3173, tilt3174, tilt3175, tilt3176, tilt3177, tilt3178, tilt3179]

theorem block13_accepted : block13.all groupCheck = true := by
  simp only [block13, List.all_cons, List.all_nil, tilt3140_accepted, tilt3141_accepted, tilt3142_accepted, tilt3143_accepted, tilt3144_accepted, tilt3145_accepted, tilt3146_accepted, tilt3147_accepted, tilt3148_accepted, tilt3149_accepted, tilt3150_accepted, tilt3151_accepted, tilt3152_accepted, tilt3153_accepted, tilt3154_accepted, tilt3155_accepted, tilt3156_accepted, tilt3157_accepted, tilt3158_accepted, tilt3159_accepted, tilt3160_accepted, tilt3161_accepted, tilt3162_accepted, tilt3163_accepted, tilt3164_accepted, tilt3165_accepted, tilt3166_accepted, tilt3167_accepted, tilt3168_accepted, tilt3169_accepted, tilt3170_accepted, tilt3171_accepted, tilt3172_accepted, tilt3173_accepted, tilt3174_accepted, tilt3175_accepted, tilt3176_accepted, tilt3177_accepted, tilt3178_accepted, tilt3179_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
