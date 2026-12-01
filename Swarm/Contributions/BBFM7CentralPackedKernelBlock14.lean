import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 14, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt3180 : ℕ × List Task := (3180, [(484,22)])

theorem tilt3180_accepted : groupCheck tilt3180 = true := by
  decide +kernel

def tilt3181 : ℕ × List Task := (3181, [(318,17), (319,17), (397,19), (431,20), (485,22), (486,22)])

theorem tilt3181_accepted : groupCheck tilt3181 = true := by
  decide +kernel

def tilt3182 : ℕ × List Task := (3182, [(434,20)])

theorem tilt3182_accepted : groupCheck tilt3182 = true := by
  decide +kernel

def tilt3183 : ℕ × List Task := (3183, [(399,19), (437,20), (487,21)])

theorem tilt3183_accepted : groupCheck tilt3183 = true := by
  decide +kernel

def tilt3184 : ℕ × List Task := (3184, [(436,20)])

theorem tilt3184_accepted : groupCheck tilt3184 = true := by
  decide +kernel

def tilt3185 : ℕ × List Task := (3185, [(450,21), (488,21), (489,21)])

theorem tilt3185_accepted : groupCheck tilt3185 = true := by
  decide +kernel

def tilt3187 : ℕ × List Task := (3187, [(407,19), (446,20), (453,21), (490,21)])

theorem tilt3187_accepted : groupCheck tilt3187 = true := by
  decide +kernel

def tilt3189 : ℕ × List Task := (3189, [(491,21)])

theorem tilt3189_accepted : groupCheck tilt3189 = true := by
  decide +kernel

def tilt3190 : ℕ × List Task := (3190, [(492,21), (493,21)])

theorem tilt3190_accepted : groupCheck tilt3190 = true := by
  decide +kernel

def tilt3210 : ℕ × List Task := (3210, [(494,20)])

theorem tilt3210_accepted : groupCheck tilt3210 = true := by
  decide +kernel

def tilt3212 : ℕ × List Task := (3212, [(292,17), (495,20)])

theorem tilt3212_accepted : groupCheck tilt3212 = true := by
  decide +kernel

def tilt3213 : ℕ × List Task := (3213, [(294,17), (496,20)])

theorem tilt3213_accepted : groupCheck tilt3213 = true := by
  decide +kernel

def tilt3214 : ℕ × List Task := (3214, [(297,17), (497,20)])

theorem tilt3214_accepted : groupCheck tilt3214 = true := by
  decide +kernel

def tilt3215 : ℕ × List Task := (3215, [(385,19), (498,20)])

theorem tilt3215_accepted : groupCheck tilt3215 = true := by
  decide +kernel

def tilt3216 : ℕ × List Task := (3216, [(298,17), (300,17), (384,19), (424,20), (499,20), (500,20)])

theorem tilt3216_accepted : groupCheck tilt3216 = true := by
  decide +kernel

def tilt3217 : ℕ × List Task := (3217, [(301,17), (386,19), (387,19)])

theorem tilt3217_accepted : groupCheck tilt3217 = true := by
  decide +kernel

def tilt3218 : ℕ × List Task := (3218, [(501,20), (502,20)])

theorem tilt3218_accepted : groupCheck tilt3218 = true := by
  decide +kernel

def tilt3219 : ℕ × List Task := (3219, [(303,17), (305,17), (314,17), (390,19), (391,19)])

theorem tilt3219_accepted : groupCheck tilt3219 = true := by
  decide +kernel

def tilt3220 : ℕ × List Task := (3220, [(430,20), (503,20)])

theorem tilt3220_accepted : groupCheck tilt3220 = true := by
  decide +kernel

def tilt3221 : ℕ × List Task := (3221, [(392,19), (393,19), (504,20), (505,20)])

theorem tilt3221_accepted : groupCheck tilt3221 = true := by
  decide +kernel

def tilt3222 : ℕ × List Task := (3222, [(306,17), (307,17), (394,19), (396,19), (435,20)])

theorem tilt3222_accepted : groupCheck tilt3222 = true := by
  decide +kernel

def tilt3223 : ℕ × List Task := (3223, [(308,17), (398,19), (506,20)])

theorem tilt3223_accepted : groupCheck tilt3223 = true := by
  decide +kernel

def tilt3224 : ℕ × List Task := (3224, [(309,17), (438,20), (439,20), (440,20), (441,20), (442,20), (449,21), (507,20)])

theorem tilt3224_accepted : groupCheck tilt3224 = true := by
  decide +kernel

def tilt3225 : ℕ × List Task := (3225, [(310,17), (312,17), (402,19), (404,19), (443,20), (508,20)])

theorem tilt3225_accepted : groupCheck tilt3225 = true := by
  decide +kernel

def tilt3226 : ℕ × List Task := (3226, [(328,18), (444,20), (445,20), (509,20), (510,20)])

theorem tilt3226_accepted : groupCheck tilt3226 = true := by
  decide +kernel

def tilt3227 : ℕ × List Task := (3227, [(315,17), (316,17), (317,17), (332,18), (451,21), (452,21), (454,21)])

theorem tilt3227_accepted : groupCheck tilt3227 = true := by
  decide +kernel

def tilt3228 : ℕ × List Task := (3228, [(406,19), (447,20), (455,21), (457,21), (511,20)])

theorem tilt3228_accepted : groupCheck tilt3228 = true := by
  decide +kernel

def tilt3229 : ℕ × List Task := (3229, [(337,18), (412,19), (456,21)])

theorem tilt3229_accepted : groupCheck tilt3229 = true := by
  decide +kernel

def tilt3230 : ℕ × List Task := (3230, [(320,17), (321,17), (336,18), (410,19), (413,19), (458,21)])

theorem tilt3230_accepted : groupCheck tilt3230 = true := by
  decide +kernel

def tilt3231 : ℕ × List Task := (3231, [(323,17), (338,18), (414,19), (415,19), (459,21), (460,21), (461,21), (462,21)])

theorem tilt3231_accepted : groupCheck tilt3231 = true := by
  decide +kernel

def tilt3232 : ℕ × List Task := (3232, [(322,17), (340,18), (463,21), (464,21), (465,21), (466,21)])

theorem tilt3232_accepted : groupCheck tilt3232 = true := by
  decide +kernel

def tilt3233 : ℕ × List Task := (3233, [(325,17), (326,17)])

theorem tilt3233_accepted : groupCheck tilt3233 = true := by
  decide +kernel

def tilt3234 : ℕ × List Task := (3234, [(324,17), (327,17), (468,21)])

theorem tilt3234_accepted : groupCheck tilt3234 = true := by
  decide +kernel

def tilt3235 : ℕ × List Task := (3235, [(256,17), (329,17), (344,18), (467,21), (469,21), (470,21), (471,21), (472,21), (473,21)])

theorem tilt3235_accepted : groupCheck tilt3235 = true := by
  decide +kernel

def tilt3236 : ℕ × List Task := (3236, [(330,17), (333,17), (433,20), (474,21), (475,21)])

theorem tilt3236_accepted : groupCheck tilt3236 = true := by
  decide +kernel

def tilt3237 : ℕ × List Task := (3237, [(331,17), (429,19), (476,21), (477,21)])

theorem tilt3237_accepted : groupCheck tilt3237 = true := by
  decide +kernel

def tilt3238 : ℕ × List Task := (3238, [(257,17), (334,17), (478,21), (481,21)])

theorem tilt3238_accepted : groupCheck tilt3238 = true := by
  decide +kernel

def tilt3239 : ℕ × List Task := (3239, [(259,17), (335,17), (352,18), (353,18), (479,21), (480,21)])

theorem tilt3239_accepted : groupCheck tilt3239 = true := by
  decide +kernel

def tilt3240 : ℕ × List Task := (3240, [(258,17), (260,17), (354,18), (482,21), (483,21)])

theorem tilt3240_accepted : groupCheck tilt3240 = true := by
  decide +kernel

def tilt3241 : ℕ × List Task := (3241, [(261,17), (339,17), (355,18), (356,18), (485,21), (486,21)])

theorem tilt3241_accepted : groupCheck tilt3241 = true := by
  decide +kernel

def block14 : List (ℕ × List Task) := [tilt3180, tilt3181, tilt3182, tilt3183, tilt3184, tilt3185, tilt3187, tilt3189, tilt3190, tilt3210, tilt3212, tilt3213, tilt3214, tilt3215, tilt3216, tilt3217, tilt3218, tilt3219, tilt3220, tilt3221, tilt3222, tilt3223, tilt3224, tilt3225, tilt3226, tilt3227, tilt3228, tilt3229, tilt3230, tilt3231, tilt3232, tilt3233, tilt3234, tilt3235, tilt3236, tilt3237, tilt3238, tilt3239, tilt3240, tilt3241]

theorem block14_accepted : block14.all groupCheck = true := by
  simp only [block14, List.all_cons, List.all_nil, tilt3180_accepted, tilt3181_accepted, tilt3182_accepted, tilt3183_accepted, tilt3184_accepted, tilt3185_accepted, tilt3187_accepted, tilt3189_accepted, tilt3190_accepted, tilt3210_accepted, tilt3212_accepted, tilt3213_accepted, tilt3214_accepted, tilt3215_accepted, tilt3216_accepted, tilt3217_accepted, tilt3218_accepted, tilt3219_accepted, tilt3220_accepted, tilt3221_accepted, tilt3222_accepted, tilt3223_accepted, tilt3224_accepted, tilt3225_accepted, tilt3226_accepted, tilt3227_accepted, tilt3228_accepted, tilt3229_accepted, tilt3230_accepted, tilt3231_accepted, tilt3232_accepted, tilt3233_accepted, tilt3234_accepted, tilt3235_accepted, tilt3236_accepted, tilt3237_accepted, tilt3238_accepted, tilt3239_accepted, tilt3240_accepted, tilt3241_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
