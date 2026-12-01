import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 08, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt2928 : ℕ × List Task := (2928, [(276,21), (277,21), (278,21)])

theorem tilt2928_accepted : groupCheck tilt2928 = true := by
  decide +kernel

def tilt2929 : ℕ × List Task := (2929, [(280,21), (394,23)])

theorem tilt2929_accepted : groupCheck tilt2929 = true := by
  decide +kernel

def tilt2930 : ℕ × List Task := (2930, [(279,21), (320,21), (321,21)])

theorem tilt2930_accepted : groupCheck tilt2930 = true := by
  decide +kernel

def tilt2931 : ℕ × List Task := (2931, [(281,21), (323,21), (328,22)])

theorem tilt2931_accepted : groupCheck tilt2931 = true := by
  decide +kernel

def tilt2932 : ℕ × List Task := (2932, [(322,21), (395,23)])

theorem tilt2932_accepted : groupCheck tilt2932 = true := by
  decide +kernel

def tilt2933 : ℕ × List Task := (2933, [(283,21), (286,21), (325,21), (326,21), (332,22)])

theorem tilt2933_accepted : groupCheck tilt2933 = true := by
  decide +kernel

def tilt2934 : ℕ × List Task := (2934, [(282,21), (284,21), (285,21), (324,21), (396,23)])

theorem tilt2934_accepted : groupCheck tilt2934 = true := by
  decide +kernel

def tilt2935 : ℕ × List Task := (2935, [(287,21), (327,21), (337,22)])

theorem tilt2935_accepted : groupCheck tilt2935 = true := by
  decide +kernel

def tilt2936 : ℕ × List Task := (2936, [(288,20), (329,21), (336,22), (338,22)])

theorem tilt2936_accepted : groupCheck tilt2936 = true := by
  decide +kernel

def tilt2937 : ℕ × List Task := (2937, [(289,20), (293,20), (340,22), (397,23)])

theorem tilt2937_accepted : groupCheck tilt2937 = true := by
  decide +kernel

def tilt2938 : ℕ × List Task := (2938, [(290,20), (291,20), (330,21), (331,21), (333,21)])

theorem tilt2938_accepted : groupCheck tilt2938 = true := by
  decide +kernel

def tilt2939 : ℕ × List Task := (2939, [(398,23)])

theorem tilt2939_accepted : groupCheck tilt2939 = true := by
  decide +kernel

def tilt2941 : ℕ × List Task := (2941, [(334,21), (344,22)])

theorem tilt2941_accepted : groupCheck tilt2941 = true := by
  decide +kernel

def tilt2942 : ℕ × List Task := (2942, [(295,20), (335,21), (399,23)])

theorem tilt2942_accepted : groupCheck tilt2942 = true := by
  decide +kernel

def tilt2943 : ℕ × List Task := (2943, [(299,20), (339,21)])

theorem tilt2943_accepted : groupCheck tilt2943 = true := by
  decide +kernel

def tilt2944 : ℕ × List Task := (2944, [(296,20), (400,24)])

theorem tilt2944_accepted : groupCheck tilt2944 = true := by
  decide +kernel

def tilt2946 : ℕ × List Task := (2946, [(302,20), (341,21), (342,21), (353,22)])

theorem tilt2946_accepted : groupCheck tilt2946 = true := by
  decide +kernel

def tilt2947 : ℕ × List Task := (2947, [(343,21), (345,21), (346,21), (352,22), (401,23)])

theorem tilt2947_accepted : groupCheck tilt2947 = true := by
  decide +kernel

def tilt2948 : ℕ × List Task := (2948, [(304,20), (354,22), (355,22)])

theorem tilt2948_accepted : groupCheck tilt2948 = true := by
  decide +kernel

def tilt2949 : ℕ × List Task := (2949, [(357,22), (402,23)])

theorem tilt2949_accepted : groupCheck tilt2949 = true := by
  decide +kernel

def tilt2950 : ℕ × List Task := (2950, [(347,21)])

theorem tilt2950_accepted : groupCheck tilt2950 = true := by
  decide +kernel

def tilt2951 : ℕ × List Task := (2951, [(349,21), (350,21), (356,22), (358,22), (359,22), (403,23)])

theorem tilt2951_accepted : groupCheck tilt2951 = true := by
  decide +kernel

def tilt2952 : ℕ × List Task := (2952, [(348,21), (361,22)])

theorem tilt2952_accepted : groupCheck tilt2952 = true := by
  decide +kernel

def tilt2953 : ℕ × List Task := (2953, [(351,21), (360,22), (364,22), (384,23)])

theorem tilt2953_accepted : groupCheck tilt2953 = true := by
  decide +kernel

def tilt2954 : ℕ × List Task := (2954, [(311,20), (313,20), (363,22), (385,23), (404,23)])

theorem tilt2954_accepted : groupCheck tilt2954 = true := by
  decide +kernel

def tilt2955 : ℕ × List Task := (2955, [(362,22), (365,22), (366,22)])

theorem tilt2955_accepted : groupCheck tilt2955 = true := by
  decide +kernel

def tilt2956 : ℕ × List Task := (2956, [(367,22), (368,22), (386,23), (405,23)])

theorem tilt2956_accepted : groupCheck tilt2956 = true := by
  decide +kernel

def tilt2957 : ℕ × List Task := (2957, [(318,20), (387,23)])

theorem tilt2957_accepted : groupCheck tilt2957 = true := by
  decide +kernel

def tilt2958 : ℕ × List Task := (2958, [(319,20), (369,22)])

theorem tilt2958_accepted : groupCheck tilt2958 = true := by
  decide +kernel

def tilt2959 : ℕ × List Task := (2959, [(406,23)])

theorem tilt2959_accepted : groupCheck tilt2959 = true := by
  decide +kernel

def tilt2960 : ℕ × List Task := (2960, [(370,21)])

theorem tilt2960_accepted : groupCheck tilt2960 = true := by
  decide +kernel

def tilt2961 : ℕ × List Task := (2961, [(371,21), (407,23)])

theorem tilt2961_accepted : groupCheck tilt2961 = true := by
  decide +kernel

def tilt2962 : ℕ × List Task := (2962, [(372,21), (373,21), (374,21), (376,22), (390,23)])

theorem tilt2962_accepted : groupCheck tilt2962 = true := by
  decide +kernel

def tilt2963 : ℕ × List Task := (2963, [(375,22), (391,23), (408,23)])

theorem tilt2963_accepted : groupCheck tilt2963 = true := by
  decide +kernel

def tilt2964 : ℕ × List Task := (2964, [(377,22), (378,22), (379,22), (380,22)])

theorem tilt2964_accepted : groupCheck tilt2964 = true := by
  decide +kernel

def tilt2965 : ℕ × List Task := (2965, [(381,21), (392,23)])

theorem tilt2965_accepted : groupCheck tilt2965 = true := by
  decide +kernel

def tilt2966 : ℕ × List Task := (2966, [(409,23)])

theorem tilt2966_accepted : groupCheck tilt2966 = true := by
  decide +kernel

def tilt2968 : ℕ × List Task := (2968, [(410,23)])

theorem tilt2968_accepted : groupCheck tilt2968 = true := by
  decide +kernel

def tilt2969 : ℕ × List Task := (2969, [(382,21)])

theorem tilt2969_accepted : groupCheck tilt2969 = true := by
  decide +kernel

def tilt2970 : ℕ × List Task := (2970, [(411,23)])

theorem tilt2970_accepted : groupCheck tilt2970 = true := by
  decide +kernel

def block08 : List (ℕ × List Task) := [tilt2928, tilt2929, tilt2930, tilt2931, tilt2932, tilt2933, tilt2934, tilt2935, tilt2936, tilt2937, tilt2938, tilt2939, tilt2941, tilt2942, tilt2943, tilt2944, tilt2946, tilt2947, tilt2948, tilt2949, tilt2950, tilt2951, tilt2952, tilt2953, tilt2954, tilt2955, tilt2956, tilt2957, tilt2958, tilt2959, tilt2960, tilt2961, tilt2962, tilt2963, tilt2964, tilt2965, tilt2966, tilt2968, tilt2969, tilt2970]

theorem block08_accepted : block08.all groupCheck = true := by
  simp only [block08, List.all_cons, List.all_nil, tilt2928_accepted, tilt2929_accepted, tilt2930_accepted, tilt2931_accepted, tilt2932_accepted, tilt2933_accepted, tilt2934_accepted, tilt2935_accepted, tilt2936_accepted, tilt2937_accepted, tilt2938_accepted, tilt2939_accepted, tilt2941_accepted, tilt2942_accepted, tilt2943_accepted, tilt2944_accepted, tilt2946_accepted, tilt2947_accepted, tilt2948_accepted, tilt2949_accepted, tilt2950_accepted, tilt2951_accepted, tilt2952_accepted, tilt2953_accepted, tilt2954_accepted, tilt2955_accepted, tilt2956_accepted, tilt2957_accepted, tilt2958_accepted, tilt2959_accepted, tilt2960_accepted, tilt2961_accepted, tilt2962_accepted, tilt2963_accepted, tilt2964_accepted, tilt2965_accepted, tilt2966_accepted, tilt2968_accepted, tilt2969_accepted, tilt2970_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
