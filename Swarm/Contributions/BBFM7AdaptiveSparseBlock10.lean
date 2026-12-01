import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2928 : Group := (2928, [(276,21), (277,21), (278,21)])

theorem g2928_ok : groupCheck g2928.1 g2928.2 = true := by decide +kernel

def g2929 : Group := (2929, [(280,21), (394,23)])

theorem g2929_ok : groupCheck g2929.1 g2929.2 = true := by decide +kernel

def g2930 : Group := (2930, [(279,21), (320,21), (321,21)])

theorem g2930_ok : groupCheck g2930.1 g2930.2 = true := by decide +kernel

def g2931 : Group := (2931, [(281,21), (323,21), (328,22)])

theorem g2931_ok : groupCheck g2931.1 g2931.2 = true := by decide +kernel

def g2932 : Group := (2932, [(322,21), (395,23)])

theorem g2932_ok : groupCheck g2932.1 g2932.2 = true := by decide +kernel

def g2933 : Group := (2933, [(283,21), (286,21), (325,21), (326,21), (332,22)])

theorem g2933_ok : groupCheck g2933.1 g2933.2 = true := by decide +kernel

def g2934 : Group := (2934, [(282,21), (284,21), (285,21), (324,21), (396,23)])

theorem g2934_ok : groupCheck g2934.1 g2934.2 = true := by decide +kernel

def g2935 : Group := (2935, [(287,21), (327,21), (337,22)])

theorem g2935_ok : groupCheck g2935.1 g2935.2 = true := by decide +kernel

def g2936 : Group := (2936, [(288,20), (329,21), (336,22), (338,22)])

theorem g2936_ok : groupCheck g2936.1 g2936.2 = true := by decide +kernel

def g2937 : Group := (2937, [(289,20), (293,20), (340,22), (397,23)])

theorem g2937_ok : groupCheck g2937.1 g2937.2 = true := by decide +kernel

def g2938 : Group := (2938, [(290,20), (291,20), (330,21), (331,21), (333,21)])

theorem g2938_ok : groupCheck g2938.1 g2938.2 = true := by decide +kernel

def g2939 : Group := (2939, [(398,23)])

theorem g2939_ok : groupCheck g2939.1 g2939.2 = true := by decide +kernel

def g2941 : Group := (2941, [(334,21), (344,22)])

theorem g2941_ok : groupCheck g2941.1 g2941.2 = true := by decide +kernel

def g2942 : Group := (2942, [(295,20), (335,21), (399,23)])

theorem g2942_ok : groupCheck g2942.1 g2942.2 = true := by decide +kernel

def g2943 : Group := (2943, [(299,20), (339,21)])

theorem g2943_ok : groupCheck g2943.1 g2943.2 = true := by decide +kernel

def g2944 : Group := (2944, [(296,20), (400,24)])

theorem g2944_ok : groupCheck g2944.1 g2944.2 = true := by decide +kernel

def g2946 : Group := (2946, [(302,20), (341,21), (342,21), (353,22)])

theorem g2946_ok : groupCheck g2946.1 g2946.2 = true := by decide +kernel

def g2947 : Group := (2947, [(343,21), (345,21), (346,21), (352,22), (401,23)])

theorem g2947_ok : groupCheck g2947.1 g2947.2 = true := by decide +kernel

def g2948 : Group := (2948, [(304,20), (354,22), (355,22)])

theorem g2948_ok : groupCheck g2948.1 g2948.2 = true := by decide +kernel

def g2949 : Group := (2949, [(357,22), (402,23)])

theorem g2949_ok : groupCheck g2949.1 g2949.2 = true := by decide +kernel

def g2950 : Group := (2950, [(347,21)])

theorem g2950_ok : groupCheck g2950.1 g2950.2 = true := by decide +kernel

def g2951 : Group := (2951, [(349,21), (350,21), (356,22), (358,22), (359,22), (403,23)])

theorem g2951_ok : groupCheck g2951.1 g2951.2 = true := by decide +kernel

def g2952 : Group := (2952, [(348,21), (361,22)])

theorem g2952_ok : groupCheck g2952.1 g2952.2 = true := by decide +kernel

def g2953 : Group := (2953, [(351,21), (360,22), (364,22), (384,23)])

theorem g2953_ok : groupCheck g2953.1 g2953.2 = true := by decide +kernel

def g2954 : Group := (2954, [(311,20), (313,20), (363,22), (385,23), (404,23)])

theorem g2954_ok : groupCheck g2954.1 g2954.2 = true := by decide +kernel

def g2955 : Group := (2955, [(362,22), (365,22), (366,22)])

theorem g2955_ok : groupCheck g2955.1 g2955.2 = true := by decide +kernel

def g2956 : Group := (2956, [(367,22), (368,22), (386,23), (405,23)])

theorem g2956_ok : groupCheck g2956.1 g2956.2 = true := by decide +kernel

def g2957 : Group := (2957, [(318,20), (387,23)])

theorem g2957_ok : groupCheck g2957.1 g2957.2 = true := by decide +kernel

def g2958 : Group := (2958, [(319,20), (369,22)])

theorem g2958_ok : groupCheck g2958.1 g2958.2 = true := by decide +kernel

def g2959 : Group := (2959, [(406,23)])

theorem g2959_ok : groupCheck g2959.1 g2959.2 = true := by decide +kernel

def g2960 : Group := (2960, [(370,21)])

theorem g2960_ok : groupCheck g2960.1 g2960.2 = true := by decide +kernel

def g2961 : Group := (2961, [(371,21), (407,23)])

theorem g2961_ok : groupCheck g2961.1 g2961.2 = true := by decide +kernel

def groups10 : List Group := [g2928, g2929, g2930, g2931, g2932, g2933, g2934, g2935, g2936, g2937, g2938, g2939, g2941, g2942, g2943, g2944, g2946, g2947, g2948, g2949, g2950, g2951, g2952, g2953, g2954, g2955, g2956, g2957, g2958, g2959, g2960, g2961]

theorem groups10_ok : groups10.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups10, List.all_cons, List.all_nil, Bool.true_and,
    g2928_ok, g2929_ok, g2930_ok, g2931_ok, g2932_ok, g2933_ok, g2934_ok, g2935_ok, g2936_ok, g2937_ok, g2938_ok, g2939_ok, g2941_ok, g2942_ok, g2943_ok, g2944_ok, g2946_ok, g2947_ok, g2948_ok, g2949_ok, g2950_ok, g2951_ok, g2952_ok, g2953_ok, g2954_ok, g2955_ok, g2956_ok, g2957_ok, g2958_ok, g2959_ok, g2960_ok, g2961_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
