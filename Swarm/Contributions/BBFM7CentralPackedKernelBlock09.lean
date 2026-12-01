import Swarm.Contributions.BBFM7CentralPackedEngine

/-! Closed concrete replay block 09, with a separate kernel decision per tilt.
These declarations deliberately do not use the external GMP results. -/
open Swarm.BBFM7.CentralPackedEngine

namespace Swarm.BBFM7.CentralPackedKernelReplay

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def tilt2971 : ℕ × List Task := (2971, [(383,21)])

theorem tilt2971_accepted : groupCheck tilt2971 = true := by
  decide +kernel

def tilt2972 : ℕ × List Task := (2972, [(292,20)])

theorem tilt2972_accepted : groupCheck tilt2972 = true := by
  decide +kernel

def tilt2973 : ℕ × List Task := (2973, [(388,22), (412,23)])

theorem tilt2973_accepted : groupCheck tilt2973 = true := by
  decide +kernel

def tilt2975 : ℕ × List Task := (2975, [(294,20), (297,20), (389,22), (413,23)])

theorem tilt2975_accepted : groupCheck tilt2975 = true := by
  decide +kernel

def tilt2977 : ℕ × List Task := (2977, [(414,23)])

theorem tilt2977_accepted : groupCheck tilt2977 = true := by
  decide +kernel

def tilt2978 : ℕ × List Task := (2978, [(256,20), (298,20)])

theorem tilt2978_accepted : groupCheck tilt2978 = true := by
  decide +kernel

def tilt2979 : ℕ × List Task := (2979, [(300,20)])

theorem tilt2979_accepted : groupCheck tilt2979 = true := by
  decide +kernel

def tilt2980 : ℕ × List Task := (2980, [(257,20), (301,20), (415,23)])

theorem tilt2980_accepted : groupCheck tilt2980 = true := by
  decide +kernel

def tilt2981 : ℕ × List Task := (2981, [(259,20)])

theorem tilt2981_accepted : groupCheck tilt2981 = true := by
  decide +kernel

def tilt2982 : ℕ × List Task := (2982, [(258,20), (261,20), (303,20), (305,20), (416,23)])

theorem tilt2982_accepted : groupCheck tilt2982 = true := by
  decide +kernel

def tilt2983 : ℕ × List Task := (2983, [(260,20), (262,20), (306,20)])

theorem tilt2983_accepted : groupCheck tilt2983 = true := by
  decide +kernel

def tilt2984 : ℕ × List Task := (2984, [(395,22), (417,23)])

theorem tilt2984_accepted : groupCheck tilt2984 = true := by
  decide +kernel

def tilt2985 : ℕ × List Task := (2985, [(309,20), (314,20), (400,23)])

theorem tilt2985_accepted : groupCheck tilt2985 = true := by
  decide +kernel

def tilt2986 : ℕ × List Task := (2986, [(263,20), (264,20), (265,20), (307,20), (418,23)])

theorem tilt2986_accepted : groupCheck tilt2986 = true := by
  decide +kernel

def tilt2987 : ℕ × List Task := (2987, [(266,20), (308,20)])

theorem tilt2987_accepted : groupCheck tilt2987 = true := by
  decide +kernel

def tilt2988 : ℕ × List Task := (2988, [(267,20), (268,20), (310,20), (397,22)])

theorem tilt2988_accepted : groupCheck tilt2988 = true := by
  decide +kernel

def tilt2989 : ℕ × List Task := (2989, [(312,20), (419,23)])

theorem tilt2989_accepted : groupCheck tilt2989 = true := by
  decide +kernel

def tilt2990 : ℕ × List Task := (2990, [(317,20)])

theorem tilt2990_accepted : groupCheck tilt2990 = true := by
  decide +kernel

def tilt2991 : ℕ × List Task := (2991, [(269,20), (315,20), (316,20), (399,22), (420,23)])

theorem tilt2991_accepted : groupCheck tilt2991 = true := by
  decide +kernel

def tilt2992 : ℕ × List Task := (2992, [(270,20), (271,20), (272,20)])

theorem tilt2992_accepted : groupCheck tilt2992 = true := by
  decide +kernel

def tilt2993 : ℕ × List Task := (2993, [(273,20), (421,23)])

theorem tilt2993_accepted : groupCheck tilt2993 = true := by
  decide +kernel

def tilt2994 : ℕ × List Task := (2994, [(274,20), (320,20), (321,20), (328,21)])

theorem tilt2994_accepted : groupCheck tilt2994 = true := by
  decide +kernel

def tilt2995 : ℕ × List Task := (2995, [(275,20), (323,20), (422,23)])

theorem tilt2995_accepted : groupCheck tilt2995 = true := by
  decide +kernel

def tilt2996 : ℕ × List Task := (2996, [(276,20), (277,20), (278,20), (322,20), (332,21)])

theorem tilt2996_accepted : groupCheck tilt2996 = true := by
  decide +kernel

def tilt2997 : ℕ × List Task := (2997, [(280,20), (325,20), (326,20)])

theorem tilt2997_accepted : groupCheck tilt2997 = true := by
  decide +kernel

def tilt2998 : ℕ × List Task := (2998, [(279,20), (324,20), (337,21), (423,23)])

theorem tilt2998_accepted : groupCheck tilt2998 = true := by
  decide +kernel

def tilt2999 : ℕ × List Task := (2999, [(281,20), (327,20), (336,21), (338,21)])

theorem tilt2999_accepted : groupCheck tilt2999 = true := by
  decide +kernel

def tilt3000 : ℕ × List Task := (3000, [(329,20), (340,21), (385,22), (424,23)])

theorem tilt3000_accepted : groupCheck tilt3000 = true := by
  decide +kernel

def tilt3001 : ℕ × List Task := (3001, [(283,20), (284,20), (286,20), (384,22)])

theorem tilt3001_accepted : groupCheck tilt3001 = true := by
  decide +kernel

def tilt3002 : ℕ × List Task := (3002, [(282,20), (285,20), (330,20), (331,20), (333,20), (386,22), (387,22), (425,23)])

theorem tilt3002_accepted : groupCheck tilt3002 = true := by
  decide +kernel

def tilt3003 : ℕ × List Task := (3003, [(287,20), (288,19), (407,22)])

theorem tilt3003_accepted : groupCheck tilt3003 = true := by
  decide +kernel

def tilt3004 : ℕ × List Task := (3004, [(289,19), (293,19), (334,20), (344,21), (390,22), (391,22), (426,23)])

theorem tilt3004_accepted : groupCheck tilt3004 = true := by
  decide +kernel

def tilt3005 : ℕ × List Task := (3005, [(291,19), (335,20), (393,22)])

theorem tilt3005_accepted : groupCheck tilt3005 = true := by
  decide +kernel

def tilt3006 : ℕ × List Task := (3006, [(290,19), (392,22), (427,23)])

theorem tilt3006_accepted : groupCheck tilt3006 = true := by
  decide +kernel

def tilt3007 : ℕ × List Task := (3007, [(339,20), (394,22), (396,22)])

theorem tilt3007_accepted : groupCheck tilt3007 = true := by
  decide +kernel

def tilt3008 : ℕ × List Task := (3008, [(398,22), (428,23)])

theorem tilt3008_accepted : groupCheck tilt3008 = true := by
  decide +kernel

def tilt3009 : ℕ × List Task := (3009, [(295,19), (341,20), (342,20), (353,21)])

theorem tilt3009_accepted : groupCheck tilt3009 = true := by
  decide +kernel

def tilt3010 : ℕ × List Task := (3010, [(299,19), (343,20), (345,20), (346,20), (352,21)])

theorem tilt3010_accepted : groupCheck tilt3010 = true := by
  decide +kernel

def tilt3011 : ℕ × List Task := (3011, [(296,19), (354,21), (355,21), (429,22)])

theorem tilt3011_accepted : groupCheck tilt3011 = true := by
  decide +kernel

def tilt3012 : ℕ × List Task := (3012, [(357,21), (402,22)])

theorem tilt3012_accepted : groupCheck tilt3012 = true := by
  decide +kernel

def block09 : List (ℕ × List Task) := [tilt2971, tilt2972, tilt2973, tilt2975, tilt2977, tilt2978, tilt2979, tilt2980, tilt2981, tilt2982, tilt2983, tilt2984, tilt2985, tilt2986, tilt2987, tilt2988, tilt2989, tilt2990, tilt2991, tilt2992, tilt2993, tilt2994, tilt2995, tilt2996, tilt2997, tilt2998, tilt2999, tilt3000, tilt3001, tilt3002, tilt3003, tilt3004, tilt3005, tilt3006, tilt3007, tilt3008, tilt3009, tilt3010, tilt3011, tilt3012]

theorem block09_accepted : block09.all groupCheck = true := by
  simp only [block09, List.all_cons, List.all_nil, tilt2971_accepted, tilt2972_accepted, tilt2973_accepted, tilt2975_accepted, tilt2977_accepted, tilt2978_accepted, tilt2979_accepted, tilt2980_accepted, tilt2981_accepted, tilt2982_accepted, tilt2983_accepted, tilt2984_accepted, tilt2985_accepted, tilt2986_accepted, tilt2987_accepted, tilt2988_accepted, tilt2989_accepted, tilt2990_accepted, tilt2991_accepted, tilt2992_accepted, tilt2993_accepted, tilt2994_accepted, tilt2995_accepted, tilt2996_accepted, tilt2997_accepted, tilt2998_accepted, tilt2999_accepted, tilt3000_accepted, tilt3001_accepted, tilt3002_accepted, tilt3003_accepted, tilt3004_accepted, tilt3005_accepted, tilt3006_accepted, tilt3007_accepted, tilt3008_accepted, tilt3009_accepted, tilt3010_accepted, tilt3011_accepted, tilt3012_accepted, Bool.true_and]

end Swarm.BBFM7.CentralPackedKernelReplay
