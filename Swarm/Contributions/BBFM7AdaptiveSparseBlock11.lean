import Swarm.Contributions.BBFM7AdaptiveSparseSchedule

namespace Swarm.BBFM7.AdaptiveSparseSchedule
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def g2962 : Group := (2962, [(372,21), (373,21), (374,21), (376,22), (390,23)])

theorem g2962_ok : groupCheck g2962.1 g2962.2 = true := by decide +kernel

def g2963 : Group := (2963, [(375,22), (391,23), (408,23)])

theorem g2963_ok : groupCheck g2963.1 g2963.2 = true := by decide +kernel

def g2964 : Group := (2964, [(377,22), (378,22), (379,22), (380,22)])

theorem g2964_ok : groupCheck g2964.1 g2964.2 = true := by decide +kernel

def g2965 : Group := (2965, [(381,21), (392,23)])

theorem g2965_ok : groupCheck g2965.1 g2965.2 = true := by decide +kernel

def g2966 : Group := (2966, [(409,23)])

theorem g2966_ok : groupCheck g2966.1 g2966.2 = true := by decide +kernel

def g2968 : Group := (2968, [(410,23)])

theorem g2968_ok : groupCheck g2968.1 g2968.2 = true := by decide +kernel

def g2969 : Group := (2969, [(382,21)])

theorem g2969_ok : groupCheck g2969.1 g2969.2 = true := by decide +kernel

def g2970 : Group := (2970, [(411,23)])

theorem g2970_ok : groupCheck g2970.1 g2970.2 = true := by decide +kernel

def g2971 : Group := (2971, [(383,21)])

theorem g2971_ok : groupCheck g2971.1 g2971.2 = true := by decide +kernel

def g2972 : Group := (2972, [(292,20)])

theorem g2972_ok : groupCheck g2972.1 g2972.2 = true := by decide +kernel

def g2973 : Group := (2973, [(388,22), (412,23)])

theorem g2973_ok : groupCheck g2973.1 g2973.2 = true := by decide +kernel

def g2975 : Group := (2975, [(294,20), (297,20), (389,22), (413,23)])

theorem g2975_ok : groupCheck g2975.1 g2975.2 = true := by decide +kernel

def g2977 : Group := (2977, [(414,23)])

theorem g2977_ok : groupCheck g2977.1 g2977.2 = true := by decide +kernel

def g2978 : Group := (2978, [(256,20), (298,20)])

theorem g2978_ok : groupCheck g2978.1 g2978.2 = true := by decide +kernel

def g2979 : Group := (2979, [(300,20)])

theorem g2979_ok : groupCheck g2979.1 g2979.2 = true := by decide +kernel

def g2980 : Group := (2980, [(257,20), (301,20), (415,23)])

theorem g2980_ok : groupCheck g2980.1 g2980.2 = true := by decide +kernel

def g2981 : Group := (2981, [(259,20)])

theorem g2981_ok : groupCheck g2981.1 g2981.2 = true := by decide +kernel

def g2982 : Group := (2982, [(258,20), (261,20), (303,20), (305,20), (416,23)])

theorem g2982_ok : groupCheck g2982.1 g2982.2 = true := by decide +kernel

def g2983 : Group := (2983, [(260,20), (262,20), (306,20)])

theorem g2983_ok : groupCheck g2983.1 g2983.2 = true := by decide +kernel

def g2984 : Group := (2984, [(395,22), (417,23)])

theorem g2984_ok : groupCheck g2984.1 g2984.2 = true := by decide +kernel

def g2985 : Group := (2985, [(309,20), (314,20), (400,23)])

theorem g2985_ok : groupCheck g2985.1 g2985.2 = true := by decide +kernel

def g2986 : Group := (2986, [(263,20), (264,20), (265,20), (307,20), (418,23)])

theorem g2986_ok : groupCheck g2986.1 g2986.2 = true := by decide +kernel

def g2987 : Group := (2987, [(266,20), (308,20)])

theorem g2987_ok : groupCheck g2987.1 g2987.2 = true := by decide +kernel

def g2988 : Group := (2988, [(267,20), (268,20), (310,20), (397,22)])

theorem g2988_ok : groupCheck g2988.1 g2988.2 = true := by decide +kernel

def g2989 : Group := (2989, [(312,20), (419,23)])

theorem g2989_ok : groupCheck g2989.1 g2989.2 = true := by decide +kernel

def g2990 : Group := (2990, [(317,20)])

theorem g2990_ok : groupCheck g2990.1 g2990.2 = true := by decide +kernel

def g2991 : Group := (2991, [(269,20), (315,20), (316,20), (399,22), (420,23)])

theorem g2991_ok : groupCheck g2991.1 g2991.2 = true := by decide +kernel

def g2992 : Group := (2992, [(270,20), (271,20), (272,20)])

theorem g2992_ok : groupCheck g2992.1 g2992.2 = true := by decide +kernel

def g2993 : Group := (2993, [(273,20), (421,23)])

theorem g2993_ok : groupCheck g2993.1 g2993.2 = true := by decide +kernel

def g2994 : Group := (2994, [(274,20), (320,20), (321,20), (328,21)])

theorem g2994_ok : groupCheck g2994.1 g2994.2 = true := by decide +kernel

def g2995 : Group := (2995, [(275,20), (323,20), (422,23)])

theorem g2995_ok : groupCheck g2995.1 g2995.2 = true := by decide +kernel

def g2996 : Group := (2996, [(276,20), (277,20), (278,20), (322,20), (332,21)])

theorem g2996_ok : groupCheck g2996.1 g2996.2 = true := by decide +kernel

def groups11 : List Group := [g2962, g2963, g2964, g2965, g2966, g2968, g2969, g2970, g2971, g2972, g2973, g2975, g2977, g2978, g2979, g2980, g2981, g2982, g2983, g2984, g2985, g2986, g2987, g2988, g2989, g2990, g2991, g2992, g2993, g2994, g2995, g2996]

theorem groups11_ok : groups11.all (fun g => groupCheck g.1 g.2) = true := by
  simp only [groups11, List.all_cons, List.all_nil, Bool.true_and,
    g2962_ok, g2963_ok, g2964_ok, g2965_ok, g2966_ok, g2968_ok, g2969_ok, g2970_ok, g2971_ok, g2972_ok, g2973_ok, g2975_ok, g2977_ok, g2978_ok, g2979_ok, g2980_ok, g2981_ok, g2982_ok, g2983_ok, g2984_ok, g2985_ok, g2986_ok, g2987_ok, g2988_ok, g2989_ok, g2990_ok, g2991_ok, g2992_ok, g2993_ok, g2994_ok, g2995_ok, g2996_ok]

end Swarm.BBFM7.AdaptiveSparseSchedule
