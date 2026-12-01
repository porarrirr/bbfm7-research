import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Literal rational witnesses for the existing ten physical cells of #507.
No new cell partition. All witnesses are checked in the ten separate modules;
the final scalar guard is independent of the source-law and integral builds. -/
namespace Swarm.BBFM7.AdaptiveScalarCertificate

structure Cell where
  vl : ℚ
  vu : ℚ
  jc : ℚ
  qc : ℚ
  n : ℚ
  nr : ℚ
  D : ℚ
  root : ℚ
  v0 : ℚ
  q : ℚ
  c2 : ℚ
  c4 : ℚ
  c6 : ℚ
  d : ℚ
  dh : ℚ
  s0 : ℚ
  b0 : ℚ
  bd : ℚ
  x0 : ℚ
  e0 : ℚ
  t0 : ℚ
  xh : ℚ
  eh : ℚ
  th : ℚ
  i04 : ℚ
  i06 : ℚ
  id4 : ℚ
  id6 : ℚ
  id8 : ℚ

def grid (x : ℕ) : ℚ := (x:ℚ)/1000000

def data : ℕ → Cell
  | 0 => ⟨grid 1944630, grid 2055693, grid 2123741, grid 13933, grid 49000000, grid 7000000, grid 284000, grid 972790, grid 95286870, grid 76, grid 21408, grid 3920, grid 180, grid 470752, grid 408026, grid 2440374, grid 1414214, grid 1457485, grid 2970000, grid 65591, grid 186945, grid 2420000, grid 105024, grid 378695, grid 4242642, grid 21213210, grid 4932659, grid 26195630, grid 194762220⟩
  | 1 => ⟨grid 1935111, grid 2070895, grid 2157499, grid 29885, grid 49000000, grid 7000000, grid 393000, grid 940312, grid 94820439, grid 163, grid 41195, grid 5566, grid 188, grid 451699, grid 390916, grid 2434394, grid 1414214, grid 1487906, grid 2960000, grid 66147, grid 188200, grid 2310000, grid 115587, grid 437581, grid 4242642, grid 21213210, grid 5469386, grid 30271183, grid 234556945⟩
  | 2 => ⟨grid 1883277, grid 2146419, grid 2319794, grid 60861, grid 64000000, grid 8000000, grid 396000, grid 880051, grid 120529728, grid 269, grid 42977, grid 5571, grid 181, grid 407924, grid 355904, grid 2744650, grid 1414214, grid 1565707, grid 3760000, grid 34146, grid 106160, grid 2680000, grid 83925, grid 383956, grid 4242642, grid 21213210, grid 7056889, grid 43248794, grid 371075926⟩
  | 3 => ⟨grid 1787375, grid 2347841, grid 2782461, grid 134011, grid 135111111, grid 11623730, grid 344000, grid 766290, grid 241494222, grid 311, grid 34172, grid 4435, grid 144, grid 325127, grid 288068, grid 3885021, grid 1414214, grid 1753774, grid 7540000, grid 2075, grid 8596, grid 4340000, grid 21494, grid 161607, grid 4242642, grid 21213210, grid 12443107, grid 95678816, grid 1029984756⟩
  | 4 => ⟨grid 1952324, grid 2338811, grid 3143181, grid 170709, grid 291555555, grid 17074997, grid 408000, grid 700919, grid 569210907, grid 154, grid 44008, grid 3391, grid 66, grid 302633, grid 267081, grid 5964535, grid 1414214, grid 1817783, grid 17780000, grid 7, grid 43, grid 9500000, grid 578, grid 6794, grid 4242642, grid 21213210, grid 14885751, grid 122968666, grid 1422152673⟩
  | 5 => ⟨grid 2083053, grid 2349585, grid 3593872, grid 199883, grid 398222222, grid 19955506, grid 406000, grid 661878, grid 829517994, grid 116, grid 40843, grid 2900, grid 52, grid 291630, grid 251606, grid 7200338, grid 1414214, grid 1851757, grid 25920000, grid 1, grid 8, grid 13040000, grid 73, grid 1085, grid 4242642, grid 21213210, grid 16329800, grid 139987312, grid 1680058949⟩
  | 6 => ⟨grid 2157197, grid 2405991, grid 4020789, grid 237419, grid 469333333, grid 21664102, grid 381000, grid 629465, grid 1012444457, grid 109, grid 34732, grid 2615, grid 50, grid 278417, grid 233867, grid 7954733, grid 1414214, grid 1895188, grid 31630000, grid 1, grid 9, grid 14790000, grid 29, grid 510, grid 4242642, grid 21213210, grid 18336738, grid 164651739, grid 2069848773⟩
  | 7 => ⟨grid 2232165, grid 2462433, grid 4384526, grid 275979, grid 533333333, grid 23094010, grid 367000, grid 602611, grid 1190487999, grid 104, grid 31144, grid 2406, grid 47, grid 269359, grid 218879, grid 8625862, grid 1414214, grid 1926790, grid 37200000, grid 1, grid 9, grid 16280000, grid 14, grid 285, grid 4242642, grid 21213210, grid 19917401, grid 184859249, grid 2402026177⟩
  | 8 => ⟨grid 2306425, grid 2516437, grid 4692176, grid 314353, grid 590222222, grid 24294489, grid 360000, grid 580498, grid 1361303288, grid 101, grid 29002, grid 2249, grid 44, grid 263668, grid 206402, grid 9223960, grid 1414214, grid 1947473, grid 42540000, grid 1, grid 10, grid 17560000, grid 8, grid 184, grid 4242642, grid 21213210, grid 21009604, grid 199205096, grid 2644302052⟩
  | 9 => ⟨grid 2378334, grid 2565791, grid 4948617, grid 351189, grid 640000000, grid 25298221, grid 358000, grid 562500, grid 1522133760, grid 98, grid 27814, grid 2130, grid 41, grid 260600, grid 196211, grid 9753633, grid 1414214, grid 1958903, grid 47560000, grid 1, grid 10, grid 18660000, grid 5, grid 128, grid 4242642, grid 21213210, grid 21633430, grid 207534819, grid 2787305696⟩
  | _ => ⟨grid 1944630, grid 2055693, grid 2123741, grid 13933, grid 49000000, grid 7000000, grid 284000, grid 972790, grid 95286870, grid 76, grid 21408, grid 3920, grid 180, grid 470752, grid 408026, grid 2440374, grid 1414214, grid 1457485, grid 2970000, grid 65591, grid 186945, grid 2420000, grid 105024, grid 378695, grid 4242642, grid 21213210, grid 4932659, grid 26195630, grid 194762220⟩

structure Cert (c : Cell) : Prop where
  vl_pos : 0 < c.vl
  vu_bound : c.vu ≤ 5
  vl_vu : c.vl ≤ c.vu
  n_pos : 0 < c.n
  nr_pos : 0 < c.nr
  nr_sq : c.nr^2 ≤ c.n
  jc_nonneg : 0 ≤ c.jc
  qc_nonneg : 0 ≤ c.qc
  D_nonneg : 0 ≤ c.D
  v0_pos : 0 < c.v0
  v0_lower : c.v0 ≤ c.vl*c.n
  q_nonneg : 0 ≤ c.q
  c2_nonneg : 0 ≤ c.c2
  c4_nonneg : 0 ≤ c.c4
  c6_nonneg : 0 ≤ c.c6
  d_pos : 0 < c.d
  dh_pos : 0 < c.dh
  s0_pos : 0 < c.s0
  cutoff : 16*c.s0^2 ≤ c.v0
  q_guard : c.qc ≤ c.q*(c.vl^2*c.n)
  c2_guard : (32/31:ℚ)*c.D^2 ≤ c.c2*(2*c.vl)
  c4_guard : (32/31:ℚ)*c.D*c.jc ≤ c.c4*(6*c.nr*c.vl^2)
  c6_guard : (32/31:ℚ)*c.jc^2 ≤ c.c6*(72*c.n*c.vl^3)
  dh_guard : c.dh*c.vu ≤ (9/10:ℚ)*(c.root-2/c.n)
  b0_nonneg : 0 ≤ c.b0
  bd_nonneg : 0 ≤ c.bd
  b0_sq : 1 ≤ (1/2:ℚ)*c.b0^2
  bd_sq : 1 ≤ c.d*c.bd^2
  x0_nonneg : 0 ≤ c.x0
  xh_nonneg : 0 ≤ c.xh
  x0_bound : c.x0 ≤ (1/2:ℚ)*c.s0^2
  xh_bound : c.xh ≤ c.dh*c.s0^2
  e0_guard : 1 ≤ c.e0*(1+c.x0/16)^16
  eh_guard : 1 ≤ c.eh*(1+c.xh/16)^16
  t0_guard : c.e0*(c.s0/(2*(1/2:ℚ))+1/(4*(1/2:ℚ)^2*c.s0)) ≤ c.t0
  th_guard : c.eh*(c.s0/(2*c.dh)+1/(4*c.dh^2*c.s0)) ≤ c.th
  i04_guard : (3/(4*(1/2:ℚ)^2))*c.b0 ≤ c.i04
  i06_guard : (15/(8*(1/2:ℚ)^3))*c.b0 ≤ c.i06
  id4_guard : (3/(4*c.d^2))*c.bd ≤ c.id4
  id6_guard : (15/(8*c.d^3))*c.bd ≤ c.id6
  id8_guard : (105/(16*c.d^4))*c.bd ≤ c.id8
  i04_nonneg : 0 ≤ c.i04
  margin : c.th+1/50000+3/50+c.t0+c.i04/(12*c.v0)+c.q*c.i06+c.c2*c.id4+c.c4*c.id6+c.c6*c.id8 ≤ 5/4

end Swarm.BBFM7.AdaptiveScalarCertificate
