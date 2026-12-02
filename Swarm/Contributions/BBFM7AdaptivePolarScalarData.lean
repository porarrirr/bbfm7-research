import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Finite directed rational certificate for the original ten #507 physical cells.
All constants are proposed witnesses; every field of Cert is a separate
closed rational check. This module imports no source-law or integral candidate. -/
namespace Swarm.BBFM7.AdaptivePolarScalar

structure Cell where
  lo : ℕ
  hi : ℕ
  witness : ℕ
  n : ℚ
  ns : ℚ
  vl : ℚ
  vu : ℚ
  j3 : ℚ
  q4 : ℚ
  r : ℚ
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

def scale (x : ℕ) : ℚ := (x:ℚ)/1000000
def D (c : Cell) : ℚ := (c.witness:ℚ)/1000

def mkCell (lo hi witness n ns vl vu j3 q4 r root v0 q c2 c4 c6 d dh s0 b0 bd x0 e0 t0 xh eh th i04 i06 id4 id6 id8 : ℕ) : Cell :=
  ⟨lo,hi,witness,scale n,scale ns,scale vl,scale vu,scale j3,scale q4,scale r,scale root,scale v0,scale q,scale c2,scale c4,scale c6,scale d,scale dh,scale s0,scale b0,scale bd,scale x0,scale e0,scale t0,scale xh,scale eh,scale th,scale i04,scale i06,scale id4,scale id6,scale id8⟩

def data (i : Fin 10) : Cell :=
  match i.val with
  | 0 => mkCell 0 4 284 49000000 7000000 1944630 2055693 2123741 13933 1935446 972790 95286870 76 21408 3920 180 470752 408026 2440374 1253567 1291922 2977712 58007 165329 2429968 96124 346604 3760701 18803505 4372335 23219950 172638300
  | 1 => mkCell 4 9 393 49000000 7000000 1935111 2070895 2157499 29885 1870843 940312 94820439 163 41195 5566 188 451699 390916 2434394 1253567 1318888 2963137 58786 167257 2316675 106816 404376 3760701 18803505 4848096 26832559 207912696
  | 2 => mkCell 9 19 396 64000000 8000000 1883277 2146419 2319794 60861 1751154 880051 120529728 269 42977 5571 181 407924 355904 2744650 1253567 1387851 3766551 28415 88343 2681061 76181 348527 3760701 18803505 6255265 38335971 328923767
  | 3 => mkCell 19 41 344 135111111 11623730 1787375 2347841 2782461 134011 1526693 766290 241494222 311 34172 4435 144 325126 288068 3885021 1253567 1554557 7546694 1141 4727 4347922 16962 127533 3760701 18803505 11029724 84811151 912996896
  | 4 => mkCell 41 56 408 291555555 17074997 1952324 2338811 3143181 170709 1415606 700919 569210907 154 44008 3391 66 302633 267081 5964535 1253567 1611292 17787838 1 7 9501587 244 2868 3760701 18803505 13194809 109000085 1260603760
  | 5 => mkCell 56 66 406 398222222 19955506 2083053 2349585 3593872 199883 1370423 661878 829517994 116 40843 2900 52 291630 251606 7200338 1253567 1641407 25922433 1 8 13044479 18 268 3760701 18803505 14474823 124085511 1489213348
  | 6 => mkCell 66 75 381 469333333 21664102 2157197 2405991 4020789 237419 1339737 629465 1012444457 109 34732 2615 50 278416 233867 7954733 1253567 1679907 31638888 1 9 14798583 6 106 3760701 18803505 16253921 145949955 1834753903
  | 7 => mkCell 75 83 367 533333333 23094010 2232165 2462433 4384526 275979 1326559 602611 1190487999 104 31144 2406 47 269359 218879 8625862 1253567 1707917 37202747 1 9 16285800 2 41 3760701 18803505 17654892 163860239 2129169015
  | 8 => mkCell 83 90 360 590222222 24294489 2306425 2516437 4692176 314353 1327011 580498 1361303288 101 29002 2249 44 263668 206402 9223960 1253567 1726250 42540719 1 10 17560978 1 23 3760701 18803505 18623023 176576443 2343923232
  | _ => mkCell 90 96 358 640000000 25298221 2378334 2565791 4948617 351189 1337292 562500 1522133760 98 27814 2130 41 260600 196211 9753633 1253567 1736382 47566678 1 10 18666211 1 26 3760701 18803505 19175992 183960016 2470683255

structure Cert (c : Cell) : Prop where
  n_pos : 0<c.n
  ns_pos : 0<c.ns
  vl_pos : 0<c.vl
  vu_pos : 0<c.vu
  vu_le : c.vu≤5
  j3_nn : 0≤c.j3
  q4_nn : 0≤c.q4
  r_pos : 0<c.r
  root_nn : 0≤c.root
  D_nn : 0≤D c
  n_floor : c.n≤max 49 (2048*(c.lo:ℚ)/288)
  sqrt_n : c.ns^2≤c.n
  v0_pos : 0<c.v0
  v0_bound : c.v0≤c.n*c.vl
  q_nn : 0≤c.q
  c2_nn : 0≤c.c2
  c4_nn : 0≤c.c4
  c6_nn : 0≤c.c6
  d_pos : 0<c.d
  dh_pos : 0<c.dh
  s0_pos : 0<c.s0
  q_bound : c.q4≤c.q*c.vl^2*c.n
  c2_bound : (32/31:ℚ)*(D c)^2≤c.c2*2*c.vl
  c4_bound : (32/31:ℚ)*D c*c.j3≤c.c4*6*c.ns*c.vl^2
  c6_bound : (32/31:ℚ)*c.j3^2≤c.c6*72*c.n*c.vl^3
  d_bound : c.d*c.vu≤c.r/2
  dh_bound : c.dh*c.vu≤(9/10:ℚ)*(c.root-2/c.n)
  cut : 16*c.s0^2≤c.v0
  b0_nn : 0≤c.b0
  bd_nn : 0≤c.bd
  b0_sq : (22/7:ℚ)≤4*(1/2:ℚ)*c.b0^2
  bd_sq : (22/7:ℚ)≤4*c.d*c.bd^2
  x0_nn : 0≤c.x0
  xh_nn : 0≤c.xh
  x0_le : c.x0≤(1/2:ℚ)*c.s0^2
  xh_le : c.xh≤c.dh*c.s0^2
  e0_guard : 1≤c.e0*(1+c.x0/32)^32
  eh_guard : 1≤c.eh*(1+c.xh/32)^32
  t0_guard : c.e0*(c.s0/(2*(1/2:ℚ))+1/(4*(1/2:ℚ)^2*c.s0))≤c.t0
  th_guard : c.eh*(c.s0/(2*c.dh)+1/(4*c.dh^2*c.s0))≤c.th
  i04_guard : (3/(4*(1/2:ℚ)^2))*c.b0≤c.i04
  i06_guard : (15/(8*(1/2:ℚ)^3))*c.b0≤c.i06
  id4_guard : (3/(4*c.d^2))*c.bd≤c.id4
  id6_guard : (15/(8*c.d^3))*c.bd≤c.id6
  id8_guard : (105/(16*c.d^4))*c.bd≤c.id8
  i04_nn : 0≤c.i04
  margin : c.th+1/50000+1/5+c.t0+c.i04/(12*c.v0)+c.q*c.i06+c.c2*c.id4+c.c4*c.id6+c.c6*c.id8≤5/4

private theorem cert0 : Cert (data 0) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cert1 : Cert (data 1) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cert2 : Cert (data 2) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cert3 : Cert (data 3) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cert4 : Cert (data 4) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cert5 : Cert (data 5) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cert6 : Cert (data 6) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cert7 : Cert (data 7) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cert8 : Cert (data 8) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem cert9 : Cert (data 9) := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem cert_all (i : Fin 10) : Cert (data i) := by
  match i with
  | ⟨0, _⟩ => exact cert0
  | ⟨1, _⟩ => exact cert1
  | ⟨2, _⟩ => exact cert2
  | ⟨3, _⟩ => exact cert3
  | ⟨4, _⟩ => exact cert4
  | ⟨5, _⟩ => exact cert5
  | ⟨6, _⟩ => exact cert6
  | ⟨7, _⟩ => exact cert7
  | ⟨8, _⟩ => exact cert8
  | ⟨9, _⟩ => exact cert9

end Swarm.BBFM7.AdaptivePolarScalar
