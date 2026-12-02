import Swarm.Contributions.BBFM7LargeTiltIntegerData
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.Order

/-! Exact scalar witnesses on the original #507 cells. The real interpretation
uses the original Taylor-6 Gaussian ledger and #508's verified two-layer reserve.
Every witness is separately checked as a closed rational proposition. -/
namespace Swarm.BBFM7.AdaptiveScalar
open BellmanExactBreakpoints

structure Cell (α : Type) where
  L : α
  U : α
  J : α
  Q4 : α
  root : α
  child : α
  sn : α
  v0 : α
  s0 : α
  d : α
  dh : α
  qq : α
  c2 : α
  c4 : α
  c6 : α
  b0 : α
  bd : α
  e0 : α
  eh : α
  t0 : α
  th : α
  i04 : α
  i06 : α
  id4 : α
  id6 : α
  id8 : α

def scaled (x : ℕ) : ℚ := (x:ℚ)/1000000

def mkCell (L U J Q4 root child sn v0 s0 d dh qq c2 c4 c6 b0 bd e0 eh t0 th i04 i06 id4 id6 id8 : ℕ) : Cell ℚ :=
  ⟨scaled L, scaled U, scaled J, scaled Q4, scaled root, scaled child, scaled sn, scaled v0, scaled s0, scaled d, scaled dh, scaled qq, scaled c2, scaled c4, scaled c6, scaled b0, scaled bd, scaled e0, scaled eh, scaled t0, scaled th, scaled i04, scaled i06, scaled id4, scaled id6, scaled id8⟩

def data (j : Fin 10) : Cell ℚ :=
  match j.val with
  | 0 => mkCell 1944630 2055693 2123741 13933 972790 0 7000000 95286870 2440374 470752 408026 76 21408 3920 180 1253567 1291922 52614 89139 149958 321417 3760701 18803505 4372335 23219950 172638300
  | 1 => mkCell 1935111 2070895 2157499 29885 940312 2 7000000 94820439 2434394 451699 390916 163 41195 5566 188 1253567 1318888 53347 99568 151782 376938 3760701 18803505 4848096 26832559 207912696
  | 2 => mkCell 1883277 2146419 2319794 60861 880051 30 8000000 120529728 2744650 407924 355904 269 42977 5571 181 1253567 1387851 25358 69881 78838 319705 3760701 18803505 6255265 38335971 328923767
  | 3 => mkCell 1787375 2347841 2782461 134011 766290 286 11623730 241494222 3885021 325127 288068 311 34172 4435 144 1253567 1554554 1420 15216 5883 114405 3760701 18803505 11029635 84810205 912983904
  | 4 => mkCell 1952324 2338811 3143181 170709 700919 2876 17074997 569210908 5964535 302633 267081 154 44008 3391 66 1253567 1611292 16 454 99 5337 3760701 18803505 13194809 109000085 1260603760
  | 5 => mkCell 2083053 2349585 3593872 199883 661878 7311 19955506 829517994 7200338 291630 251606 116 40843 2900 52 1253567 1641407 2 86 15 1278 3760701 18803505 14474823 124085511 1489213348
  | 6 => mkCell 2157197 2405991 4020789 237419 629465 11925 21664102 1012444458 7954733 278417 233867 109 34732 2615 50 1253567 1679904 1 44 9 774 3760701 18803505 16253776 145948129 1834724358
  | 7 => mkCell 2232165 2462433 4384526 275979 602611 17419 23094010 1190488000 8625862 269359 218879 104 31144 2406 47 1253567 1707917 1 26 9 529 3760701 18803505 17654892 163860239 2129169015
  | 8 => mkCell 2306425 2516437 4692176 314353 580498 23486 24294489 1361303288 9223960 263668 206402 101 29002 2249 44 1253567 1726250 1 17 10 391 3760701 18803505 18623023 176576443 2343923232
  | _ => mkCell 2378334 2565791 4948617 351189 562500 29777 25298221 1522133760 9753633 260600 196211 98 27814 2130 41 1253567 1736382 1 12 10 307 3760701 18803505 19175992 183960016 2470683255

noncomputable def castCell (c : Cell ℚ) : Cell ℝ :=
  ⟨(c.L:ℝ), (c.U:ℝ), (c.J:ℝ), (c.Q4:ℝ), (c.root:ℝ), (c.child:ℝ), (c.sn:ℝ), (c.v0:ℝ), (c.s0:ℝ), (c.d:ℝ), (c.dh:ℝ), (c.qq:ℝ), (c.c2:ℝ), (c.c4:ℝ), (c.c6:ℝ), (c.b0:ℝ), (c.bd:ℝ), (c.e0:ℝ), (c.eh:ℝ), (c.t0:ℝ), (c.th:ℝ), (c.i04:ℝ), (c.i06:ℝ), (c.id4:ℝ), (c.id6:ℝ), (c.id8:ℝ)⟩

noncomputable def realData (j : Fin 10) : Cell ℝ := castCell (data j)
def count (j : Fin 10) : ℚ := (baseNum j.val:ℚ)/288
def normWitness (j : Fin 10) : ℚ := (witness j.val:ℚ)/1000
noncomputable def realCount (j : Fin 10) : ℝ := (count j:ℝ)
noncomputable def realWitness (j : Fin 10) : ℝ := (normWitness j:ℝ)

def reserveRate {α : Type} [Field α] (c : Cell α) : α :=
  (191/192)*c.root+(11/3)*(1-2/2048)*c.child

def taylor6 {α : Type} [Field α] (x : α) : α :=
  1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720

structure PhysicalCert {α : Type} [Field α] [LE α] [LT α]
    (c : Cell α) (n D : α) : Prop where
  n_pos : 0 < n
  D_nonneg : 0 ≤ D
  L_pos : 0 < c.L
  LU : c.L ≤ c.U
  U_cap : c.U ≤ 5
  J_nonneg : 0 ≤ c.J
  Q_nonneg : 0 ≤ c.Q4
  root_nonneg : 0 ≤ c.root
  child_nonneg : 0 ≤ c.child
  sn_nonneg : 0 ≤ c.sn
  sn_sq : c.sn^2 ≤ n
  v0_pos : 0 < c.v0
  v0_bound : c.v0 ≤ c.L*n
  s0_pos : 0 < c.s0
  cutoff : 16*c.s0^2 ≤ c.v0
  d_pos : 0 < c.d
  dh_pos : 0 < c.dh
  q_nonneg : 0 ≤ c.qq
  c2_nonneg : 0 ≤ c.c2
  c4_nonneg : 0 ≤ c.c4
  c6_nonneg : 0 ≤ c.c6
  reserve : c.d*c.U ≤ reserveRate c
  high : c.dh*c.U ≤ (9/10)*(c.root-2/n)
  quartic : c.Q4 ≤ c.qq*c.L^2*n
  second : (32/31)*D^2 ≤ c.c2*2*c.L
  fourth : (32/31)*D*c.J ≤ c.c4*6*c.L^2*c.sn
  sixth : (32/31)*c.J^2 ≤ c.c6*72*c.L^3*n

structure ScalarCert {α : Type} [Field α] [LE α] [LT α]
    (c : Cell α) : Prop where
  b0_nonneg : 0 ≤ c.b0
  bd_nonneg : 0 ≤ c.bd
  b0_sq : 22/7 ≤ 4*(1/2)*c.b0^2
  bd_sq : 22/7 ≤ 4*c.d*c.bd^2
  e0_nonneg : 0 ≤ c.e0
  eh_nonneg : 0 ≤ c.eh
  e0_guard : 1 ≤ c.e0*taylor6 ((1/2)*c.s0^2)
  eh_guard : 1 ≤ c.eh*taylor6 (c.dh*c.s0^2)
  t0_guard : c.e0*(c.s0/(2*(1/2))+1/(4*(1/2)^2*c.s0)) ≤ c.t0
  th_guard : c.eh*(c.s0/(2*c.dh)+1/(4*c.dh^2*c.s0)) ≤ c.th
  i04_guard : (3/(4*(1/2)^2))*c.b0 ≤ c.i04
  i06_guard : (15/(8*(1/2)^3))*c.b0 ≤ c.i06
  id4_guard : (3/(4*c.d^2))*c.bd ≤ c.id4
  id6_guard : (15/(8*c.d^3))*c.bd ≤ c.id6
  id8_guard : (105/(16*c.d^4))*c.bd ≤ c.id8
  i04_nonneg : 0 ≤ c.i04
  margin : c.th+1/50000+1/5+c.t0+c.i04/(12*c.v0)+c.qq*c.i06+c.c2*c.id4+c.c4*c.id6+c.c6*c.id8 ≤ 5/4

/- Exact copies of the directed row expressions of #507. The
compatibility checks prove the new literal witnesses dominate these
expressions rather than trusting a generated floating-point table. -/
def grid : ℕ := 1000000
def down (x : ℚ) : ℚ := ((⌊x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ)
def up (x : ℚ) : ℚ := -down (-x)
def pad : ℚ := 1/10^12
def lo (j : Fin 10) : ℚ := (left j.val:ℚ)/288
def hi (j : Fin 10) : ℚ := (right j.val:ℚ)/288
def rlo (j : Fin 10) (w : ℕ) : ℚ :=
  down ((lo j)^(w-1)/(1+(hi j)^w)^2)
def rhi (j : Fin 10) (w : ℕ) : ℚ :=
  up ((hi j)^(w-1)/(1+(lo j)^w)^2)
def den (j : Fin 10) (w : ℕ) : ℚ :=
  1-hi j*rhi j w*min 4 (((w:ℚ)/4)^2)
def prhi (j : Fin 10) (w : ℕ) : ℚ :=
  (1-(lo j)^w)/(1+(lo j)^w)
def cubicRow (j : Fin 10) (w : ℕ) : ℚ :=
  up ((w:ℚ)^2*max (2*rhi j w*prhi j w/den j w)
    (8*rhi j (2*w)*prhi j (2*w)/den j (2*w)))
def fourthRow (j : Fin 10) (w : ℕ) : ℚ :=
  up ((w:ℚ)^3*2*rhi j w*(hi j*rhi j w)/(4*den j w))
def strides : List ℕ := [1,2,4,8,16,32]
def lowerSum (j : Fin 10) : ℚ :=
  (strides.map (fun (w : ℕ) => 2*(w:ℚ)*rlo j w*(1-(w:ℚ)/2048))).sum
def upperSum (j : Fin 10) : ℚ :=
  (strides.map (fun (w : ℕ) => 2*(w:ℚ)*rhi j w)).sum+pad
def cubicSum (j : Fin 10) : ℚ := (strides.map (cubicRow j)).sum+pad
def quarticSum (j : Fin 10) : ℚ := 2*((strides.map (fourthRow j)).sum+pad)

structure CapsCert (j : Fin 10) : Prop where
  root_eq : (data j).root = rlo j 1
  child_eq : (data j).child = rlo j 4
  lower : (data j).L ≤ lowerSum j
  upper : upperSum j ≤ (data j).U
  cubic : cubicSum j ≤ (data j).J
  quartic : quarticSum j ≤ (data j).Q4

end Swarm.BBFM7.AdaptiveScalar
