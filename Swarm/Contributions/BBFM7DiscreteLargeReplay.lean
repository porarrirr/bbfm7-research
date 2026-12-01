import Mathlib.Tactic

/-! Exact rational replay for the eight discrete binomial-score bands.
These are scalar comparisons, not an assertion that a Lean proof of the
literal source inequality is already complete. -/
namespace Swarm.BBFM7.DiscreteLargeReplay

structure Row where
  lo : ℚ
  hi : ℚ
  N : ℚ
  f : ℚ
  C : ℚ
  H : ℚ
  sqrtLo : ℚ
  sqrtHi : ℚ

def rows : List Row :=
  [⟨0,1/64,49,13/100,9/8,439/1000,7,7001/1000⟩,
   ⟨1/64,1/32,49,27/200,273/250,77/125,7,7001/1000⟩,
   ⟨1/32,1/16,64,23/200,533/500,72/125,8,8001/1000⟩,
   ⟨1/16,3/32,128,7/100,503/500,209/500,11313/1000,11314/1000⟩,
   ⟨3/32,1/8,192,21/400,951/1000,377/1000,13856/1000,13857/1000⟩,
   ⟨1/8,9/64,256,17/400,893/1000,73/200,16,16001/1000⟩,
   ⟨9/64,5/32,288,1/25,87/100,389/1000,16970/1000,16971/1000⟩,
   ⟨5/32,1/6,320,9/250,169/200,41/100,17888/1000,17889/1000⟩]

def strides : List (ℕ × ℚ) :=
  [(2,7/8),(4,3/4),(8,3/4),(16,3/4),(32,3/4)]

def p (x : ℚ) : ℚ := x/(1+x)
def s (x : ℚ) : ℚ := 1/2+p x

def phaseSq (r : Row) (n : ℚ) : ℚ :=
  (r.C+2*(strides.map (fun (w,c) => min ((w:ℚ)*c) (n*r.hi^(w-1)))).sum)^2/n

def breakAt (r : Row) (w : ℕ) (c : ℚ) : ℚ :=
  (w:ℚ)*c/r.hi^(w-1)

def residualV (r : Row) : ℚ :=
  2*(r.f+1/2048)/(1+r.lo)^2+
    (strides.map (fun (w,_) =>
      2*(w:ℚ)*r.hi^(w-1)/(1+r.lo^w)^2)).sum+
    4*64*r.hi^63

def A (r : Row) : ℚ := 2*(1-r.f)/(1+r.hi)^2
def alpha (r : Row) : ℚ := 2*r.f/(1+r.hi)^2

def beta (r : Row) : ℚ :=
  1/(((List.range 33).map (fun j =>
    (alpha r*r.N)^j/(Nat.factorial j:ℚ))).sum)

def tailPay (r : Row) : ℚ :=
  36*r.N*r.sqrtHi*beta r

def margin (r : Row) : ℚ :=
  let t := 1-2*p r.lo
  A r*(1-beta r)-3/2*(residualV r+r.H^2)-
    r.H/r.sqrtLo-(max 0 (t-s r.lo)+1/2+beta r)/r.N-tailPay r

def check (r : Row) : Bool :=
  let t := 1-2*p r.lo
  let rho := (1+t^2)/2
  decide (0 ≤ r.lo ∧ r.lo < r.hi ∧ r.hi ≤ 1/6 ∧ 0 < r.f ∧ r.f < 1 ∧
    49 ≤ r.N ∧ (r.N ≤ 49 ∨ r.N ≤ 2048*r.lo) ∧
    0 < r.sqrtLo ∧ r.sqrtLo^2 ≤ r.N ∧ r.N ≤ r.sqrtHi^2 ∧
    0 < r.C ∧ (s r.hi)^2 + max 0 (t*(1+rho)/rho-2*s r.lo)*t ≤ r.C^2 ∧
    1/1000 ≤ r.H ∧ 16*64*r.hi^63 < 1/1000000 ∧
    phaseSq r r.N ≤ (r.H-1/1000)^2 ∧
    2 ≤ alpha r*r.N ∧ 4 ≤ A r*r.N ∧
    tailPay r < 1 ∧ 1/25 < margin r) &&
  strides.all (fun (w,c) => decide (breakAt r w c < r.N ∨
      phaseSq r (breakAt r w c) ≤ (r.H-1/1000)^2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_band_replay : rows.all check = true := by
  decide +kernel

#print axioms eight_band_replay
end Swarm.BBFM7.DiscreteLargeReplay
