import Swarm.Contributions.BBFM7BellmanExactIntegerData
import Swarm.Contributions.BBFM7PolarDyadicBudget

/-! The original #507 ten physical cells, variance upper caps and the
#508 two-layer reserve. Literal directed-grid witnesses are verified
by closed rational comparisons, separately from the signed moments. -/
namespace Swarm.BBFM7.AdaptiveTwoLayerReserve
open BellmanExactBreakpoints PolarDyadicBudget Finset

def lowQ (j : ℕ) : ℚ := (left j:ℚ)/288
def highQ (j : ℕ) : ℚ := (right j:ℚ)/288
def upperRows : ℕ → List ℕ
  | 0 => [1000000,13889,3,1,1,1]
  | 1 => [972791,31238,31,1,1,1]
  | 2 => [940313,65844,288,1,1,1]
  | 3 => [880052,141130,2886,2,1,1]
  | 4 => [766291,186797,7346,11,1,1]
  | 5 => [700920,212774,12001,34,1,1]
  | 6 => [661879,235078,17564,82,1,1]
  | 7 => [629466,252751,23718,166,1,1]
  | 8 => [602612,266409,30101,292,1,1]
  | 9 => [580499,276660,36341,458,1,1]
  | _ => []
def upperNum (j i : ℕ) : ℕ := (upperRows j).getD i 0
def varianceNum (j : ℕ) : ℕ := [2055693,2070895,2146419,2347841,2338811,2349585,2405991,2462433,2516437,2565791].getD j 0
def dampingNum (j : ℕ) : ℕ := [470752,451699,407924,325127,302633,291630,278417,269359,263668,260600].getD j 0

def exactReserveQ (j : ℕ) : ℚ :=
  (191/192:ℚ)/(1+highQ j)^2+
    (11/3:ℚ)*(1-2/2048)*(lowQ j)^3/(1+(highQ j)^4)^2

set_option maxRecDepth 10000

private theorem high_guard_0 (i : ℕ) (hi : i<6) :
    (highQ 0)^(W i-1)/(1+(lowQ 0)^(W i))^2 ≤ (upperNum 0 i:ℚ)/1000000 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem high_guard_1 (i : ℕ) (hi : i<6) :
    (highQ 1)^(W i-1)/(1+(lowQ 1)^(W i))^2 ≤ (upperNum 1 i:ℚ)/1000000 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem high_guard_2 (i : ℕ) (hi : i<6) :
    (highQ 2)^(W i-1)/(1+(lowQ 2)^(W i))^2 ≤ (upperNum 2 i:ℚ)/1000000 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem high_guard_3 (i : ℕ) (hi : i<6) :
    (highQ 3)^(W i-1)/(1+(lowQ 3)^(W i))^2 ≤ (upperNum 3 i:ℚ)/1000000 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem high_guard_4 (i : ℕ) (hi : i<6) :
    (highQ 4)^(W i-1)/(1+(lowQ 4)^(W i))^2 ≤ (upperNum 4 i:ℚ)/1000000 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem high_guard_5 (i : ℕ) (hi : i<6) :
    (highQ 5)^(W i-1)/(1+(lowQ 5)^(W i))^2 ≤ (upperNum 5 i:ℚ)/1000000 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem high_guard_6 (i : ℕ) (hi : i<6) :
    (highQ 6)^(W i-1)/(1+(lowQ 6)^(W i))^2 ≤ (upperNum 6 i:ℚ)/1000000 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem high_guard_7 (i : ℕ) (hi : i<6) :
    (highQ 7)^(W i-1)/(1+(lowQ 7)^(W i))^2 ≤ (upperNum 7 i:ℚ)/1000000 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem high_guard_8 (i : ℕ) (hi : i<6) :
    (highQ 8)^(W i-1)/(1+(lowQ 8)^(W i))^2 ≤ (upperNum 8 i:ℚ)/1000000 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem high_guard_9 (i : ℕ) (hi : i<6) :
    (highQ 9)^(W i-1)/(1+(lowQ 9)^(W i))^2 ≤ (upperNum 9 i:ℚ)/1000000 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem high_guard (j i : ℕ) (hj : j<10) (hi : i<6) :
    (highQ j)^(W i-1)/(1+(lowQ j)^(W i))^2 ≤ (upperNum j i:ℚ)/1000000 := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact high_guard_0 i hi
  · exact high_guard_1 i hi
  · exact high_guard_2 i hi
  · exact high_guard_3 i hi
  · exact high_guard_4 i hi
  · exact high_guard_5 i hi
  · exact high_guard_6 i hi
  · exact high_guard_7 i hi
  · exact high_guard_8 i hi
  · exact high_guard_9 i hi

theorem sum_guard (j : ℕ) (hj : j<10) :
    (∑ i ∈ range 6, 2*W i*upperNum j i)+1 ≤ varianceNum j := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem rate_guard (j : ℕ) (hj : j<10) :
    ((dampingNum j:ℚ)/1000000)*((varianceNum j:ℚ)/1000000) ≤ exactReserveQ j := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Swarm.BBFM7.AdaptiveTwoLayerReserve
