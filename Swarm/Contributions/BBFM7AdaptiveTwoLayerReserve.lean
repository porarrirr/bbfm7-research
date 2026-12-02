import Swarm.Contributions.BBFM7TwoLayerPolarDamping
import Swarm.Contributions.BBFM7BellmanExactIntegerReplay

/-! The verified two-layer reserve is compatible with the existing ten
adaptive Bellman cells. No independent tilt or additional cell partition
is introduced. The rounded constants are precisely the root and stride-two
merged lower entries from the adaptive scalar ledger. -/
namespace Swarm.BBFM7.AdaptiveTwoLayerReserve
open BellmanExactBreakpoints
noncomputable section

def rootDigits : ℕ → ℕ
  | 0 => 972790
  | 1 => 940312
  | 2 => 880051
  | 3 => 766290
  | 4 => 700919
  | 5 => 661878
  | 6 => 629465
  | 7 => 602611
  | 8 => 580498
  | 9 => 562500
  | _ => 0

def childDigits : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 30
  | 3 => 286
  | 4 => 2876
  | 5 => 7311
  | 6 => 11925
  | 7 => 17419
  | 8 => 23486
  | 9 => 29777
  | _ => 0

def lo (j : ℕ) : ℝ := (left j:ℝ)/288
def hi (j : ℕ) : ℝ := (right j:ℝ)/288
def rootLower (j : ℕ) : ℝ := (rootDigits j:ℝ)/1000000
def childLower (j : ℕ) : ℝ := (childDigits j:ℝ)/1000000

/-- Outward rounding verified by cross multiplication. -/
theorem root_guard (j : ℕ) (hj : j < 10) :
    rootLower j*(1+hi j)^2 ≤ 1 := by
  interval_cases j <;> norm_num [rootLower,rootDigits,hi,right,boundaries]

theorem child_guard (j : ℕ) (hj : j < 10) :
    childLower j*(1+(hi j)^4)^2 ≤ (lo j)^3 := by
  interval_cases j <;> norm_num [childLower,childDigits,lo,hi,left,right,boundaries]

/-- Lower bound on twice the verified reserve divided by the physical N=m*z,
written without division by z or m. -/
def twoLayerLower (j : ℕ) : ℝ :=
  (191/96)*rootLower j+(22/3)*(1-2/2048)*childLower j

theorem actual_reserve_lower (j m : ℕ) (z : ℝ) (hj : j < 10)
    (hm : 2048 ≤ m) (hz : 0 < z) (hl : lo j ≤ z) (hu : z ≤ hi j) :
    (m:ℝ)*z*twoLayerLower j ≤ 2*TwoLayerPolarDamping.reserveCoeff m z := by
  have hl0 : 0 ≤ lo j := by unfold lo; positivity
  have hr0 : 0 ≤ rootLower j := by unfold rootLower; positivity
  have hc0 : 0 ≤ childLower j := by unfold childLower; positivity
  have hdroot : (1+z)^2 ≤ (1+hi j)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hu]) 2
  have hgroot : rootLower j*(1+z)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hdroot hr0).trans (root_guard j hj)
  have hroot : rootLower j*z ≤ TwoLayerPolarDamping.v z := by
    rw [TwoLayerPolarDamping.v_eq z hz.le]
    apply (le_div_iff₀ (show 0 < (1+z)^2 by positivity)).2
    calc
      _ = z*(rootLower j*(1+z)^2) := by ring
      _ ≤ z*1 := mul_le_mul_of_nonneg_left hgroot hz.le
      _ = z := mul_one _
  have hp4 : (z^2)^2 ≤ (hi j)^4 := by
    calc
      (z^2)^2 = z^4 := by ring
      _ ≤ (hi j)^4 := pow_le_pow_left₀ hz.le hu 4
  have hdchild : (1+(z^2)^2)^2 ≤ (1+(hi j)^4)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hp4]) 2
  have hgchild : childLower j*(1+(z^2)^2)^2 ≤ (lo j)^3 :=
    (mul_le_mul_of_nonneg_left hdchild hc0).trans (child_guard j hj)
  have hchild : childLower j*z ≤ TwoLayerPolarDamping.v ((z^2)^2) := by
    rw [TwoLayerPolarDamping.v_eq _ (sq_nonneg _)]
    apply (le_div_iff₀ (show 0 < (1+(z^2)^2)^2 by positivity)).2
    calc
      _ = z*(childLower j*(1+(z^2)^2)^2) := by ring
      _ ≤ z*(lo j)^3 := mul_le_mul_of_nonneg_left hgchild hz.le
      _ ≤ z*z^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 3) hz.le
      _ = _ := by ring
  have hmdiv : m ≤ 2*(m/2)+1 := by omega
  have hmdivR : (m:ℝ) ≤ 2*((m/2:ℕ):ℝ)+1 := by exact_mod_cast hmdiv
  have hmR : (2048:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hfloor : (m:ℝ)*(1/2-1/2048) ≤ ((m/2:ℕ):ℝ) := by
    linarith only [hmdivR,hmR]
  have hmroot := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))
  have hmchild := mul_le_mul hfloor hchild (mul_nonneg hc0 hz.le)
    (Nat.cast_nonneg (m/2) : (0:ℝ) ≤ ((m/2:ℕ):ℝ))
  calc
    _ = (191/96:ℝ)*((m:ℝ)*(rootLower j*z))+
        (44/3:ℝ)*(((m:ℝ)*(1/2-1/2048))*(childLower j*z)) := by
      unfold twoLayerLower
      ring
    _ ≤ (191/96:ℝ)*((m:ℝ)*TwoLayerPolarDamping.v z)+
        (44/3:ℝ)*(((m/2:ℕ):ℝ)*TwoLayerPolarDamping.v ((z^2)^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hmroot (by norm_num))
        (mul_le_mul_of_nonneg_left hmchild (by norm_num))
    _ = _ := by unfold TwoLayerPolarDamping.reserveCoeff; ring

end
end Swarm.BBFM7.AdaptiveTwoLayerReserve

#print axioms Swarm.BBFM7.AdaptiveTwoLayerReserve.actual_reserve_lower
