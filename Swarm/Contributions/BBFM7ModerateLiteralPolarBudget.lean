import Swarm.Contributions.BBFM7ModerateLedgerPolarRows
import Swarm.Contributions.BBFM7ActualMixtureError

/-! Literal finite-layer transport of the directed scalar bounds.
No distributional assumption is used: each supported carry path satisfies
the same cubic bound and the zero-carry reference satisfies the quartic bound. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateLiteralPolarBudget
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ModerateLedgerPolarRows SingleGeometricLedger
noncomputable section
set_option maxHeartbeats 4000000

def phaseCost (p t : ℝ) : ℝ := cubic p t * t^3/6
def amplitudeCost (p t : ℝ) : ℝ := quartic p t * t^4/2

def Qbudget (lo hi a : ℚ) : ℝ := ∑ i ∈ range 9, (Qrow a (row lo hi i):ℝ)
def Jbudget (lo hi a : ℚ) : ℝ := ∑ i ∈ range 9, (Jrow a (row lo hi i):ℝ)

/-- A literal unmerged reference term, including the floor capacity. -/
private theorem reference_layer (m w : ℕ) (q Q theta : ℝ)
    (hq : 0 ≤ q) (hQ : (w:ℝ)^3*q ≤ Q) :
    (2*(m/w):ℕ)*(q*((w:ℝ)*theta)^4/2) ≤ (m:ℝ)*Q*theta^4 := by
  have hn : ((m/w:ℕ):ℝ)*(w:ℝ) ≤ (m:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self m w
  calc
    _ = ((m/w:ℕ):ℝ)*(w:ℝ)*((w:ℝ)^3*q)*theta^4 := by push_cast; ring
    _ ≤ (m:ℝ)*((w:ℝ)^3*q)*theta^4 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) (by positivity)

/-- The actual two multiplicities are 2(cap-lag) and lag.  Their
combined cubic coefficient is bounded by the same cap times the
maximum of the two costs; no independent lag law is introduced. -/
private theorem phase_layer (m w l : ℕ) (p q J theta : ℝ)
    (hl : l ≤ m/w) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ theta)
    (hJ : (w:ℝ)^2*max (2*p) (8*q) ≤ J) :
    ((2*(m/w-l):ℕ):ℝ)*(p*((w:ℝ)*theta)^3/6)+
      (l:ℝ)*(q*(2*(w:ℝ)*theta)^3/6) ≤ (m:ℝ)*J*theta^3/6 := by
  let C : ℝ := (m/w:ℕ)
  let L : ℝ := l
  let R := max (2*p) (8*q)
  have hLC : L ≤ C := by dsimp [L,C]; exact_mod_cast hl
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R := (show 0 ≤ 2*p by positivity).trans (le_max_left _ _)
  have hcap : C*(w:ℝ) ≤ (m:ℝ) := by dsimp [C]; exact_mod_cast Nat.div_mul_le_self m w
  have hcomb : (C-L)*(2*p)+L*(8*q) ≤ C*R := by
    calc
      _ ≤ (C-L)*R+L*R :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hLC))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)
      _ = _ := by ring
  calc
    _ = ((C-L)*(2*p)+L*(8*q))*((w:ℝ)*theta)^3/6 := by
      dsimp [C,L]; push_cast [Nat.cast_sub hl]; ring
    _ ≤ C*R*((w:ℝ)*theta)^3/6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb (by positivity)) (by norm_num)
    _ = C*(w:ℝ)*((w:ℝ)^2*R)*theta^3/6 := by ring
    _ ≤ (m:ℝ)*((w:ℝ)^2*R)*theta^3/6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcap (by positivity)) (by positivity)) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by positivity)) (by positivity)) (by norm_num)

/-- The exact bit list of the first nine layers, evaluated at a real
frequency in a directed cell, is bounded by its unchanged ledger sums. -/
theorem literal_retained_budget (m : ℕ) (lo hi a : ℚ) (z theta : ℝ)
    (lag : ℕ → ℕ) (hcap : CapOK 9 m lag)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (ht : 0 ≤ theta) (hta : theta ≤ (a:ℝ))
    (hg : ∀ i < 9, rowGood (row lo hi i) = true)
    (hd : ∀ i < 9, 0 < den1 a (row lo hi i) ∧ 0 < den2 a (row lo hi i)) :
    bitSum (fun b => amplitudeCost b.1 (b.2*theta)) (actualBits 9 m z (fun _ => 0))
      ≤ (m:ℝ)*Qbudget lo hi a*theta^4 ∧
    bitSum (fun b => phaseCost b.1 (b.2*theta)) (actualBits 9 m z lag)
      ≤ (m:ℝ)*Jbudget lo hi a*theta^3/6 := by
  have hr (i : ℕ) (hi' : i < 9) := row_rate_sound lo hi a z theta i hl hzl hzh ht hta (hg i hi') (hd i hi').1 (hd i hi').2
  constructor
  · rw [actual_bitSum]
    simp only [levelRow_div,levelTilt_pow, Nat.sub_zero,Nat.cast_zero,zero_mul,add_zero,amplitudeCost]
    unfold Qbudget
    rw [Finset.mul_sum,← Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi'
    have h := hr i (Finset.mem_range.mp hi')
    have hb := reference_layer m (2^i) (quartic (prob (z^(2^i:ℕ))) ((2:ℝ)^i*theta))
      (Qrow a (row lo hi i):ℝ) theta h.1 (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.2.2.2.1)
    simpa only [Nat.cast_pow,Nat.cast_ofNat, probability,prob] using hb
  · rw [actual_bitSum]
    simp only [levelRow_div,levelTilt_pow,phaseCost]
    unfold Jbudget
    rw [Finset.mul_sum,← Finset.sum_mul,← Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi'
    have hi9 := Finset.mem_range.mp hi'
    have h := hr i hi9
    have hb := phase_layer m (2^i) (lag i)
      (cubic (prob (z^(2^i:ℕ))) ((2:ℝ)^i*theta))
      (cubic (prob ((z^(2^i:ℕ))^2)) (2*(2:ℝ)^i*theta))
      (Jrow a (row lo hi i):ℝ) theta (hcap i hi9) h.2.1 h.2.2.1 ht
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.2.2.2.2)
    simpa only [Nat.cast_pow,Nat.cast_ofNat, probability,prob,mul_assoc] using hb

end
#print axioms literal_retained_budget
end Swarm.BBFM7.ModerateLiteralPolarBudget
