import Swarm.Contributions.BBFM7LiteralEdgeMoments

/-! Row-uniform rational constants for the direct (undeleted) source edge.
The finite check is over k only, not over original rows. -/
namespace Swarm.BBFM7.DirectSourceEdgeBudget
open Finset
open Swarm.BBFM7.LiteralEdgeMoments

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def Y (k : ℕ) : ℚ := ((k : ℚ)+3)^2/4000
def a (k : ℕ) : ℚ := ((k : ℚ)-1)/4096
def R (M k : ℕ) : ℚ := (64/127)*((k : ℚ)+3)/(M : ℚ)
def T (M : ℕ) : ℚ := 2*(M : ℚ)
def gap (k l : ℕ) : ℚ := (k : ℚ)-2*(l : ℚ)
def count (k : ℕ) : ℕ := (k-1)/2+1
def term (k l : ℕ) : ℚ :=
  ((k : ℚ)/gap k l)^2 *
    (2/(gap k l*(gap k l+1))+2*a k/gap k l+(a k)^2+
      (2*(l : ℚ)/(k : ℚ))^2)
def rsum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => rsum f n+f n
lemma rsum_eq (f : ℕ → ℚ) (n : ℕ) : rsum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [rsum]
  | succ n ih => rw [rsum, sum_range_succ, ih]
def varianceBudget (k : ℕ) : ℚ :=
  rsum (fun l => (Y k)^l*term k l) (count k)
def boundary (k : ℕ) : ℚ := (Y k)^((k+1)/2)/(1-Y k)
def meanLower (k : ℕ) : ℚ := (1-Y k)*(1-1/(k : ℚ)-a k)

lemma Y_nonneg (k : ℕ) : 0 ≤ Y k := by unfold Y; positivity
lemma Y_lt_one (k : ℕ) (hk : k ≤ 31) : Y k < 1 := by
  have h : (k : ℚ) ≤ 31 := by exact_mod_cast hk
  unfold Y
  nlinarith [mul_nonneg (show 0 ≤ 31-(k : ℚ) by linarith)
    (show 0 ≤ (k : ℚ)+37 by positivity)]
lemma a_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ a k := by
  have h : (1 : ℚ) ≤ k := by exact_mod_cast hk
  unfold a
  exact div_nonneg (sub_nonneg.mpr h) (by norm_num)
lemma mean_factor_nonneg (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 31) :
    0 ≤ 1-1/(k : ℚ)-a k := by
  interval_cases k <;> decide +kernel
lemma R_nonneg (M k : ℕ) : 0 ≤ R M k := by unfold R; positivity
lemma T_nonneg (M : ℕ) : 0 ≤ T M := by unfold T; positivity

lemma geom (k n : ℕ) :
    (1-Y k)*rsum (fun i => (Y k)^i) n = 1-(Y k)^n := by
  induction n with
  | zero => simp [rsum]
  | succ n ih => rw [rsum,mul_add,ih,pow_succ]; ring

/-- A fixed relative margin 1/(20(k+1)) survives at every k=4,...,31.
No original coefficient rows occur in this rational decision. -/
theorem scalar_payment (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 31) :
    (k : ℚ)*varianceBudget k+((k : ℚ)+1)*boundary k ≤
      (1-1/20)*(meanLower k)^2 := by
  interval_cases k <;> decide +kernel

theorem geometric_ratio (M k : ℕ) (hM : 2048 ≤ M) :
    T M*(R M k)^2 ≤ Y k := by
  have hm : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hmq : (2048 : ℚ) ≤ M := by exact_mod_cast hM
  have hc : 2*(64/127 : ℚ)^2*4000 ≤ (2048 : ℚ) := by norm_num
  have hcoef : 2*(64/127 : ℚ)^2*4000 ≤ (M : ℚ) := hc.trans hmq
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ((k : ℚ)+3))
  unfold T R Y
  apply (mul_le_mul_iff_right₀ (show 0 < (M : ℚ)^2*4000 by positivity)).mp
  calc
    _ = (M : ℚ)*(2*(64/127)^2*4000*((k : ℚ)+3)^2) := by
      field_simp [hm.ne'] <;> ring
    _ ≤ (M : ℚ)*((M : ℚ)*((k : ℚ)+3)^2) :=
      mul_le_mul_of_nonneg_left hmul hm.le
    _ = _ := by ring

/-- The reverse leading ratio is uniform in the unbounded row parameter;
the denominator reserve uses j+1<=32<=M/64. -/
theorem reverse_step (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmw : Monotone w)
    (M k j : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 31)
    (hj : j ≤ k) :
    leading w M j ≤ R M k*leading w M (j+1) := by
  have hm : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hmq : (2048 : ℚ) ≤ M := by exact_mod_cast hM
  have hkq : (4 : ℚ) ≤ k := by exact_mod_cast hk
  have hkq' : (k : ℚ) ≤ 31 := by exact_mod_cast hk'
  have hjq : (j : ℚ) ≤ k := by exact_mod_cast hj
  by_cases hz : j=0
  · subst j
    have hf := leading_forward_zero w hmw M
    have hr : 1 ≤ R M k*(M : ℚ) := by
      unfold R
      field_simp [hm.ne']
      linarith
    apply (mul_le_mul_iff_right₀ hm).mp
    calc
      _ ≤ leading w M 1 := by simpa only [mul_comm] using hf
      _ ≤ (R M k*(M : ℚ))*leading w M 1 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (leading_nonneg w hw M 1)
      _ = _ := by ring
  · have hjp : (1 : ℚ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hd : (127/64 : ℚ)*(M : ℚ) ≤ 2*(M : ℚ)-(j : ℚ)-1 := by linarith
    have hD : 0 < (j : ℚ)*(2*(M : ℚ)-(j : ℚ)-1) := by
      apply mul_pos (by linarith)
      linarith
    have hscale : (k : ℚ)+3 ≤ R M k*(2*(M : ℚ)-(j : ℚ)-1) := by
      calc
        _ = R M k*((127/64 : ℚ)*(M : ℚ)) := by
          unfold R
          field_simp [hm.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (R_nonneg M k)
    have hrat : ((j : ℚ)+1)^2 ≤ ((k : ℚ)+3)*(j : ℚ) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hjq) (show 0 ≤ (j : ℚ) by positivity),hjp]
    have hs : ((j : ℚ)+1)^2 ≤ R M k*((j : ℚ)*(2*(M : ℚ)-(j : ℚ)-1)) := by
      calc
        _ ≤ ((k : ℚ)+3)*(j : ℚ) := hrat
        _ ≤ (R M k*(2*(M : ℚ)-(j : ℚ)-1))*(j : ℚ) :=
          mul_le_mul_of_nonneg_right hscale (by positivity)
        _ = _ := by ring
    have hf := leading_forward w hw hmw M j (by omega)
    apply (mul_le_mul_iff_right₀ hD).mp
    calc
      _ ≤ ((j : ℚ)+1)^2*leading w M (j+1) := by nlinarith only [hf]
      _ ≤ (R M k*((j : ℚ)*(2*(M : ℚ)-(j : ℚ)-1)))*leading w M (j+1) :=
        mul_le_mul_of_nonneg_right hs (leading_nonneg w hw M (j+1))
      _ = _ := by ring

theorem reverse_drop (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmw : Monotone w)
    (M k r d : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 31)
    (hr : r ≤ k+1) (hd : d ≤ r) :
    leading w M (r-d) ≤ (R M k)^d*leading w M r := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := reverse_step w hw hmw M k (r-(d+1)) hM hk hk' (by omega)
    rw [show r-(d+1)+1=r-d by omega] at hs
    calc
      _ ≤ R M k*leading w M (r-d) := hs
      _ ≤ R M k*((R M k)^d*leading w M r) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (R_nonneg M k)
      _ = _ := by rw [pow_succ]; ring

theorem slice_leading_domination (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i)
    (hmw : Monotone w) (M k r l : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k)
    (hk' : k ≤ 31) (hr : r ≤ k+1) (hl : 2*l ≤ r) :
    (T M)^l*leading w M (r-2*l) ≤ (Y k)^l*leading w M r := by
  have h := reverse_drop w hw hmw M k r (2*l) hM hk hk' hr hl
  calc
    _ ≤ (T M)^l*((R M k)^(2*l)*leading w M r) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg (T_nonneg M) _)
    _ = (T M*(R M k)^2)^l*leading w M r := by rw [pow_mul,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (T_nonneg M) (sq_nonneg _))
        (geometric_ratio M k hM) l) (leading_nonneg w hw M r)

end Swarm.BBFM7.DirectSourceEdgeBudget
#print axioms Swarm.BBFM7.DirectSourceEdgeBudget.scalar_payment
#print axioms Swarm.BBFM7.DirectSourceEdgeBudget.slice_leading_domination
