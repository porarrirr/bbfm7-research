import Swarm.Contributions.BBFM7CompositionSourceBound

open Finset
open Swarm.BBFM7.LiteralEdgeMoments

namespace Swarm.BBFM7.CompositionSliceTransport
set_option maxHeartbeats 6000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-- A single uniform inequality for the literal leading coefficient sums.
The factor 33/64 absorbs both the finite-row correction and t=1. -/
theorem scaled_reverse (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmw : Monotone w)
    (M t : ℕ) (hM : 2048 ≤ M) (ht : 1 ≤ t) (hT : t ≤ 100) :
    (M:ℚ)*leading w M (t-1) ≤
      (33/64:ℚ)*((t:ℚ)+2)*leading w M t := by
  have hm : (2048:ℚ) ≤ M := by exact_mod_cast hM
  have htq : (t:ℚ) ≤ 100 := by exact_mod_cast hT
  have hL := leading_nonneg w hw M t
  by_cases h : t=1
  · subst t
    norm_num at hL ⊢
    exact (leading_forward_zero w hmw M).trans (by nlinarith only [hL])
  · have ht2 : (2:ℚ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
    have hd1 : 0 < (t:ℚ)-1 := by linarith
    have hd2 : 0 < 2*(M:ℚ)-t := by linarith
    let D : ℚ := ((t:ℚ)-1)*(2*(M:ℚ)-t)
    have hd : 0 < D := mul_pos hd1 hd2
    have hf := leading_forward w hw hmw M (t-1) (by omega)
    rw [show t-1+1=t by omega, Nat.cast_sub ht] at hf
    -- The subtraction cast is normalized before comparing the products.
    have hforward : D*leading w M (t-1) ≤ (t:ℚ)^2*leading w M t := by
      convert hf using 1 <;> dsimp [D] <;> ring
    have hmcap : (M:ℚ) ≤ (33/64:ℚ)*(2*(M:ℚ)-t) := by linarith
    have htcap : (t:ℚ)^2 ≤ ((t:ℚ)+2)*((t:ℚ)-1) := by nlinarith only [ht2]
    have hcross : (M:ℚ)*(t:ℚ)^2 ≤ (33/64:ℚ)*((t:ℚ)+2)*D := by
      calc
        _ ≤ ((33/64:ℚ)*(2*(M:ℚ)-t))*(((t:ℚ)+2)*((t:ℚ)-1)) :=
          mul_le_mul hmcap htcap (sq_nonneg _) (mul_nonneg (by norm_num) hd2.le)
        _ = _ := by dsimp [D]; ring
    have hscaled := mul_le_mul_of_nonneg_left hforward (show 0 ≤ (M:ℚ) by positivity)
    have hpaid := mul_le_mul_of_nonneg_right hcross hL
    have hresult : D*((M:ℚ)*leading w M (t-1)) ≤
        D*((33/64:ℚ)*((t:ℚ)+2)*leading w M t) := by
      calc
        _ = (M:ℚ)*(D*leading w M (t-1)) := by ring
        _ ≤ (M:ℚ)*((t:ℚ)^2*leading w M t) := hscaled
        _ = ((M:ℚ)*(t:ℚ)^2)*leading w M t := by ring
        _ ≤ ((33/64:ℚ)*((t:ℚ)+2)*D)*leading w M t := hpaid
        _ = _ := by ring
    by_contra! hn
    exact (not_lt_of_ge hresult) (mul_lt_mul_of_pos_left hn hd)

/-- The factorial-damped majorant is independent of the unbounded row M. -/
def stepWeight (r l : ℕ) : ℚ :=
  (((r-2*l:ℕ):ℚ)+2)*(((r-2*l:ℕ):ℚ)+1)/(7500*((l:ℚ)+1))

def weight (r : ℕ) : ℕ → ℚ
  | 0 => 1
  | l+1 => weight r l * stepWeight r l

def boundary (k : ℕ) : ℚ := weight (k+1) ((k+1)/2)

lemma weight_nonneg (r l : ℕ) (hr : r ≤ 100) (hl : 2*l ≤ r) :
    0 ≤ weight r l := by
  induction l with
  | zero => norm_num [weight]
  | succ l ih =>
    rw [weight]
    exact mul_nonneg (ih (by omega)) (by unfold stepWeight; positivity)

lemma multichoose_step (M l : ℕ) (hM : 2048 ≤ M) :
    (M.multichoose (l+1):ℚ) =
      (M.multichoose l:ℚ)*(((M:ℚ)+l)/((l:ℚ)+1)) := by
  have h := Nat.add_one_mul_choose_eq (M+l-1) l
  rw [show M+l-1+1=M+l by omega] at h
  have hh : ((M:ℚ) + (l:ℚ))*((M+l-1).choose l:ℚ) =
      ((M+l).choose (l+1):ℚ)*((l:ℚ)+1) := by exact_mod_cast h
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show M+(l+1)-1=M+l by omega]
  rw [← mul_div_assoc]
  apply (eq_div_iff (show (l:ℚ)+1 ≠ 0 by positivity)).2
  nlinarith only [hh]


/-- Directly combine the two reverse steps with the stars-and-bars
increment. No degree-specific rational ratio or ratio monotonicity. -/
theorem pair_step (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmw : Monotone w)
    (M r l : ℕ) (hM : 2048 ≤ M) (hr : r ≤ 100) (hl : 2*(l+1) ≤ r) :
    (((M:ℚ)+l)/((l:ℚ)+1))*leading w M (r-2*(l+1)) ≤
      stepWeight r l * leading w M (r-2*l) := by
  let t := r-2*l
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hT : t ≤ 100 := by dsimp [t]; omega
  have hm : (2048:ℚ) ≤ M := by exact_mod_cast hM
  have hmpos : 0 < (M:ℚ) := by linarith
  have hlq : (l:ℚ) ≤ 50 := by exact_mod_cast (show l ≤ 50 by omega)
  have hlpos : 0 < (l:ℚ)+1 := by positivity
  have htq : (2:ℚ) ≤ t := by exact_mod_cast ht
  have h1 := scaled_reverse w hw hmw M t hM (by omega) hT
  have h2 := scaled_reverse w hw hmw M (t-1) hM (by omega) (by omega)
  rw [Nat.cast_sub (show 1 ≤ t by omega)] at h2
  have h2' : (M:ℚ)*leading w M (t-1-1) ≤
      (33/64:ℚ)*((t:ℚ)+1)*leading w M (t-1) := by
    linarith only [h2]
  let K : ℚ := ((t:ℚ)+2)*((t:ℚ)+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp : (M:ℚ)^2*leading w M (t-1-1) ≤
      (33/64:ℚ)^2*K*leading w M t := by
    calc
      _ = (M:ℚ)*((M:ℚ)*leading w M (t-1-1)) := by ring
      _ ≤ (M:ℚ)*((33/64:ℚ)*((t:ℚ)+1)*leading w M (t-1)) :=
        mul_le_mul_of_nonneg_left h2' hmpos.le
      _ = ((33/64:ℚ)*((t:ℚ)+1))*((M:ℚ)*leading w M (t-1)) := by ring
      _ ≤ ((33/64:ℚ)*((t:ℚ)+1))*((33/64:ℚ)*((t:ℚ)+2)*leading w M t) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by dsimp [K]; ring
  have hml : (M:ℚ)+l ≤ (2098/2048:ℚ)*(M:ℚ) := by linarith
  have hc : (7500:ℚ)*(33/64:ℚ)^2*((M:ℚ)+l) ≤ (M:ℚ)^2 := by
    calc
      _ ≤ ((7500:ℚ)*(33/64:ℚ)^2)*((2098/2048:ℚ)*(M:ℚ)) :=
        mul_le_mul_of_nonneg_left hml (by norm_num)
      _ = ((7500:ℚ)*(33/64:ℚ)^2*(2098/2048:ℚ))*(M:ℚ) := by ring
      _ ≤ (M:ℚ)*(M:ℚ) :=
        mul_le_mul_of_nonneg_right ((by norm_num : (7500:ℚ)*(33/64:ℚ)^2*(2098/2048:ℚ) ≤ 2048).trans hm) hmpos.le
      _ = _ := by ring
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ (7500:ℚ)*((M:ℚ)+l) by positivity)
  have hc' := mul_le_mul_of_nonneg_right hc
    (mul_nonneg hK (leading_nonneg w hw M t))
  have hscaled : (M:ℚ)^2*((7500:ℚ)*((M:ℚ)+l)*leading w M (t-1-1)) ≤
      (M:ℚ)^2*(K*leading w M t) := by
    calc
      _ = (7500:ℚ)*((M:ℚ)+l)*((M:ℚ)^2*leading w M (t-1-1)) := by ring
      _ ≤ (7500:ℚ)*((M:ℚ)+l)*((33/64:ℚ)^2*K*leading w M t) := hp'
      _ = ((7500:ℚ)*(33/64:ℚ)^2*((M:ℚ)+l))*(K*leading w M t) := by ring
      _ ≤ _ := hc'
  have hcancel : (7500:ℚ)*((M:ℚ)+l)*leading w M (t-1-1) ≤ K*leading w M t := by
    by_contra! hn
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left hn (by positivity))
  have hidx : r-2*(l+1)=t-1-1 := by dsimp [t]; omega
  rw [hidx]
  change (((M:ℚ)+l)/((l:ℚ)+1))*leading w M (t-1-1) ≤
    (K/(7500*((l:ℚ)+1)))*leading w M t
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hlpos (show 0 < (7500:ℚ)*((l:ℚ)+1) by positivity)).2
  calc
    _ = ((7500:ℚ)*((M:ℚ)+l)*leading w M (t-1-1))*((l:ℚ)+1) := by ring
    _ ≤ (K*leading w M t)*((l:ℚ)+1) := mul_le_mul_of_nonneg_right hcancel hlpos.le

/-- A single factorial recurrence controls every occupied source slice. -/
theorem composition_slice (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmw : Monotone w)
    (M r l : ℕ) (hM : 2048 ≤ M) (hr : r ≤ 100) (hl : 2*l ≤ r) :
    (M.multichoose l:ℚ)*leading w M (r-2*l) ≤
      weight r l*leading w M r := by
  induction l with
  | zero => simp [weight, Nat.multichoose_zero_right]
  | succ l ih =>
    have hstep := pair_step w hw hmw M r l hM hr (by omega)
    have hprev := ih (by omega)
    have hF : 0 ≤ stepWeight r l := by unfold stepWeight; positivity
    calc
      _ = (M.multichoose l:ℚ)*((((M:ℚ)+l)/((l:ℚ)+1))*leading w M (r-2*(l+1))) := by
        rw [multichoose_step M l hM]; ring
      _ ≤ (M.multichoose l:ℚ)*(stepWeight r l*leading w M (r-2*l)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = stepWeight r l*((M.multichoose l:ℚ)*leading w M (r-2*l)) := by ring
      _ ≤ stepWeight r l*(weight r l*leading w M r) := mul_le_mul_of_nonneg_left hprev hF
      _ = _ := by rw [weight]; ring

end Swarm.BBFM7.CompositionSliceTransport

#print axioms Swarm.BBFM7.CompositionSliceTransport.scaled_reverse
#print axioms Swarm.BBFM7.CompositionSliceTransport.pair_step
#print axioms Swarm.BBFM7.CompositionSliceTransport.composition_slice
