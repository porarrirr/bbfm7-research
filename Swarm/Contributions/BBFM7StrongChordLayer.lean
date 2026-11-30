import Swarm.Contributions.BBFM7CentralChordInduction
import Mathlib.Data.Nat.Choose.Sum

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7.CentralChord

namespace Swarm.BBFM7.StrongChordLayer
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- A symmetric unimodal mask is a nonnegative mixture of centered
ordinary uniform intervals. Keeping the actual layer weights is important:
the central three-point layer has size exponential in the mask length. -/
def weight (M : ℤ[X]) (j : ℕ) : ℤ :=
  M.coeff j - if j = 0 then 0 else M.coeff (j-1)

def layer (M : ℤ[X]) (d j : ℕ) : ℤ[X] :=
  C (weight M j) * (X^j * uniform (d+1-2*j))

lemma weight_nonneg (M : ℤ[X]) (d j : ℕ) (h : HasShape M d)
    (hj : 2*j ≤ d) : 0 ≤ weight M j := by
  cases j with
  | zero => simpa [weight] using h.nonneg 0
  | succ j =>
    have hm := h.mono j (by omega)
    simp only [weight, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    omega

lemma sum_weights (M : ℤ[X]) (b : ℕ) :
    (∑ j ∈ range (b+1), weight M j) = M.coeff b := by
  induction b with
  | zero => simp [weight]
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    simp [weight]

lemma layer_coeff (M : ℤ[X]) (d j k : ℕ) (hj : 2*j ≤ d) :
    (layer M d j).coeff k =
      if j ≤ k ∧ k+j ≤ d then weight M j else 0 := by
  rw [layer, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : j ≤ k
  · rw [ite_eq_left h, uniform_coeff]
    by_cases hk : k+j ≤ d
    · rw [ite_eq_left (by omega : k-j < d+1-2*j), ite_eq_left ⟨h,hk⟩, mul_one]
    · rw [ite_eq_right (by omega : ¬ k-j < d+1-2*j),
        ite_eq_right (by omega : ¬ (j≤k ∧ k+j≤d)), mul_zero]
  · rw [ite_eq_right h, ite_eq_right (by omega : ¬ (j≤k ∧ k+j≤d)), mul_zero]

theorem centered_expansion (M : ℤ[X]) (d : ℕ) (h : HasShape M d) :
    M = ∑ j ∈ range (d/2+1), layer M d j := by
  ext k
  rw [finsetSum_coeff]
  by_cases hk : k ≤ d
  · let b := min k (d-k)
    have hb : b ≤ d/2 := by dsimp [b]; omega
    have hcond (j : ℕ) : j ≤ b ↔ j ≤ k ∧ k+j ≤ d := by
      dsimp [b]
      omega
    have hsum : (∑ j ∈ range (d/2+1), (layer M d j).coeff k) =
        ∑ j ∈ range (b+1), (layer M d j).coeff k := by
      symm
      apply Finset.sum_subset (range_mono (by omega))
      intro j hj hnot
      have hj' := mem_range.mp hj
      have hn : ¬ j ≤ b := by
        intro hh
        exact hnot (mem_range.mpr (by omega))
      rw [layer_coeff M d j k (by omega), ite_eq_right (by exact fun hh => hn ((hcond j).mpr hh))]
    rw [hsum]
    have he : (∑ j ∈ range (b+1), (layer M d j).coeff k) =
        ∑ j ∈ range (b+1), weight M j := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [layer_coeff M d j k (by omega), ite_eq_left ((hcond j).mp (by omega))]
    rw [he, sum_weights]
    by_cases hl : k ≤ d-k
    · simp [b, min_eq_left hl]
    · rw [show b=d-k by dsimp [b]; omega]
      exact h.symm k hk
  · rw [h.support k (by omega)]
    symm
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    rw [layer_coeff M d j k (by omega), ite_eq_right (by omega : ¬ (j≤k ∧ k+j≤d))]

lemma layer_chord (M Q : ℤ[X]) (d j : ℕ) (hs : HasShape M d)
    (hj : 2*j ≤ d) (lo hi : ℤ) (h : Chord (firstDifference Q) lo hi) :
    Chord (firstDifference (layer M d j * Q)) (lo+d) (hi+d) := by
  have hU := uniform_chord Q lo hi h (d-2*j)
  rw [show d-2*j+1=d+1-2*j by omega] at hU
  have hS := shift_chord _ j _ _ hU
  have hC := scale_chord _ (weight M j) _ _ (weight_nonneg M d j hs hj) hS
  have he : layer M d j * Q =
      C (weight M j)*(X^j*(uniform (d+1-2*j)*Q)) := by
    unfold layer
    ring
  rw [he]
  convert hC using 1 <;> omega

/-- Retain one centered uniform layer with its exact weight; all other
layers contribute nonnegative chord differences on the same interval. -/
theorem mask_margin (M Q : ℤ[X]) (d j : ℕ) (hs : HasShape M d)
    (hj : 2*j+1 ≤ d) (lo hi i k : ℤ)
    (h : Chord (firstDifference Q) lo hi)
    (hik : i < k) (hlo : lo+d ≤ i+k) (hhi : i+k ≤ hi+d) :
    weight M j *
      (firstDifference Q (i-j-(d-2*j:ℕ))-firstDifference Q (k-j)) ≤
      firstDifference (M*Q) i-firstDifference (M*Q) k := by
  let L := d-2*j-1
  have hwin := window_margin _ _ _ h L (i-j) (k-j)
    (by omega) (by dsimp [L]; omega) (by dsimp [L]; omega)
  rw [window_firstDifference, window_firstDifference] at hwin
  have hleft : (i-(j:ℤ))-(L+1:ℕ) = i-j-(d-2*j:ℕ) := by dsimp [L]; omega
  rw [hleft] at hwin
  have hsize : L+2=d+1-2*j := by dsimp [L]; omega
  rw [hsize] at hwin
  have hlocal :
      firstDifference Q (i-j-(d-2*j:ℕ))-firstDifference Q (k-j) ≤
      firstDifference (uniform (d+1-2*j)*Q) (i-j)-
        firstDifference (uniform (d+1-2*j)*Q) (k-j) := by
    rw [uniform_difference, uniform_difference]
    exact hwin
  have hw := mul_le_mul_of_nonneg_left hlocal (weight_nonneg M d j hs (by omega))
  have he : layer M d j * Q =
      C (weight M j)*(X^j*(uniform (d+1-2*j)*Q)) := by
    unfold layer
    ring
  have hterm :
      weight M j * (firstDifference Q (i-j-(d-2*j:ℕ))-firstDifference Q (k-j)) ≤
        firstDifference (layer M d j*Q) i-firstDifference (layer M d j*Q) k := by
    rw [he, firstDifference_scale_shift, firstDifference_scale_shift]
    linarith only [hw]
  have hrepr : M*Q = ∑ r ∈ range (d/2+1), layer M d r*Q := by
    calc
      M*Q = (∑ r ∈ range (d/2+1), layer M d r)*Q :=
        congrArg (fun V : ℤ[X] => V*Q) (centered_expansion M d hs)
      _ = _ := Finset.sum_mul _ _ _
  rw [hrepr, firstDifference_sum, firstDifference_sum, ← sum_sub_distrib]
  apply hterm.trans
  exact Finset.single_le_sum (s := range (d / 2 + 1))
    (f := fun r => firstDifference (layer M d r * Q) i -
      firstDifference (layer M d r * Q) k)
    (fun r hr => by
      have hr' := mem_range.mp hr
      have hrle : r ≤ d / 2 := Nat.lt_succ_iff.mp hr'
      have hr2 : r * 2 ≤ d :=
        (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hrle
      have hrbound : 2 * r ≤ d := by omega
      exact sub_nonneg.mpr (layer_chord M Q d r hs hrbound lo hi h
        i k hik.le hlo hhi))
    (by
      have hj2 : 2 * j ≤ d := by omega
      have hjdiv : j ≤ d / 2 :=
        (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by omega)
      exact mem_range.mpr (Nat.lt_succ_of_le hjdiv))

private lemma one_shape : HasShape (1 : ℤ[X]) 0 := by
  constructor
  · intro k hk
    simp [coeff_one, show k ≠ 0 by omega]
  · intro k hk
    have : k=0 := by omega
    subst k
    simp
  · intro k
    simp [coeff_one]
    split_ifs <;> norm_num
  · intro k hk
    omega

lemma binomial_shape (d : ℕ) : HasShape ((1+X : ℤ[X])^d) d := by
  simpa only [mul_one, zero_add] using binomial_mul_shape 1 0 d one_shape

/-- Exact central layer has a much larger weight than a fixed conservative
three-point layer iterated by powers of four. -/
theorem even_binomial_weight (h : ℕ) (hh : 2 ≤ h) :
    (4:ℤ)^h ≤ 2*((h:ℤ)+1)^2*weight ((1+X)^ (2*h)) (h-1) := by
  let a : ℤ := (2*h).choose (h-2)
  let b : ℤ := (2*h).choose (h-1)
  let c : ℤ := (2*h).choose h
  have he : weight ((1+X)^ (2*h)) (h-1) = b-a := by
    unfold weight
    rw [ite_eq_right (by omega : h-1≠0), show h-1-1=h-2 by omega]
    simp only [coeff_one_add_X_pow, a, b]
  have h1n := Nat.choose_succ_right_eq (2*h) (h-2)
  have h2n := Nat.choose_succ_right_eq (2*h) (h-1)
  rw [show h-2+1=h-1 by omega] at h1n
  rw [show h-1+1=h by omega] at h2n
  have h1 : b*((h:ℤ)-1)=a*((h:ℤ)+2) := by
    have ht : ((2*h).choose (h-1):ℤ)*((h-1:ℕ):ℤ) =
        ((2*h).choose (h-2):ℤ)*((2*h-(h-2):ℕ):ℤ) := by exact_mod_cast h1n
    rw [Nat.cast_sub (by omega : 1≤h), show 2*h-(h-2)=h+2 by omega] at ht
    push_cast at ht
    simpa only [a,b] using ht
  have h2 : c*(h:ℤ)=b*((h:ℤ)+1) := by
    have ht : ((2*h).choose h:ℤ)*(h:ℤ) =
        ((2*h).choose (h-1):ℤ)*((2*h-(h-1):ℕ):ℤ) := by exact_mod_cast h2n
    rw [show 2*h-(h-1)=h+1 by omega] at ht
    push_cast at ht
    simpa only [b,c] using ht
  have hc : (4:ℤ)^h ≤ (2*(h:ℤ)+1)*c := by
    have hcN : 2^(2*h) ≤ (2*h+1)*(2*h).choose h := by
      rw [← Nat.sum_range_choose]
      calc
        (∑ j ∈ range (2*h+1), (2*h).choose j) ≤
            ∑ _j ∈ range (2*h+1), (2*h).choose h := by
          apply sum_le_sum
          intro j hj
          simpa [show (2*h)/2=h by omega] using Nat.choose_le_middle j (2*h)
        _ = _ := by simp
    have ht : (2:ℤ)^(2*h)≤((2*h+1:ℕ):ℤ)*c := by
      dsimp [c]
      exact_mod_cast hcN
    rw [pow_mul] at ht
    norm_num at ht
    exact ht
  have ha0 : 0≤a := by dsimp [a]; positivity
  have hb0 : 0≤b := by dsimp [b]; positivity
  have hH : (0:ℤ)<h := by omega
  have hbc : c≤2*b := by
    apply le_of_mul_le_mul_right _ hH
    nlinarith only [h2, mul_nonneg (show (0:ℤ)≤(h:ℤ)-1 by omega) hb0]
  have hw0 : 0≤b-a := by
    apply nonneg_of_mul_nonneg_right _ (show (0:ℤ)<(h:ℤ)+2 by positivity)
    nlinarith only [h1,hb0]
  have hw : (b-a)*((h:ℤ)+2)=3*b := by nlinarith only [h1]
  have hupper := mul_le_mul_of_nonneg_left hbc (show 0≤2*(h:ℤ)+1 by positivity)
  have hA : (4:ℤ)^h ≤ (2*(h:ℤ)+1)*(2*b) := hc.trans hupper
  have hB := mul_le_mul_of_nonneg_left hA (show (0:ℤ)≤3 by norm_num)
  have hW := congrArg (fun z : ℤ => 2*(2*(h:ℤ)+1)*z) hw
  have hpoly : (2*(h:ℤ)+1)*((h:ℤ)+2) ≤ 3*((h:ℤ)+1)^2 := by
    nlinarith [sq_nonneg (h:ℤ), show (0:ℤ)≤h by positivity]
  have hprod := mul_le_mul_of_nonneg_right hpoly hw0
  rw [he]
  nlinarith only [hB,hW,hprod]

end
end Swarm.BBFM7.StrongChordLayer
