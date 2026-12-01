import Swarm.Contributions.BBFM7PositiveCore
import Swarm.Contributions.BBFM7CubicEdge

set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Finset Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore (core core_nn)
open Swarm.BBFM7.UniformEdge
open Swarm.BBFM7.BinomialMoments

namespace Swarm.BBFM7.SmallCoreEdge

/-- The actual positive-core blocks, indexed by the number of remaining pairs
of unit factors, after deleting the all-ones summand and two unit factors. -/
noncomputable def block (m s : ℕ) : ℤ[X] :=
  tailFactor m (s+1) * (1+X)^(2*s) * (numB (s+1)).comp (X^2)

theorem core_prefix (m j : ℕ) (hj : j ≤ m) :
    (∑ s ∈ range j, block m s) = tailFactor m j * core j := by
  induction j with
  | zero => simp [core]
  | succ j ih =>
    rw [sum_range_succ, ih (by omega), tailFactor_step m j (by omega), block, core]
    ring

theorem core_unrolled (m : ℕ) : core m = ∑ s ∈ range m, block m s := by
  rw [core_prefix m m le_rfl, tailFactor_self, one_mul]

theorem block_half (m s : ℕ) :
    block m s =
      ((tailHalf m (s+1) * numB (s+1)).comp (X^2)) * (1+X)^(2*s) := by
  rw [block, Polynomial.mul_comp, tailHalf_comp]
  ring

theorem block_upper (m s r : ℕ) (hs : s+1 ≤ m) :
    (block m s).coeff r ≤
      ∑ l ∈ range (r/2+1), b (s+1) * ((2*m : ℕ) : ℤ)^l *
        ((2*s).choose (r-2*l) : ℤ) := by
  calc
    _ ≤ ∑ i ∈ range (r+1), if 2 ∣ i then b (s+1) * ((2*m : ℕ) : ℤ)^(i/2) *
          ((2*s).choose (r-i) : ℤ) else 0 := by
      rw [block_half, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_le_sum
      intro i hi
      rw [comp_square_coeff, coeff_one_add_X_pow]
      by_cases hd : 2 ∣ i
      · simp only [hd, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (halfBlock_bound m (s+1) hs (i/2))
          (by positivity)
      · simp [hd]
    _ = _ := by
      rw [← sum_even_range r (fun l => b (s+1) * ((2*m : ℕ) : ℤ)^l *
        ((2*s).choose (r-2*l) : ℤ))]
      apply sum_congr rfl
      intro i hi
      by_cases hd : 2 ∣ i
      · simp only [hd, ↓reduceIte, show 2*(i/2)=i by omega]
      · simp [hd]

theorem block_lower (m s r : ℕ) :
    b (s+1) * ((2*s).choose r : ℤ) ≤ (block m s).coeff r := by
  rw [block_half, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h0 : (tailHalf m (s+1)).coeff 0 = 1 := by
    unfold tailHalf
    rw [coeff_zero_eq_eval_zero, eval_prod]
    apply prod_eq_one
    intro i hi
    rw [← coeff_zero_eq_eval_zero, uniform_coeff]
    simp only [jumpLength_pos i, ↓reduceIte]
  have hc : ((tailHalf m (s+1) * numB (s+1)).comp (X^2)).coeff 0 = b (s+1) := by
    rw [comp_square_coeff]
    simp [mul_coeff_zero, h0, numB_coeff_zero]
  calc
    _ = ((tailHalf m (s+1) * numB (s+1)).comp (X^2)).coeff 0 *
          (((1+X : ℤ[X])^(2*s)).coeff (r-0)) := by
      rw [hc, Nat.sub_zero, coeff_one_add_X_pow]
    _ ≤ _ := by
      apply Finset.single_le_sum
        (f := fun i => ((tailHalf m (s+1) * numB (s+1)).comp (X^2)).coeff i *
          (((1+X : ℤ[X])^(2*s)).coeff (r-i)))
      · intro i hi
        rw [comp_square_coeff, coeff_one_add_X_pow]
        split_ifs
        · exact mul_nonneg
            (coeff_mul_nonneg _ _ (fun z => (tailHalf_bound m (s+1) z).1)
              (numB_nonneg (s+1)) _) (by positivity)
        · simp
      · simp

noncomputable def weight (s : ℕ) : ℚ := b (s+1)
noncomputable def c (M r : ℕ) : ℚ := (core (M+1)).coeff r
noncomputable def S (M r : ℕ) : ℚ := scaledMoment M r weight
noncomputable def L (M r : ℕ) : ℚ := leadingMoment M r weight

lemma weight_mono : Monotone weight := by
  intro i j hij
  unfold weight
  exact_mod_cast b_mono (show i+1 ≤ j+1 by omega)

lemma weight_nn (s : ℕ) : 0 ≤ weight s := by
  unfold weight
  exact_mod_cast b_nonneg (s+1)

lemma weight_pos (s : ℕ) : 0 < weight s := by
  unfold weight
  exact_mod_cast b_pos (s+1)

lemma c_nn (M r : ℕ) : 0 ≤ c M r := by
  unfold c
  exact_mod_cast core_nn (M+1) r

lemma S_nn (M r : ℕ) : 0 ≤ S M r :=
  scaledMoment_nonneg M r weight weight_nn

lemma S_pos (M r : ℕ) (hr : r ≤ M) : 0 < S M r :=
  scaledMoment_pos M r weight hr weight_nn (weight_pos M)

theorem leading_lower (M r : ℕ) : L M r ≤ c M r := by
  unfold L leadingMoment weight c
  rw [core_unrolled, finsetSum_coeff]
  push_cast
  apply sum_le_sum
  intro s hs
  exact_mod_cast (show ((2*s).choose r : ℤ)*b (s+1) ≤
      (block (M+1) s).coeff r by
    simpa only [mul_comm] using block_lower (M+1) s r)

theorem moment_lower (M r : ℕ) : S M r ≤ c M r :=
  (leadingMoment_lower M r weight weight_nn).trans (leading_lower M r)

theorem core_coeff_upper (M r : ℕ) :
    c M r ≤ ∑ l ∈ range (r/2+1), ((2*(M+1) : ℕ) : ℚ)^l * L M (r-2*l) := by
  unfold c
  rw [core_unrolled, finsetSum_coeff]
  push_cast
  calc
    _ ≤ ∑ s ∈ range (M+1), ∑ l ∈ range (r/2+1),
          (b (s+1) : ℚ) * ((2*(M+1) : ℕ) : ℚ)^l *
            ((2*s).choose (r-2*l) : ℚ) := by
      apply sum_le_sum
      intro s hs
      have h := block_upper (M+1) s r (by have := mem_range.mp hs; omega)
      exact_mod_cast h
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      unfold L leadingMoment weight
      rw [mul_sum]
      apply sum_congr rfl
      intro s hs
      push_cast
      ring

/-- For all the eleven required neighboring indices, the actual monotone
partition weight gives a sharper step bound than the generic cubic envelope. -/
theorem small_drop (M r d : ℕ) (hM : 8191 ≤ M) (hr : r ≤ 11) (hd : d ≤ r) :
    binomialMoment M (r-d) weight ≤
      (16/(M : ℚ))^d * binomialMoment M r weight := by
  have hMQ : (8191 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have hMp : 0 < (M : ℚ) := by linarith
  have hR : 0 ≤ 16/(M : ℚ) := by positivity
  have hstep (a : ℕ) (ha : a < r) :
      binomialMoment M a weight ≤ (16/(M : ℚ))*binomialMoment M (a+1) weight := by
    have hn := binomialMoment_ratio_step M a weight (by omega) weight_mono (weight_nn 0)
    have haQ : (a : ℚ) ≤ 10 := by exact_mod_cast (show a ≤ 10 by omega)
    have h1 := mul_le_mul_of_nonneg_right
      (show (M : ℚ) ≤ (4/3 : ℚ)*((M : ℚ)-a) by linarith)
      (binomialMoment_nonneg M a weight weight_nn)
    have h2 := mul_le_mul_of_nonneg_right
      (show (4/3 : ℚ)*((a : ℚ)+2) ≤ 16 by linarith)
      (binomialMoment_nonneg M (a+1) weight weight_nn)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hMp).2
    nlinarith only [hn, h1, h2]
  induction d with
  | zero => simp
  | succ d ih =>
    have hidx : r-(d+1)+1=r-d := by omega
    calc
      _ ≤ (16/(M : ℚ))*binomialMoment M (r-d) weight := by
        simpa only [hidx] using hstep (r-(d+1)) (by omega)
      _ ≤ (16/(M : ℚ))*((16/(M : ℚ))^d*binomialMoment M r weight) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) hR
      _ = _ := by rw [pow_succ]; ring

/-- The paired moment comparison at the sharper fixed step constant. -/
theorem leading_upper (M r : ℕ) (hM : 8191 ≤ M) (hr : r ≤ 11) :
    (1-48/(M : ℚ))*L M r ≤ S M r := by
  let R : ℚ := 16/(M : ℚ)
  let x : ℚ := 12*R/4
  have hMQ : (8191 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have hMp : 0 < (M : ℚ) := by linarith
  have hx : x = 48/(M : ℚ) := by dsimp [x,R]; ring
  have hx0 : 0 ≤ x := by dsimp [x,R]; positivity
  have hx1 : x ≤ 1 := by
    rw [hx]
    exact (div_le_iff₀ hMp).2 (by linarith)
  have hsum : L M r ≤ S M r * (∑ d ∈ range (r+1), x^d) := by
    unfold L S
    rw [leadingMoment_expand, mul_sum]
    apply sum_le_sum
    intro d hd
    have hdr : d ≤ r := by have := mem_range.mp hd; omega
    by_cases hrd : 2*d ≤ r
    · have hcast : ((r-d : ℕ) : ℚ) ≤ 12 := by
        exact_mod_cast (show r-d ≤ 12 by omega)
      have hchoose : ((r-d).choose d : ℚ) ≤ (12 : ℚ)^d := by
        calc
          _ ≤ ((r-d : ℕ) : ℚ)^d := by exact_mod_cast Nat.choose_le_pow (r-d) d
          _ ≤ _ := by gcongr
      have hb := small_drop M r d hM hr hdr
      have hprod := mul_le_mul hchoose hb
        (binomialMoment_nonneg M (r-d) weight weight_nn) (by positivity : 0 ≤ (12 : ℚ)^d)
      calc
        _ = (2 : ℚ)^(r-2*d)*(((r-d).choose d : ℚ)*binomialMoment M (r-d) weight) := by ring
        _ ≤ (2 : ℚ)^(r-2*d)*((12 : ℚ)^d*(R^d*binomialMoment M r weight)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := paired_scale_identity r d hrd 12 R (binomialMoment M r weight)
    · rw [Nat.choose_eq_zero_of_lt (by omega : r-d < d), Nat.cast_zero, zero_mul, zero_mul]
      exact mul_nonneg (S_nn M r) (pow_nonneg hx0 _)
  have hsum' := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hx1)
  have hg := mul_le_mul_of_nonneg_left (geometric_sum_bound x (r+1) hx0) (S_nn M r)
  rw [← hx]
  nlinarith only [hsum', hg]

/-- Both sides are literal core coefficients or literal partition moments.
The uniform multiplicative payment holds for every M >= 8191. -/
theorem core_envelope (M r : ℕ) (hM : 8191 ≤ M) (hr : r ≤ 11) :
    (39/40 : ℚ)*c M r ≤ S M r := by
  let R : ℚ := 16/(M : ℚ)
  let x : ℚ := 48/(M : ℚ)
  let y : ℚ := ((2*(M+1) : ℕ) : ℚ)*R*R/4
  have hMQ : (8191 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have hMp : 0 < (M : ℚ) := by linarith
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hy0 : 0 ≤ y := by dsimp [y,R]; positivity
  have hy : y ≤ 144/(M : ℚ) := by
    have he : y = (128*((M : ℚ)+1)/(M : ℚ))/(M : ℚ) := by
      dsimp [y,R]
      push_cast
      field_simp [ne_of_gt hMp] <;> ring
    rw [he]
    apply div_le_div_of_nonneg_right _ hMp.le
    apply (div_le_iff₀ hMp).2
    linarith
  have hxy : x+y ≤ 1/40 := by
    have hb : (192 : ℚ)/(M : ℚ) ≤ 1/40 := (div_le_iff₀ hMp).2 (by linarith)
    have he : x+144/(M : ℚ) = 192/(M : ℚ) := by dsimp [x]; ring
    linarith only [hb, he, hy]
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hfirst : (1-x)*c M r ≤
      ∑ l ∈ range (r/2+1), ((2*(M+1) : ℕ) : ℚ)^l * S M (r-2*l) := by
    calc
      _ ≤ (1-x)*(∑ l ∈ range (r/2+1), ((2*(M+1) : ℕ) : ℚ)^l *
          L M (r-2*l)) :=
        mul_le_mul_of_nonneg_left (core_coeff_upper M r) (sub_nonneg.mpr hx1)
      _ = ∑ l ∈ range (r/2+1), ((2*(M+1) : ℕ) : ℚ)^l *
          ((1-x)*L M (r-2*l)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro l hl
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro l hl
        exact mul_le_mul_of_nonneg_left (leading_upper M (r-2*l) hM (by omega))
          (by positivity)
  have hsecond : (∑ l ∈ range (r/2+1), ((2*(M+1) : ℕ) : ℚ)^l *
        S M (r-2*l)) ≤ S M r * (∑ l ∈ range (r/2+1), y^l) := by
    rw [mul_sum]
    apply sum_le_sum
    intro l hl
    have hd : 2*l ≤ r := by have := mem_range.mp hl; omega
    have hdrop := small_drop M r (2*l) hM hr hd
    unfold S scaledMoment
    calc
      _ = (((2*(M+1) : ℕ) : ℚ)^l * (2 : ℚ)^(r-2*l)) *
          binomialMoment M (r-2*l) weight := by ring
      _ ≤ (((2*(M+1) : ℕ) : ℚ)^l * (2 : ℚ)^(r-2*l)) *
          (R^(2*l)*binomialMoment M r weight) :=
        mul_le_mul_of_nonneg_left hdrop (by positivity)
      _ = (2 : ℚ)^(r-2*l)*(((((2*(M+1) : ℕ) : ℚ)*R)^l) *
          (R^l*binomialMoment M r weight)) := by
        rw [show 2*l=l+l by omega, pow_add, mul_pow]
        ring
      _ = _ := paired_scale_identity r l hd (((2*(M+1) : ℕ) : ℚ)*R) R
        (binomialMoment M r weight)
  have hh := mul_le_mul_of_nonneg_left (hfirst.trans hsecond) (sub_nonneg.mpr hy1)
  have hg := mul_le_mul_of_nonneg_left (geometric_sum_bound y (r/2+1) hy0) (S_nn M r)
  have hfinal : (1-y)*(1-x)*c M r ≤ S M r := by nlinarith only [hh,hg]
  have hfactor : (39/40 : ℚ) ≤ (1-y)*(1-x) := by
    nlinarith only [hxy, mul_nonneg hx0 hy0]
  exact (mul_le_mul_of_nonneg_right hfactor (c_nn M r)).trans hfinal

/-- Uniform margin for the actual positive core at all ten small indices,
not for a surrogate sequence and not conditional on an envelope premise. -/
theorem small_core_margin_rat (M k : ℕ) (hM : 8191 ≤ M)
    (hk : 1 ≤ k) (hk10 : k ≤ 10) :
    0 < c M k ∧ c M k^2 ≤ 32*(c M k^2-c M (k-1)*c M (k+1)) := by
  have hp : 0 < c M k := (S_pos M k (by omega)).trans_le (moment_lower M k)
  have hraw := scaledMoment_margin M (k-1) weight (by omega) weight_mono (weight_nn 0)
  rw [show k-1+2=k+1 by omega, show k-1+1=k by omega, Nat.cast_sub hk] at hraw
  change ((k : ℚ)-1+3)*S M (k-1)*S M (k+1) ≤
    ((k : ℚ)-1+2)*(S M k)^2 at hraw
  have hka : (k : ℚ) ≤ 10 := by exact_mod_cast hk10
  have hratio : S M (k-1)*S M (k+1) ≤ (11/12 : ℚ)*(S M k)^2 := by
    have hcoeff : (k : ℚ)+1 ≤ (11/12 : ℚ)*((k : ℚ)+2) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (S M k))
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_left hbad (by positivity : 0 < (k : ℚ)+2)
    nlinarith only [hmul,hbad',hraw]
  have hleft := core_envelope M (k-1) hM (by omega)
  have hright := core_envelope M (k+1) hM (by omega)
  have hprod := mul_le_mul hleft hright
    (mul_nonneg (by norm_num : 0 ≤ (39/40 : ℚ)) (c_nn M (k+1))) (S_nn M (k-1))
  have hsq : (S M k)^2 ≤ (c M k)^2 := by
    have h := mul_le_mul (moment_lower M k) (moment_lower M k) (S_nn M k) (c_nn M k)
    nlinarith only [h]
  have hpay : (39/40 : ℚ)^2*(c M (k-1)*c M (k+1)) ≤
      (39/40 : ℚ)^2*((31/32 : ℚ)*(c M k)^2) := by
    nlinarith only [hprod,hratio,hsq,sq_nonneg (c M k)]
  have hfin := (mul_le_mul_iff_right₀ (by norm_num : 0 < (39/40 : ℚ)^2)).mp hpay
  exact ⟨hp, by nlinarith only [hfin]⟩

theorem small_core_margin (m k : ℕ) (hm : 8192 ≤ m) (hk : 1 ≤ k) (hk10 : k ≤ 10) :
    0 < (core m).coeff k ∧
    ((core m).coeff k)^2 ≤
      32*(((core m).coeff k)^2-(core m).coeff (k-1)*(core m).coeff (k+1)) := by
  have h := small_core_margin_rat (m-1) k (by omega) hk hk10
  unfold c at h
  rw [show m-1+1=m by omega] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

end Swarm.BBFM7.SmallCoreEdge

#print axioms Swarm.BBFM7.SmallCoreEdge.small_core_margin
