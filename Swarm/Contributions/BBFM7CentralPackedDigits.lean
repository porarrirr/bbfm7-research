import Swarm.Contributions.BBFM7CentralPackedReplay

/-!
# Carry-free fixed-point polynomial arithmetic

The proof-only decoding uses the existing protected digit/polynomial
identities. Executable operations never enumerate coefficients. In
particular a multiplication and a shift-and-mask implement simultaneous
downward rounding of an entire polynomial product. The lower-polynomial
invariant is coefficientwise, not an assertion about externally supplied
rounded values.
-/

open Polynomial Finset
open scoped BigOperators

namespace Swarm.BBFM7.CentralPackedDigits

open Swarm.BBFM7.CentralPackedReplay
open BinaryCertificate

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

lemma base_gt_one (w : ℕ) (hw : 0 < w) : 1 < (2 : ℕ)^w := by
  have h : (2 : ℕ)^1 ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hw
  norm_num at h
  omega

noncomputable def decode (w x : ℕ) : ℤ[X] :=
  listPoly (Nat.digits (2^w) x)

theorem decode_eval (w x : ℕ) :
    (decode w x).eval ((2^w : ℕ) : ℤ) = (x : ℤ) := by
  rw [decode, listPoly_eval, Nat.ofDigits_digits]

theorem decode_coeff (w x k : ℕ) (hw : 0 < w) :
    (decode w x).coeff k = (digit w x k : ℤ) := by
  rw [decode, listPoly_coeff, getD_eq_packed_digit _ _ (Nat.two_pow_pos _)
    (fun a ha => Nat.digits_lt_base (base_gt_one w hw) ha),
    Nat.ofDigits_digits] <;> rfl

theorem decode_nonneg (w x k : ℕ) (hw : 0 < w) :
    0 ≤ (decode w x).coeff k := by
  rw [decode_coeff w x k hw]
  positivity

/-- Unlike polynomial_eq_of_packed this does not require the total mass
to fit in one digit. It also applies to a signed residual with an offset
in each digit. -/
theorem decode_eq_of_eval (w x : ℕ) (hw : 0 < w) (P : ℤ[X])
    (hnn : ∀ k, 0 ≤ P.coeff k)
    (hbound : ∀ k, P.coeff k < ((2^w : ℕ) : ℤ))
    (heval : P.eval ((2^w : ℕ) : ℤ) = (x : ℤ)) :
    decode w x = P := by
  let p := coeffList P P.natDegree
  have hp : listPoly p = P := listPoly_coeffList P P.natDegree
    (fun k hk => coeff_eq_zero_of_natDegree_lt hk) hnn
  have hv : Nat.ofDigits (2^w) p = x := by
    have h := listPoly_eval p (2^w)
    rw [hp, heval] at h
    exact_mod_cast h.symm
  have hmem : ∀ a ∈ p, a < 2^w := by
    intro a ha
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    have hc := congrArg (fun Q : ℤ[X] => Q.coeff i) hp
    rw [listPoly_coeff, hi, Option.getD_some] at hc
    have h := hbound i
    rw [← hc] at h
    exact_mod_cast h
  ext k
  rw [decode_coeff w x k hw, ← hp, listPoly_coeff,
    getD_eq_packed_digit p (2^w) (Nat.two_pow_pos _) hmem k, hv] <;> rfl

lemma coeff_le_eval_one (P : ℤ[X]) (hnn : ∀ k, 0 ≤ P.coeff k) (k : ℕ) :
    P.coeff k ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  by_cases hk : k ∈ P.support
  · exact Finset.single_le_sum (fun i _ => hnn i) hk
  · rw [Polynomial.notMem_support_iff.mp hk]
    exact Finset.sum_nonneg (fun i _ => hnn i)

lemma eval_one_nonneg (P : ℤ[X]) (hnn : ∀ k, 0 ≤ P.coeff k) :
    0 ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  exact Finset.sum_nonneg (fun i _ => hnn i)

theorem decode_mul (w x y : ℕ) (hw : 0 < w)
    (hm : (decode w x).eval 1 * (decode w y).eval 1 < ((2^w : ℕ) : ℤ)) :
    decode w (x*y) = decode w x * decode w y := by
  let P := decode w x * decode w y
  have hn : ∀ k, 0 ≤ P.coeff k := by
    intro k
    dsimp [P]
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg
      (decode_nonneg w x i.1 hw) (decode_nonneg w y i.2 hw))
  apply decode_eq_of_eval w (x*y) hw P hn
  · intro k
    apply (coeff_le_eval_one P hn k).trans_lt
    simpa [P, Polynomial.eval_mul] using hm
  · dsimp [P]
    rw [Polynomial.eval_mul]
    change (decode w x).eval (((2^w:ℕ):ℤ)) * (decode w y).eval (((2^w:ℕ):ℤ)) = _
    rw [decode_eval, decode_eval]

theorem decode_add (w x y : ℕ) (hw : 0 < w)
    (hm : (decode w x).eval 1 + (decode w y).eval 1 < ((2^w : ℕ) : ℤ)) :
    decode w (x+y) = decode w x + decode w y := by
  let P := decode w x + decode w y
  have hn : ∀ k, 0 ≤ P.coeff k := by
    intro k
    exact add_nonneg (decode_nonneg w x k hw) (decode_nonneg w y k hw)
  apply decode_eq_of_eval w (x+y) hw P hn
  · intro k
    exact (coeff_le_eval_one P hn k).trans_lt (by simpa [P, Polynomial.eval_add] using hm)
  · dsimp [P]
    rw [Polynomial.eval_add]
    change (decode w x).eval (((2^w:ℕ):ℤ)) + (decode w y).eval (((2^w:ℕ):ℤ)) = _
    rw [decode_eval, decode_eval]

theorem floorPacked_out (w p n x i : ℕ) (hw : 0 < w) (hi : n ≤ i) :
    digit w (floorPacked w p n x) i = 0 := by
  have ha : 2^(w-p)-1 < (2 : ℕ)^w := by
    have h := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide)
      (Nat.sub_le w p)
    have hpos := Nat.two_pow_pos (w-p)
    omega
  have hm : repeatDigits (2^w) (2^(w-p)-1) n < (2^w)^n := by
    rw [repeatDigits_eq _ _ _ (base_gt_one w hw)]
    simpa using (Nat.ofDigits_lt_base_pow_length (base_gt_one w hw)
      (l := List.replicate n (2^(w-p)-1))
      (fun a h => (List.eq_of_mem_replicate h) ▸ ha))
  have hle : floorPacked w p n x ≤ repeatDigits (2^w) (2^(w-p)-1) n :=
    Nat.and_le_right
  have hpow : (2^w : ℕ)^n ≤ (2^w)^i :=
    Nat.pow_le_pow_right (Nat.two_pow_pos _) hi
  unfold digit
  rw [Nat.div_eq_of_lt ((hle.trans_lt hm).trans_le hpow), Nat.zero_mod]

/-- One large integer multiplication followed by one shift/mask produces
the floor of each product coefficient, with no carry contamination. -/
theorem packed_mul_floor (w p n x y i : ℕ) (hw : 0 < w) (hp : p ≤ w)
    (hi : i < n)
    (hm : (decode w x).eval 1 * (decode w y).eval 1 < ((2^w : ℕ) : ℤ)) :
    digit w (floorPacked w p n (x*y)) i =
      ((decode w x * decode w y).coeff i).toNat / 2^p := by
  rw [floorPacked_digit w p n (x*y) i hw hp hi]
  have hc := congrArg (fun P : ℤ[X] => P.coeff i) (decode_mul w x y hw hm)
  rw [decode_coeff w (x*y) i hw] at hc
  rw [← hc]
  simp

noncomputable def decodeReal (w x : ℕ) : ℝ[X] :=
  (decode w x).map (Int.castRingHom ℝ)

lemma decodeReal_coeff (w x k : ℕ) (hw : 0 < w) :
    (decodeReal w x).coeff k = (digit w x k : ℝ) := by
  simp [decodeReal, Polynomial.coeff_map, decode_coeff w x k hw]

lemma decodeReal_eval_one (w x : ℕ) :
    (decodeReal w x).eval (1:ℝ) = ((Polynomial.eval (1:ℤ) (decode w x) : ℤ) : ℝ) := by
  unfold decodeReal
  change _ = (Int.castRingHom ℝ) (Polynomial.eval (1:ℤ) (decode w x))
  simpa only [map_one] using (Polynomial.eval_map_apply (p := decode w x)
    (f := Int.castRingHom ℝ) (1 : ℤ))

lemma real_eval_one_on (P : ℝ[X]) (s : Finset ℕ) (hs : P.support ⊆ s) :
    P.eval 1 = ∑ i ∈ s, P.coeff i := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  exact Finset.sum_subset hs (fun i _ hi => Polynomial.notMem_support_iff.mp hi)

lemma real_eval_one_mono (P Q : ℝ[X]) (h : ∀ k, P.coeff k ≤ Q.coeff k) :
    P.eval 1 ≤ Q.eval 1 := by
  classical
  rw [real_eval_one_on P (P.support ∪ Q.support) Finset.subset_union_left,
    real_eval_one_on Q (P.support ∪ Q.support) Finset.subset_union_right]
  exact Finset.sum_le_sum (fun i _ => h i)

def scale : ℕ := 2^80

/-- Proof-only invariant for a packed subprobability. The actual normalized
target polynomial P can be a source row, jump factor, or Bernoulli block. -/
def Lower (x : ℕ) (P : ℝ[X]) : Prop :=
  ∀ k, (digit 161 x k : ℝ) ≤ (scale : ℝ)*P.coeff k

lemma Lower.nonneg {x : ℕ} {P : ℝ[X]} (h : Lower x P) (k : ℕ) :
    0 ≤ P.coeff k := by
  have ht : 0 ≤ (digit 161 x k : ℝ) := by positivity
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  by_contra! hn
  have ht' := mul_neg_of_pos_of_neg hs hn
  exact (not_lt_of_ge (ht.trans (h k))) ht'

lemma Lower.mass_le {x : ℕ} {P : ℝ[X]} (h : Lower x P) (hm : P.eval 1 ≤ 1) :
    (decode 161 x).eval 1 ≤ (scale : ℤ) := by
  have he := real_eval_one_mono (decodeReal 161 x) (C (scale : ℝ) * P)
    (fun k => by rw [decodeReal_coeff _ _ _ (by decide), Polynomial.coeff_C_mul]; exact h k)
  rw [decodeReal_eval_one, Polynomial.eval_mul, Polynomial.eval_C] at he
  have hs : 0 ≤ (scale : ℝ) := by positivity
  have he' : ((Polynomial.eval (1:ℤ) (decode 161 x) : ℤ) : ℝ) ≤ (scale : ℝ) := by
    calc
      _ ≤ (scale : ℝ)*P.eval 1 := he
      _ ≤ (scale : ℝ)*1 := mul_le_mul_of_nonneg_left hm hs
      _ = _ := mul_one _
  exact_mod_cast he'

/-- Normalized products remain genuine lower coefficient arrays. This is
the operation used by #363's Bernoulli, dyadic, jump and prefix products.
No individual coefficient is inspected by the executable operation. -/
theorem lower_mul (n x y : ℕ) (P Q : ℝ[X])
    (hx : Lower x P) (hy : Lower y Q)
    (hmP : P.eval 1 ≤ 1) (hmQ : Q.eval 1 ≤ 1) :
    Lower (floorPacked 161 80 n (x*y)) (P*Q) := by
  have hmx := hx.mass_le hmP
  have hmy := hy.mass_le hmQ
  have hyn := eval_one_nonneg (decode 161 y) (fun k => decode_nonneg _ _ _ (by decide))
  have hm : (decode 161 x).eval 1 * (decode 161 y).eval 1 <
      ((2^161 : ℕ) : ℤ) := by
    have hle := mul_le_mul hmx hmy hyn (show 0 ≤ (scale : ℤ) by positivity)
    exact hle.trans_lt (by norm_num [scale])
  have hc (k : ℕ) : 0 ≤ (P*Q).coeff k := by
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hx.nonneg i.1) (hy.nonneg i.2))
  intro k
  by_cases hk : k < n
  · have hcast : (digit 161 (x*y) k : ℝ) =
        (decodeReal 161 x * decodeReal 161 y).coeff k := by
      have he := congrArg (fun R : ℤ[X] => (R.map (Int.castRingHom ℝ)).coeff k)
        (decode_mul 161 x y (by norm_num) hm)
      have he' : (Polynomial.map (Int.castRingHom ℝ) (decode 161 (x*y))).coeff k =
          (decodeReal 161 x * decodeReal 161 y).coeff k := by
        simpa [decodeReal, Polynomial.map_mul] using he
      exact (decodeReal_coeff 161 (x*y) k (by norm_num)).symm.trans he' 
    have hconv : (decodeReal 161 x * decodeReal 161 y).coeff k ≤
        (scale : ℝ)^2 * (P*Q).coeff k := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [decodeReal_coeff _ _ _ (by decide), decodeReal_coeff _ _ _ (by decide)]
      calc
        _ ≤ ((scale : ℝ)*P.coeff i.1)*((scale : ℝ)*Q.coeff i.2) :=
          mul_le_mul (hx i.1) (hy i.2) (by positivity)
            (mul_nonneg (by positivity) (hx.nonneg i.1))
        _ = _ := by ring
    have hf := Nat.div_mul_le_self (digit 161 (x*y) k) (2^80)
    have hf' : ((digit 161 (x*y) k / 2^80 : ℕ) : ℝ)*(scale : ℝ) ≤
        (digit 161 (x*y) k : ℝ) := by
      exact_mod_cast hf
    rw [floorPacked_digit _ _ _ _ _ (by decide) (by decide) hk]
    have hs : 0 < (scale : ℝ) := by norm_num [scale]
    apply (mul_le_mul_iff_of_pos_right hs).mp
    calc
      _ ≤ (digit 161 (x*y) k : ℝ) := hf'
      _ ≤ (scale : ℝ)^2*(P*Q).coeff k := by rw [hcast]; exact hconv
      _ = _ := by ring
  · rw [floorPacked_out _ _ _ _ _ (by decide) (by omega)]
    simpa using (mul_nonneg (show 0 ≤ (scale : ℝ) by positivity) (hc k))

/-- The sum of the decoded digits is exactly a single remainder under
the mass invariant. The definition of decode is never used for execution. -/
theorem mass_mod (w x : ℕ) (hw : 0 < w)
    (hm : (decode w x).eval 1 < ((2^w-1 : ℕ) : ℤ)) :
    ((x % (2^w-1) : ℕ) : ℤ) = (decode w x).eval 1 := by
  let ds := Nat.digits (2^w) x
  have he : (decode w x).eval 1 = (ds.sum : ℤ) := by
    unfold decode
    change (listPoly ds).eval (((1:ℕ):ℤ)) = (ds.sum : ℤ)
    rw [listPoly_eval ds 1, Nat.ofDigits_one]
  have hsum : ds.sum < 2^w-1 := by
    rw [he] at hm
    exact_mod_cast hm
  have h := sum_mod (2^w) (base_gt_one w hw) ds
  rw [Nat.ofDigits_digits, Nat.mod_eq_of_lt hsum] at h
  rw [he, h]

end Swarm.BBFM7.CentralPackedDigits

#print axioms Swarm.BBFM7.CentralPackedDigits.decode_eq_of_eval
#print axioms Swarm.BBFM7.CentralPackedDigits.decode_mul
#print axioms Swarm.BBFM7.CentralPackedDigits.packed_mul_floor
#print axioms Swarm.BBFM7.CentralPackedDigits.lower_mul
#print axioms Swarm.BBFM7.CentralPackedDigits.mass_mod
