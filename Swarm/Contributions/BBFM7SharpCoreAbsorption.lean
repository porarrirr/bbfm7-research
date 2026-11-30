import Swarm.Contributions.BBFM7PositiveCoreMargin
import BBFM.Binary.Unimodality.PackedBinary

open Polynomial BinaryResearch BinaryShape BinaryPowerClosure BinaryCertificate
open Swarm.BBFM7.PositiveCore

namespace Swarm.BBFM7.SharpCoreAbsorption

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Exact ratio contraction under a Bernoulli convolution. In ratio
notation q/p is sent to ((1+q/p)/2)^2, not (1+q/p)/2. -/
theorem sharp_pair (p q a b c d : ℤ) (hp : 0 < p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hL : p*(a*c) ≤ q*b^2) (hR : p*(b*d) ≤ q*c^2)
    (hconn : 0 < a → 0 < d → 0 < b ∧ 0 < c) :
    4*p^2*((a+b)*(c+d)) ≤ (p+q)^2*(b+c)^2 := by
  have hcross : p^2*(a*d) ≤ q^2*(b*c) := by
    by_cases ha0 : a = 0
    · rw [ha0, zero_mul, mul_zero]
      positivity
    by_cases hd0 : d = 0
    · rw [hd0, mul_zero, mul_zero]
      positivity
    obtain ⟨hb', hc'⟩ := hconn (by omega) (by omega)
    have hprod := mul_le_mul hL hR
      (show 0 ≤ p*(b*d) by positivity) (show 0 ≤ q*b^2 by positivity)
    have hscaled : (p^2*(a*d))*(b*c) ≤ (q^2*(b*c))*(b*c) := by
      nlinarith only [hprod]
    by_contra! hbad
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_right hbad (mul_pos hb' hc'))
  have hL' := mul_le_mul_of_nonneg_left hL hp.le
  have hR' := mul_le_mul_of_nonneg_left hR hp.le
  have hs : 4*p^2*((a+b)*(c+d)) ≤
      4*p*q*(b^2+c^2)+4*(p^2+q^2)*(b*c) := by
    nlinarith only [hL', hR', hcross]
  have hgap := mul_nonneg (sq_nonneg (p-q)) (sq_nonneg (b-c))
  nlinarith only [hs, hgap]

/-- Scaled margin s/p. One ordinary Bernoulli costs at most 1/3 in
the reciprocal margin parameter p/s, including support boundaries. -/
def ScaledMargin (s p : ℤ) (f : ℤ → ℤ) : Prop :=
  ∀ z, s*f z^2 ≤ p*(f z^2-f (z-1)*f (z+1))

theorem scaled_step (s p a b c d : ℤ) (hs : 0 < s) (hsp : s ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hL : s*b^2 ≤ p*(b^2-a*c)) (hR : s*c^2 ≤ p*(c^2-b*d))
    (hconn : 0 < a → 0 < d → 0 < b ∧ 0 < c) :
    (3*s)*(b+c)^2 ≤ (3*p+s)*((b+c)^2-(a+b)*(c+d)) := by
  have hp : 0 < p := by omega
  have hL' : p*(a*c) ≤ (p-s)*b^2 := by nlinarith only [hL]
  have hR' : p*(b*d) ≤ (p-s)*c^2 := by nlinarith only [hR]
  have hsharp := sharp_pair p (p-s) a b c d hp (by omega)
    ha hb hc hd hL' hR' hconn
  have hscaled := mul_le_mul_of_nonneg_left hsharp (show 0 ≤ 3*p+s by omega)
  have hg := mul_nonneg (sq_nonneg s) (show 0 ≤ p-s by omega)
  have hfactor : (3*p+s)*(2*p-s)^2 ≤ 4*p^2*(3*p-2*s) := by
    nlinarith only [hg]
  have hfactor' := mul_le_mul_of_nonneg_right hfactor (sq_nonneg (b+c))
  have hfinal : (4*p^2)*((3*p+s)*((a+b)*(c+d))) ≤
      (4*p^2)*((3*p-2*s)*(b+c)^2) := by
    nlinarith only [hscaled,hfactor']
  have hpos : 0 < 4*p^2 := by positivity
  have hcancel : (3*p+s)*((a+b)*(c+d)) ≤ (3*p-2*s)*(b+c)^2 := by
    by_contra! hh
    exact (not_lt_of_ge hfinal) (mul_lt_mul_of_pos_left hh hpos)
  nlinarith only [hcancel]

theorem scaled_bernoulli {s p lo hi : ℤ} {f : ℤ → ℤ}
    (hs : 0 < s) (hsp : s ≤ p) (hshape : IntervalPositive f lo hi)
    (h : ScaledMargin s p f) : ScaledMargin (3*s) (3*p+s) (bernoulli f) := by
  intro z
  let a := f (z-1-1)
  let b := f (z-1)
  let c := f z
  let d := f (z+1)
  have hL := h (z-1)
  rw [show z-1+1=z by ring] at hL
  change s*b^2 ≤ p*(b^2-a*c) at hL
  have hR := h z
  change s*c^2 ≤ p*(c^2-b*d) at hR
  have hconn : 0 < a → 0 < d → 0 < b ∧ 0 < c := by
    intro ha hd
    have ha' := (hshape.2.2 (z-1-1)).mp ha
    have hd' := (hshape.2.2 (z+1)).mp hd
    exact ⟨(hshape.2.2 (z-1)).mpr (by omega), (hshape.2.2 z).mpr (by omega)⟩
  simp only [bernoulli, show z+1-1=z by ring]
  change (3*s)*(c+b)^2 ≤ (3*p+s)*((c+b)^2-(b+a)*(d+c))
  have hh := scaled_step s p a b c d hs hsp
    (hshape.2.1 _) (hshape.2.1 _) (hshape.2.1 _) (hshape.2.1 _) hL hR hconn
  simpa only [add_comm] using hh

/-- Two factors cost one unit in an integer margin parameter, instead
of multiplying that parameter by four. -/
theorem margin_binomial_two_add_one (P : ℤ[X]) (lo hi M : ℤ)
    (hM : 1 ≤ M) (hs : IntervalPositive (intCoeff P) lo hi)
    (h : Margin M (intCoeff P)) :
    Margin (M+1) (intCoeff ((1+X)^2*P)) := by
  have h0 : ScaledMargin 1 M (intCoeff P) := by
    intro z
    simpa only [one_mul] using h z
  have hf : intCoeff ((1+X)*P) = bernoulli (intCoeff P) :=
    funext (intCoeff_bernoulli P)
  have hfirst : ScaledMargin 3 (3*M+1) (intCoeff ((1+X)*P)) := by
    rw [hf]
    simpa only [mul_one] using scaled_bernoulli (s:=1) (p:=M) (by omega) hM hs h0
  have hsecond := scaled_bernoulli (s:=3) (p:=3*M+1) (by omega) (by omega)
    (bernoulli_polynomial_interval P lo hi hs) hfirst
  rw [← show intCoeff ((1+X)*((1+X)*P)) =
      bernoulli (intCoeff ((1+X)*P)) from funext (intCoeff_bernoulli _)] at hsecond
  have hsecond' : ScaledMargin 9 (9*M+6) (intCoeff ((1+X)^2*P)) := by
    simpa only [show (3:ℤ)*3=9 by norm_num, show 3*(3*M+1)+3=9*M+6 by ring,
      pow_two,mul_assoc] using hsecond
  intro z
  let f := intCoeff ((1+X)^2*P)
  have hh := hsecond' z
  change 9*f z^2 ≤ (9*M+6)*(f z^2-f (z-1)*f (z+1)) at hh
  have hg : 0 ≤ f z^2-f (z-1)*f (z+1) := by
    by_contra! hbad
    have hneg := mul_neg_of_pos_of_neg (show 0 < 9*M+6 by omega) hbad
    nlinarith only [hh,hneg,sq_nonneg (f z)]
  change f z^2 ≤ (M+1)*(f z^2-f (z-1)*f (z+1))
  nlinarith only [hh,hg]

/-- The original source needs only 2(M+1) <= b(2m) under the
coefficient-uniform bound, before exploiting stronger local suppression. -/
theorem source_lc_of_sharp_core_margin (m : ℕ) (hm : 2 ≤ m) (M : ℤ)
    (hM : 1 ≤ M) (hb : 2*(M+1) ≤ b (2*m))
    (h : Margin M (intCoeff (core m))) : CoeffLogConcave (numB (2*m)) := by
  let F : ℤ[X] := (1+X)^2*core m
  have hF : NN F := coeff_mul_nonneg _ _ (nn_bin _) (core_nn m)
  have hmargin : Margin (M+1) (intCoeff F) :=
    margin_binomial_two_add_one (core m) _ _ M hM (core_interval m hm) h
  intro k hk
  have hleft := count_dominates_zeroBlock (2*m) (k-1)
  have hright := count_dominates_zeroBlock (2*m) (k+1)
  rw [core_identity, coeff_add] at hleft hright
  have hh := hmargin (k : ℤ)
  rw [show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,
    show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega, intCoeff_nat,intCoeff_nat,intCoeff_nat] at hh
  have hres := absorb_sparse_error (b (2*m)) (M+1)
    (F.coeff (k-1)) (F.coeff k) (F.coeff (k+1))
    ((zeroBlock (2*m)).coeff (k-1)) ((zeroBlock (2*m)).coeff k)
    ((zeroBlock (2*m)).coeff (k+1))
    (by omega) hb (hF _) (hF _) (hF _)
    (zeroBlock_nn _ _) (zeroBlock_nn _ _) (zeroBlock_nn _ _)
    (by simpa only [add_comm] using hleft) (by simpa only [add_comm] using hright) hh
  rw [core_identity,coeff_add,coeff_add,coeff_add]
  simpa only [add_comm] using hres

/-- Packed evaluation of the actual positive core, without enumerating
partitions or using native_decide. -/
def packedCore : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, B => packedJump m B * packedCore m B +
      (1+B)^(2*m)*packedEven ((m+1)/2) (B^2)

lemma core_eval_packed (m B : ℕ) :
    (core m).eval (B:ℤ) = (packedCore m B:ℤ) := by
  induction m with
  | zero => simp [core,packedCore]
  | succ m ih =>
      rw [core,eval_add,eval_mul,eval_mul,jump_eval_packed,ih,
        numB_reduce_half (m+1),eval_comp]
      simp only [eval_pow,eval_add,eval_one,eval_X]
      have hh := numB_eval_packed ((m+1)/2) (B^2)
      push_cast at hh
      rw [hh]
      simp only [packedCore,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]

lemma core_coeff_digit (m B k : ℕ) (hm : 2 ≤ m) (hB : packedCore m 1 < B) :
    (core m).coeff k = (packedCore m B / B^k % B : ℕ) := by
  let D := 2*center (2*m)-2
  let p := coeffList (core m) D
  have hsup : ∀ i, D < i → (core m).coeff i = 0 := by
    intro i hi
    have hnn := core_nn m i
    by_contra hne
    have hp : 0 < (core m).coeff i := by omega
    have hp' : 0 < intCoeff (core m) (i:ℤ) := by
      rw [intCoeff_nat]
      exact hp
    have hu := ((core_interval m hm).2.2 (i:ℤ)).mp hp'
    dsimp [D] at hi
    omega
  have heq : listPoly p = core m := listPoly_coeffList _ _ hsup (core_nn m)
  have hval (a : ℕ) : Nat.ofDigits a p = packedCore m a := by
    have hcast : ((Nat.ofDigits a p:ℕ):ℤ) = (packedCore m a:ℤ) := by
      rw [← listPoly_eval,heq,core_eval_packed]
    exact_mod_cast hcast
  have hp : ∀ a ∈ p, a < B := by
    intro a ha
    have hh := mem_le_ofDigits_one p ha
    rw [hval] at hh
    exact hh.trans_lt hB
  rw [← heq,listPoly_coeff,getD_eq_packed_digit p B (by omega) hp,hval]

lemma core50_274 : (core 50).coeff 274 =
    444024791907819254778729220698691704142932389446525967280 := by
  rw [core_coeff_digit 50 (2^256) 274 (by decide) (by decide +kernel)]
  exact_mod_cast (show packedCore 50 (2^256) / (2^256)^274 % (2^256) =
    444024791907819254778729220698691704142932389446525967280 by decide +kernel)

lemma core50_275 : (core 50).coeff 275 =
    444119807392097352606497658197160547966577352995639588976 := by
  rw [core_coeff_digit 50 (2^256) 275 (by decide) (by decide +kernel)]
  exact_mod_cast (show packedCore 50 (2^256) / (2^256)^275 % (2^256) =
    444119807392097352606497658197160547966577352995639588976 by decide +kernel)

lemma core50_276 : (core 50).coeff 276 =
    444024791907819254778729220698691704142932389446525967280 := by
  rw [core_coeff_digit 50 (2^256) 276 (by decide) (by decide +kernel)]
  exact_mod_cast (show packedCore 50 (2^256) / (2^256)^276 % (2^256) =
    444024791907819254778729220698691704142932389446525967280 by decide +kernel)

lemma partition_count100 : b 100 = 9828 := by
  rw [← numB_coeff_zero 100]
  have h : (numB 100).eval (0:ℤ) = (packedEven 50 0:ℤ) :=
    numB_eval_packed 50 0
  rw [eval_zero] at h
  rw [h]
  exact_mod_cast (show packedEven 50 0 = 9828 by decide +kernel)

/-- Exact obstruction to the *sufficient condition* in #86, not to
BBFM.RevisedConjecture7. -/
theorem old_margin_at_50_impossible :
    ¬ ∃ M : ℤ, 1 ≤ M ∧ 8*M ≤ b 100 ∧ Margin M (intCoeff (core 50)) := by
  rintro ⟨M,hM,hB,hmargin⟩
  rw [partition_count100] at hB
  have hlim : M ≤ 1228 := by omega
  have h := hmargin 275
  rw [show (275:ℤ)=(275:ℕ) by norm_num,
    show ((275:ℕ):ℤ)-1=(274:ℕ) by norm_num,
    show ((275:ℕ):ℤ)+1=(276:ℕ) by norm_num,
    intCoeff_nat,intCoeff_nat,intCoeff_nat,core50_274,core50_275,core50_276] at h
  norm_num at h
  omega

/-- Scalar shift factor used in the actual all-ones block comparison.
The main bounded-composition and summation argument is in the note. -/
theorem nine_fifths_shift (m r : ℤ) (hr : 1 ≤ r) (hm : 4*r ≤ m) :
    9*r*(m+r+1) ≤ 5*(m-r+1)*(m-r) := by
  have h := mul_nonneg (show 0 ≤ m-4*r by omega) (show 0 ≤ 21*r+5 by omega)
  nlinarith only [h,sq_nonneg (m-4*r),hr]

#print axioms sharp_pair
#print axioms margin_binomial_two_add_one
#print axioms source_lc_of_sharp_core_margin
#print axioms old_margin_at_50_impossible
#print axioms nine_fifths_shift

end Swarm.BBFM7.SharpCoreAbsorption
