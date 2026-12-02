import Swarm.Contributions.BBFM7CentralPackedDigits

/-!
# Guarded polynomial evaluation for the concrete central certificates

This removes the assumed digit-offset identity in signed_guard_sound.
The signed polynomial is a proof-only object. Its evaluation is computed
by three exact geometric-moment quotients, one large-integer curvature
operation, and one mask comparison. All digits are bounded strictly below
the radix before the guard is interpreted.
-/

open Polynomial Finset
open scoped BigOperators

namespace Swarm.BBFM7.CentralPackedGuard

open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPackedDigits

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def radix : ℕ := 2^161
def guard : ℕ := 2^160

def mom0 (b : ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, b^i
def mom1 (b : ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, (i : ℤ)*b^i
def mom2 (b : ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, (i : ℤ)^2*b^i

/-- Exact finite geometric moment identities, including n=0. -/
theorem moments_identity (b : ℤ) (n : ℕ) :
    (b-1)*mom0 b n = b^n-1 ∧
    (b-1)*mom1 b n = ((n : ℤ)-1)*b^n-mom0 b n+1 ∧
    (b-1)*mom2 b n = ((n : ℤ)-1)^2*b^n-2*mom1 b n+mom0 b n-1 := by
  induction n with
  | zero => simp [mom0, mom1, mom2]
  | succ n ih =>
    obtain ⟨hg, hh, ht⟩ := ih
    simp only [mom0, mom1, mom2, Finset.sum_range_succ, Nat.cast_succ, pow_succ] at *
    exact ⟨by linear_combination hg, by linear_combination hh,
      by linear_combination ht⟩

/-- A single power and three exact divisions, independent of the number
of coefficient positions. For a fixed degree this value can be shared
across all 33 prefixes and all tilts. -/
def fastMoments (b : ℤ) (n : ℕ) : ℤ × ℤ × ℤ :=
  let u := b^n
  let g := (u-1)/(b-1)
  let h := (((n : ℤ)-1)*u-g+1)/(b-1)
  let t := (((n : ℤ)-1)^2*u-2*h+g-1)/(b-1)
  (g,h,t)

theorem fastMoments_eq (b : ℤ) (n : ℕ) (hb : b ≠ 1) :
    fastMoments b n = (mom0 b n, mom1 b n, mom2 b n) := by
  have hb' : b-1 ≠ 0 := by omega
  obtain ⟨hg, hh, ht⟩ := moments_identity b n
  have hg' := Int.ediv_eq_of_eq_mul_right hb' hg.symm
  have hh' := Int.ediv_eq_of_eq_mul_right hb' hh.symm
  have ht' := Int.ediv_eq_of_eq_mul_right hb' ht.symm
  simp only [fastMoments, hg', hh', ht']

noncomputable def zcoeff (L : ℤ[X]) (j : ℤ) : ℤ :=
  if 0 ≤ j then L.coeff j.toNat else 0

lemma zcoeff_nat (L : ℤ[X]) (i : ℕ) : zcoeff L (i : ℤ) = L.coeff i := by
  simp [zcoeff]

lemma coeff_shift (L : ℤ[X]) (r k : ℕ) :
    (L*X^r).coeff k = zcoeff L ((k : ℤ)-(r : ℤ)) := by
  rw [Polynomial.coeff_mul_X_pow']
  unfold zcoeff
  split_ifs with h1 h2
  · congr 1
    omega
  · omega
  · omega
  · rfl

theorem negative_curvature_coeff (L : ℤ[X]) (i : ℕ) :
    -((1-X)^2*L).coeff i =
      2*zcoeff L ((i : ℤ)-1)-zcoeff L ((i : ℤ)-2)-zcoeff L (i : ℤ) := by
  have he : (1-X)^2*L = L+C (-2 : ℤ)*(L*X^1)+L*X^2 := by
    simp only [map_neg, map_ofNat, pow_one]
    ring
  rw [he, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    coeff_shift, coeff_shift, zcoeff_nat]
  ring

noncomputable def rangePoly (n : ℕ) (f : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range n, monomial i (f i)

lemma rangePoly_coeff (n : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    (rangePoly n f).coeff i = if i < n then f i else 0 := by
  classical
  rw [rangePoly, Polynomial.finsetSum_coeff]
  by_cases hi : i < n
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Polynomial.coeff_monomial, hj, Ne.symm hj]
    · simp [Finset.mem_range, hi]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by
      intro he
      exact hi (he ▸ Finset.mem_range.mp hj)
    simp [Polynomial.coeff_monomial, hji, Ne.symm hji]

noncomputable def offsetPoly (L : ℤ[X]) (D xi R A E : ℕ) : ℤ[X] :=
  rangePoly (D+3) (fun i => (guard : ℤ)-(E : ℤ)-
    (A : ℤ)*((R : ℤ)-((i : ℤ)-(xi : ℤ)-1)^2)) - (1-X)^2*L

theorem offset_coeff (L : ℤ[X]) (D xi R A E i : ℕ) (hi : i < D+3) :
    (offsetPoly L D xi R A E).coeff i =
      (guard : ℤ)-(E : ℤ)-(A : ℤ)*((R : ℤ)-((i : ℤ)-(xi : ℤ)-1)^2)
        +2*zcoeff L ((i : ℤ)-1)-zcoeff L ((i : ℤ)-2)-zcoeff L (i : ℤ) := by
  rw [offsetPoly, Polynomial.coeff_sub, rangePoly_coeff, ite_eq_left hi]
  have h := negative_curvature_coeff L i
  linarith only [h]

theorem offset_eval (L : ℤ[X]) (D xi R A E : ℕ) (b : ℤ) :
    (offsetPoly L D xi R A E).eval b =
      ((guard : ℤ)-(E : ℤ))*mom0 b (D+3)-(b-1)^2*L.eval b-
      (A : ℤ)*((R : ℤ)*mom0 b (D+3)-
        (mom2 b (D+3)-2*((xi : ℤ)+1)*mom1 b (D+3)+
          ((xi : ℤ)+1)^2*mom0 b (D+3))) := by
  unfold offsetPoly
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, rangePoly,
    Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial]
  let c : ℤ := (xi : ℤ)+1
  have he :
      (∑ i ∈ Finset.range (D+3), ((guard : ℤ)-(E : ℤ)-
        (A : ℤ)*((R : ℤ)-((i : ℤ)-(xi : ℤ)-1)^2))*b^i) =
      (((guard : ℤ)-(E : ℤ)-(A : ℤ)*(R : ℤ)+(A : ℤ)*c^2)*mom0 b (D+3)
        +(A : ℤ)*mom2 b (D+3)-2*(A : ℤ)*c*mom1 b (D+3)) := by
    calc
      _ = ∑ i ∈ Finset.range (D+3),
          (((guard : ℤ)-(E : ℤ)-(A : ℤ)*(R : ℤ)+(A : ℤ)*c^2)*b^i
            +(A : ℤ)*((i : ℤ)^2*b^i)-2*(A : ℤ)*c*((i : ℤ)*b^i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [c]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp only [mom0, mom1, mom2, Finset.mul_sum]
  rw [he]
  dsimp [c]
  ring

/-- All calculations are integer operations. D is the source degree,
xi the envelope center, A=B*2^20 in the 2^80 scale, E the missing mass. -/
def guardValue (x D xi R A E : ℕ) : ℤ :=
  let b : ℤ := radix
  let m := fastMoments b (D+3)
  let c : ℤ := (xi : ℤ)+1
  ((guard : ℤ)-(E : ℤ))*m.1-(b-1)^2*(x : ℤ)-
    (A : ℤ)*((R : ℤ)*m.1-(m.2.2-2*c*m.2.1+c^2*m.1))

def guardCheck (x D xi R A E : ℕ) : Bool :=
  let v := guardValue x D xi R A E
  decide (0 ≤ v) && decide
    (v.toNat &&& guardMask 161 (D+3) = guardMask 161 (D+3))

theorem guardValue_eq (x D xi R A E : ℕ) :
    guardValue x D xi R A E =
      (offsetPoly (decode 161 x) D xi R A E).eval (radix : ℤ) := by
  unfold guardValue
  dsimp only
  rw [fastMoments_eq _ _ (by norm_num [radix]), offset_eval]
  have h := decode_eval 161 x
  change (decode 161 x).eval (radix : ℤ) = (x : ℤ) at h
  rw [h]

/-- Uniform bounds for the offset digits. The actual coarse degree is
at most 9198; the relaxed 10000 bound gives generous guard slack. -/
theorem offset_bounds (L : ℤ[X]) (D xi R A E : ℕ)
    (hD : D ≤ 10000) (hxi : xi ≤ D) (hR : R ≤ 10^9)
    (hA : A ≤ scale) (hE : E ≤ scale)
    (hL : ∀ i, 0 ≤ L.coeff i ∧ L.coeff i ≤ (scale : ℤ))
    (hsupp : ∀ i, D < i → L.coeff i = 0) (i : ℕ) :
    0 ≤ (offsetPoly L D xi R A E).coeff i ∧
      (offsetPoly L D xi R A E).coeff i < (radix : ℤ) := by
  have hscale : 0 ≤ (scale : ℤ) := by positivity
  have hz (j : ℤ) : 0 ≤ zcoeff L j ∧ zcoeff L j ≤ (scale : ℤ) := by
    unfold zcoeff
    split_ifs
    · exact hL _
    · exact ⟨le_rfl, hscale⟩
  by_cases hi : i < D+3
  · let d : ℤ := (i : ℤ)-(xi : ℤ)-1
    have hd1 : -10002 ≤ d := by dsimp [d]; omega
    have hd2 : d ≤ 10002 := by dsimp [d]; omega
    have hd3 : d^2 ≤ 10002^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd2) (show 0 ≤ 10002+d by omega)]
    have hAr : (A : ℤ) ≤ (scale : ℤ) := by exact_mod_cast hA
    have hEr : (E : ℤ) ≤ (scale : ℤ) := by exact_mod_cast hE
    have hRr : (R : ℤ) ≤ 10^9 := by exact_mod_cast hR
    have hAR := mul_le_mul hAr hRr (show 0 ≤ (R : ℤ) by positivity) hscale
    have hAd := mul_le_mul hAr hd3 (sq_nonneg d) hscale
    have hAR0 : 0 ≤ (A : ℤ)*(R : ℤ) := by positivity
    have hAd0 : 0 ≤ (A : ℤ)*d^2 := by positivity
    have hE0 : 0 ≤ (E : ℤ) := by positivity
    have hlo : 0 ≤ (guard : ℤ)-3*(scale : ℤ)-(scale : ℤ)*10^9 := by
      norm_num [guard, scale]
    have hhi : (guard : ℤ)+2*(scale : ℤ)+(scale : ℤ)*10002^2 < (radix : ℤ) := by
      norm_num [guard, scale, radix]
    rw [offset_coeff L D xi R A E i hi]
    change 0 ≤ (guard : ℤ)-(E : ℤ)-(A : ℤ)*((R : ℤ)-d^2)
        +2*zcoeff L ((i : ℤ)-1)-zcoeff L ((i : ℤ)-2)-zcoeff L (i : ℤ) ∧
      (guard : ℤ)-(E : ℤ)-(A : ℤ)*((R : ℤ)-d^2)
        +2*zcoeff L ((i : ℤ)-1)-zcoeff L ((i : ℤ)-2)-zcoeff L (i : ℤ) < (radix : ℤ)
    constructor <;> nlinarith only [hEr, hAR, hAd, hAR0, hAd0, hE0, hlo, hhi,
      (hz ((i : ℤ)-1)).1, (hz ((i : ℤ)-1)).2,
      (hz ((i : ℤ)-2)).1, (hz ((i : ℤ)-2)).2, (hz (i : ℤ)).1, (hz (i : ℤ)).2]
  · have hout (j : ℤ) (hj : (D : ℤ) < j) : zcoeff L j = 0 := by
      rw [zcoeff, ite_eq_left (by omega)]
      exact hsupp _ (by omega)
    have hcurv := negative_curvature_coeff L i
    rw [hout ((i : ℤ)-1) (by omega), hout ((i : ℤ)-2) (by omega),
      hout (i : ℤ) (by omega)] at hcurv
    rw [offsetPoly, Polynomial.coeff_sub, rangePoly_coeff, ite_eq_right hi]
    have hc : ((1-X)^2*L).coeff i = 0 := by linarith only [hcurv]
    rw [hc]
    norm_num [radix]

/-- This is the missing soundness step of the packed guard. The
coefficient-to-digit equation is derived from polynomial evaluation,
not supplied as a hypothesis. The executable test touches no individual
coefficient. -/
theorem guardCheck_sound (x D xi R A E : ℕ)
    (hD : D ≤ 10000) (hxi : xi ≤ D) (hR : R ≤ 10^9)
    (hA : A ≤ scale) (hE : E ≤ scale)
    (hL : ∀ i, (decode 161 x).coeff i ≤ (scale : ℤ))
    (hsupp : ∀ i, D < i → (decode 161 x).coeff i = 0)
    (hc : guardCheck x D xi R A E = true) (i : ℕ) (hi : i < D+3) :
    (A : ℤ)*((R : ℤ)-((i : ℤ)-(xi : ℤ)-1)^2) ≤
      2*zcoeff (decode 161 x) ((i : ℤ)-1)-
        zcoeff (decode 161 x) ((i : ℤ)-2)-zcoeff (decode 161 x) (i : ℤ)-(E : ℤ) := by
  let v := guardValue x D xi R A E
  let L := decode 161 x
  let P := offsetPoly L D xi R A E
  have hc' : (decide (0 ≤ v) &&
      decide (v.toNat &&& guardMask 161 (D+3) = guardMask 161 (D+3))) = true := hc
  obtain ⟨h0, hmask⟩ := Bool.and_eq_true_iff.mp hc'
  have hv : 0 ≤ v := of_decide_eq_true h0
  have hm : v.toNat &&& guardMask 161 (D+3) = guardMask 161 (D+3) :=
    of_decide_eq_true hmask
  have hb := offset_bounds L D xi R A E hD hxi hR hA hE
    (fun k => ⟨decode_nonneg 161 x k (by decide), hL k⟩) hsupp
  have he : P.eval ((2^161 : ℕ) : ℤ) = (v.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hv]
    exact (guardValue_eq x D xi R A E).symm
  have hdecode := decode_eq_of_eval 161 v.toNat (by decide) P
    (fun k => (hb k).1) (fun k => (hb k).2) he
  have hd := guard_digit 161 (D+3) v.toNat i (by decide) hi hm
  have hd' : (guard : ℤ) ≤ (digit 161 v.toNat i : ℤ) := by
    exact_mod_cast hd
  rw [← decode_coeff 161 v.toNat i (by decide), hdecode] at hd'
  change (guard : ℤ) ≤ (offsetPoly L D xi R A E).coeff i at hd'
  rw [offset_coeff L D xi R A E i hi] at hd'
  linarith only [hd']

end Swarm.BBFM7.CentralPackedGuard

#print axioms Swarm.BBFM7.CentralPackedGuard.fastMoments_eq
#print axioms Swarm.BBFM7.CentralPackedGuard.offset_bounds
#print axioms Swarm.BBFM7.CentralPackedGuard.guardCheck_sound
