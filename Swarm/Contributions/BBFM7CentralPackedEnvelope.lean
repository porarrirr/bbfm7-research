import Swarm.Contributions.BBFM7CentralPackedGuard
import Swarm.Contributions.BBFM7CentralUnconditionalCurvature

/-!
# Exact semantic endpoint of packed central replay

A checked guard and a coefficientwise lower representation of the actual
normalized source imply the full signed henv inequality of CoarseEnvelope.
The missing mass is computed by one remainder; no externally calculated
error budget or coefficient table is assumed. Also expose the positive
mixture operations needed to establish the lower representation through
the actual source recurrence.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open scoped BigOperators

namespace Swarm.BBFM7.CentralPackedEnvelope

open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPackedDigits
open Swarm.BBFM7.CentralPackedGuard

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- A nonnegative scalar is rounded down by exact natural division. -/
theorem floor_ratio_le (a b : ℕ) (hb : 0 < b) :
    ((scale*a/b : ℕ) : ℝ) ≤ (scale : ℝ)*((a : ℝ)/(b : ℝ)) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have h := Nat.div_mul_le_self (scale*a) b
  have h' : ((scale*a/b : ℕ) : ℝ)*(b : ℝ) ≤ (scale : ℝ)*(a : ℝ) := by
    exact_mod_cast h
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hb').mpr h'

theorem lower_monomial (a j : ℕ) (r : ℝ) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : (a : ℝ) ≤ (scale : ℝ)*r) :
    Lower (a*radix^j) (monomial j r) := by
  have haS : a ≤ scale := by
    have h : (a : ℝ) ≤ (scale : ℝ) := ha.trans (by
      simpa using mul_le_mul_of_nonneg_left hr1 (show 0 ≤ (scale : ℝ) by positivity))
    exact_mod_cast h
  have hab : a < radix := haS.trans_lt (by norm_num [scale, radix])
  have hnn (k : ℕ) : 0 ≤ (monomial j (a : ℤ)).coeff k := by
    by_cases h : k = j
    · simp [Polynomial.coeff_monomial, h]
    · simp [Polynomial.coeff_monomial, h, Ne.symm h]
  have hbound (k : ℕ) : (monomial j (a : ℤ)).coeff k < ((2^161 : ℕ) : ℤ) := by
    have ht : (a : ℤ) < ((2^161 : ℕ) : ℤ) := by exact_mod_cast hab
    by_cases h : k = j
    · simpa [Polynomial.coeff_monomial, h] using ht
    · simp [Polynomial.coeff_monomial, h, Ne.symm h]
  have he : (monomial j (a : ℤ)).eval ((2^161 : ℕ) : ℤ) =
      ((a*radix^j : ℕ) : ℤ) := by
    simp [Polynomial.eval_monomial, radix]
  have hd := decode_eq_of_eval 161 (a*radix^j) (by decide) _ hnn hbound he
  intro k
  have hc := congrArg (fun P : ℤ[X] => P.coeff k) hd
  rw [decode_coeff _ _ _ (by decide)] at hc
  by_cases h : k = j
  · subst k
    have hca : digit 161 (a*radix^j) j = a := by
      simp [Polynomial.coeff_monomial] at hc
      exact_mod_cast hc
    rw [hca]
    simpa [Polynomial.coeff_monomial] using ha
  · have hcz : digit 161 (a*radix^j) k = 0 := by
      simp [Polynomial.coeff_monomial, h, Ne.symm h] at hc
      exact_mod_cast hc
    simp [hcz, Polynomial.coeff_monomial, h, Ne.symm h]

theorem lower_const (a : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : (a : ℝ) ≤ (scale : ℝ)*r) : Lower a (C r) := by
  simpa [Polynomial.monomial_zero_left] using lower_monomial a 0 r hr0 hr1 ha

theorem lower_add (x y : ℕ) (P Q : ℝ[X])
    (hx : Lower x P) (hy : Lower y Q)
    (hmP : P.eval 1 ≤ 1) (hmQ : Q.eval 1 ≤ 1) : Lower (x+y) (P+Q) := by
  have hm : (decode 161 x).eval 1 + (decode 161 y).eval 1 <
      ((2^161 : ℕ) : ℤ) :=
    (add_le_add (hx.mass_le hmP) (hy.mass_le hmQ)).trans_lt (by norm_num [scale])
  have h := decode_add 161 x y (by decide) hm
  intro k
  have he := congrArg (fun R : ℤ[X] => (R.map (Int.castRingHom ℝ)).coeff k) h
  have hc : (digit 161 (x+y) k : ℝ) =
      (digit 161 x k : ℝ)+(digit 161 y k : ℝ) := by
    have h1 := decodeReal_coeff 161 (x+y) k (by norm_num)
    have h2 := decodeReal_coeff 161 x k (by norm_num)
    have h3 := decodeReal_coeff 161 y k (by norm_num)
    calc
      _ = (decodeReal 161 (x+y)).coeff k := h1.symm
      _ = (decodeReal 161 x).coeff k+(decodeReal 161 y).coeff k := by
        simpa [decodeReal, Polynomial.map_add, Polynomial.coeff_add] using he
      _ = _ := by rw [h2,h3]
  rw [hc, Polynomial.coeff_add, mul_add]
  exact add_le_add (hx k) (hy k)

theorem lower_scalar (n x a : ℕ) (P : ℝ[X]) (r : ℝ)
    (hx : Lower x P) (hmP : P.eval 1 ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : (a : ℝ) ≤ (scale : ℝ)*r) :
    Lower (floorPacked 161 80 n (x*a)) (C r*P) := by
  have h := lower_mul n a x (C r) P (lower_const a r hr0 hr1 ha) hx
    (by simpa using hr1) hmP
  simpa [Nat.mul_comm a x] using h

theorem lower_mixture (n x y a b : ℕ) (P Q : ℝ[X]) (r t : ℝ)
    (hx : Lower x P) (hy : Lower y Q)
    (hmP : P.eval 1 ≤ 1) (hmQ : Q.eval 1 ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : (a : ℝ) ≤ (scale : ℝ)*r) (hb : (b : ℝ) ≤ (scale : ℝ)*t) :
    Lower (floorPacked 161 80 n (x*a)+floorPacked 161 80 n (y*b))
      (C r*P+C t*Q) := by
  apply lower_add _ _ _ _ (lower_scalar n x a P r hx hmP hr0 hr1 ha)
    (lower_scalar n y b Q t hy hmQ ht0 ht1 hb)
  · rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact (mul_le_mul_of_nonneg_left hmP hr0).trans (by simpa using hr1)
  · rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact (mul_le_mul_of_nonneg_left hmQ ht0).trans (by simpa using ht1)

noncomputable def normalizedPoly (P : ℝ[X]) : ℝ[X] :=
  C (1/P.eval 1)*P

lemma normalized_coeff (P : ℝ[X]) (k : ℕ) :
    (normalizedPoly P).coeff k = (1/P.eval 1)*P.coeff k := by
  simp [normalizedPoly, Polynomial.coeff_C_mul]

lemma normalized_mass (P : ℝ[X]) (h : 0 < P.eval 1) :
    (normalizedPoly P).eval 1 = 1 := by
  rw [normalizedPoly, Polynomial.eval_mul, Polynomial.eval_C]
  field_simp [ne_of_gt h]

/-- Exact normalization of the positive sum appearing in the source
recurrence. The mixture weights are its actual two evaluation masses. -/
theorem normalized_add (P Q : ℝ[X]) (hP : 0 < P.eval 1) (hQ : 0 < Q.eval 1) :
    normalizedPoly (P+Q) =
      C (P.eval 1/(P.eval 1+Q.eval 1))*normalizedPoly P+
      C (Q.eval 1/(P.eval 1+Q.eval 1))*normalizedPoly Q := by
  have hpq : 0 < P.eval 1+Q.eval 1 := by positivity
  ext k
  simp only [normalized_coeff, Polynomial.eval_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul]
  field_simp [ne_of_gt hP, ne_of_gt hQ, ne_of_gt hpq]

theorem normalized_mul (P Q : ℝ[X]) (hP : 0 < P.eval 1) (hQ : 0 < Q.eval 1) :
    normalizedPoly (P*Q) = normalizedPoly P*normalizedPoly Q := by
  unfold normalizedPoly
  rw [Polynomial.eval_mul]
  have he : (1 : ℝ)/(P.eval 1*Q.eval 1) = (1/P.eval 1)*(1/Q.eval 1) := by
    field_simp [ne_of_gt hP, ne_of_gt hQ]
  rw [he, Polynomial.C_mul]
  ring

/-- The mass of two distinct signed coordinates of a nonnegative
polynomial is at most its total mass, including zero-extension indices. -/
private lemma coeff_indicator (P : ℝ[X]) (j : ℤ) :
    coeffZ P j = ∑ i ∈ P.support, if (i : ℤ) = j then P.coeff i else 0 := by
  classical
  by_cases hj : 0 ≤ j
  · rw [coeffZ, ite_eq_left hj]
    have he (i : ℕ) : ((i : ℤ) = j) ↔ i = j.toNat := by omega
    simp_rw [he]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · exact Polynomial.notMem_support_iff.mp hm
  · rw [coeffZ, ite_eq_right hj]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : (i : ℤ) ≠ j := by omega
    simp [hi]

lemma pair_mass (P : ℝ[X]) (hP : ∀ k, 0 ≤ P.coeff k)
    (i j : ℤ) (hij : i ≠ j) : coeffZ P i+coeffZ P j ≤ P.eval 1 := by
  classical
  rw [coeff_indicator P i, coeff_indicator P j, ← Finset.sum_add_distrib,
    Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  apply Finset.sum_le_sum
  intro k _
  by_cases hi : (k : ℤ) = i
  · have hj : (k : ℤ) ≠ j := fun h => hij (hi.symm.trans h)
    rw [ite_eq_left hi, ite_eq_right hj, add_zero]
  · by_cases hj : (k : ℤ) = j
    · rw [ite_eq_right hi, ite_eq_left hj, zero_add]
    · rw [ite_eq_right hi, ite_eq_right hj]
      simpa using hP k

def missingMass (x : ℕ) : ℕ := scale-x%(radix-1)

/-- The executable checker includes the two exterior radius inequalities.
They are cheap integer tests and allow arbitrary signed index extension. -/
def sourceGuardCheck (x D xi R B : ℕ) : Bool :=
  decide (D ≤ 10000 ∧ xi ≤ D ∧ R ≤ 10^9 ∧ B ≤ 2^60 ∧
    R ≤ (xi+1)^2 ∧ R ≤ (D+1-xi)^2) &&
    guardCheck x D xi R (B*2^20) (missingMass x)

theorem sourceGuardCheck_sound (x D xi R B : ℕ) (P : ℝ[X])
    (hx : Lower x P) (hmP : P.eval 1 = 1)
    (hsupp : ∀ k, D < k → P.coeff k = 0)
    (hcheck : sourceGuardCheck x D xi R B = true) (j : ℤ) :
    (B : ℝ)/2^60*((R : ℝ)-((j : ℝ)-(xi : ℝ))^2) ≤ second (coeffZ P) j := by
  unfold sourceGuardCheck at hcheck
  obtain ⟨hmeta, hguard⟩ := Bool.and_eq_true_iff.mp hcheck
  have hmeta' : D ≤ 10000 ∧ xi ≤ D ∧ R ≤ 10^9 ∧ B ≤ 2^60 ∧
      R ≤ (xi+1)^2 ∧ R ≤ (D+1-xi)^2 := of_decide_eq_true hmeta
  obtain ⟨hD,hxi,hR,hB,hRlo,hRhi⟩ := hmeta'
  let L := decode 161 x
  let E := missingMass x
  let V := C (scale : ℝ)*P-decodeReal 161 x
  have hmL : L.eval 1 ≤ (scale : ℤ) := hx.mass_le hmP.le
  have hL (k : ℕ) : L.coeff k ≤ (scale : ℤ) :=
    (coeff_le_eval_one L (fun i => decode_nonneg 161 x i (by decide)) k).trans hmL
  have hsuppL (k : ℕ) (hk : D < k) : L.coeff k = 0 := by
    have hd := hx k
    rw [hsupp k hk, mul_zero] at hd
    have he : digit 161 x k = 0 := by
      exact_mod_cast (le_antisymm hd (show 0 ≤ (digit 161 x k : ℝ) by positivity))
    change (decode 161 x).coeff k = 0
    rw [decode_coeff _ _ _ (by decide), he]
    simp
  have hmod : ((x%(radix-1) : ℕ) : ℤ) = L.eval 1 :=
    mass_mod 161 x (by decide) (hmL.trans_lt (by norm_num [scale]))
  have hmodle : x%(radix-1) ≤ scale := by
    rw [← hmod] at hmL
    exact_mod_cast hmL
  have hE : (E : ℝ) = (scale : ℝ)-(decodeReal 161 x).eval 1 := by
    dsimp only [E, missingMass]
    rw [Nat.cast_sub hmodle, decodeReal_eval_one]
    have he := congrArg (fun z : ℤ => (z:ℝ)) hmod
    push_cast at he
    exact congrArg (fun r : ℝ => (scale : ℝ)-r) he
  have hV (k : ℕ) : 0 ≤ V.coeff k := by
    change 0 ≤ (C (scale : ℝ)*P-decodeReal 161 x).coeff k
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, decodeReal_coeff _ _ _ (by decide)]
    exact sub_nonneg.mpr (hx k)
  have hVmass : V.eval 1 = (E : ℝ) := by
    change (C (scale : ℝ)*P-decodeReal 161 x).eval 1 = (E : ℝ)
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hmP, mul_one, hE]
  have hVcoeff (i : ℤ) : coeffZ V i =
      (scale : ℝ)*coeffZ P i-(zcoeff L i : ℝ) := by
    by_cases hi : 0 ≤ i
    · simp [V, L, coeffZ, zcoeff, hi, decodeReal, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_map]
    · simp [coeffZ, zcoeff, hi]
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  by_cases hj : -1 ≤ j ∧ j ≤ (D : ℤ)+1
  · let i := (j+1).toNat
    have hiz : (i : ℤ) = j+1 := Int.toNat_of_nonneg (by omega)
    have hi : i < D+3 := by omega
    have hA : B*2^20 ≤ scale := by
      exact (Nat.mul_le_mul_right (2^20) hB).trans (by norm_num [scale])
    have hgi := guardCheck_sound x D xi R (B*2^20) E hD hxi hR hA
      (Nat.sub_le _ _) hL hsuppL hguard i hi
    rw [hiz] at hgi
    have he0 : j+1-(xi : ℤ)-1 = j-(xi : ℤ) := by omega
    have he1 : j+1-1 = j := by omega
    have he2 : j+1-2 = j-1 := by omega
    rw [he0, he1, he2] at hgi
    have hr : ((B*2^20 : ℕ) : ℝ)*((R : ℝ)-((j : ℝ)-(xi : ℝ))^2) ≤
        2*(zcoeff L j : ℝ)-(zcoeff L (j-1) : ℝ)-(zcoeff L (j+1) : ℝ)-(E : ℝ) := by
      exact_mod_cast hgi
    have hpair := pair_mass V hV (j-1) (j+1) (by omega)
    rw [hVcoeff, hVcoeff, hVmass] at hpair
    have hcenter : 0 ≤ coeffZ V j := by
      by_cases h : 0 ≤ j
      · simpa [coeffZ, h] using hV j.toNat
      · simp [coeffZ, h]
    rw [hVcoeff] at hcenter
    have hcurv : ((B*2^20 : ℕ) : ℝ)*((R : ℝ)-((j : ℝ)-(xi : ℝ))^2) ≤
        (scale : ℝ)*second (coeffZ P) j := by
      unfold second
      nlinarith only [hr, hpair, hcenter]
    apply (mul_le_mul_iff_of_pos_left hs).mp
    have hscl : (scale:ℝ)*((B:ℝ)/2^60*((R:ℝ)-((j:ℝ)-(xi:ℝ))^2)) =
        ((B*2^20:ℕ):ℝ)*((R:ℝ)-((j:ℝ)-(xi:ℝ))^2) := by
      norm_num [scale]
      ring
    rw [hscl]
    exact hcurv
  · have hz (l : ℤ) (hl : l = j ∨ l = j-1 ∨ l = j+1) : coeffZ P l = 0 := by
      by_cases h : 0 ≤ l
      · rw [coeffZ, ite_eq_left h]
        exact hsupp _ (by omega)
      · simp [coeffZ, h]
    unfold second
    rw [hz j (Or.inl rfl), hz (j-1) (Or.inr (Or.inl rfl)),
      hz (j+1) (Or.inr (Or.inr rfl))]
    simp only [mul_zero, sub_zero, add_zero]
    have hRlor : (R : ℝ) ≤ ((xi : ℝ)+1)^2 := by exact_mod_cast hRlo
    have hRhir : (R : ℝ) ≤ ((D : ℝ)+1-(xi : ℝ))^2 := by
      have he : ((D+1-xi : ℕ) : ℝ) = (D : ℝ)+1-(xi : ℝ) := by
        rw [Nat.cast_sub (by omega : xi ≤ D+1)]
        push_cast <;> ring
      have h : (R : ℝ) ≤ ((D+1-xi : ℕ) : ℝ)^2 := by exact_mod_cast hRhi
      rwa [he] at h
    have hx0 : 0 ≤ (xi : ℝ) := by positivity
    have hxD : (xi : ℝ) ≤ (D : ℝ) := by exact_mod_cast hxi
    have hsq : (R : ℝ) ≤ ((j : ℝ)-(xi : ℝ))^2 := by
      have hside : j < -1 ∨ (D : ℤ)+1 < j := by omega
      rcases hside with h | h
      · have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        nlinarith only [hRlor, mul_nonneg (show 0 ≤ -1-(j : ℝ) by linarith)
          (show 0 ≤ 2*(xi : ℝ)+1-(j : ℝ) by linarith)]
      · have hjr : (D : ℝ)+1 ≤ (j : ℝ) := by
          exact_mod_cast (show (D : ℤ)+1 ≤ j by omega)
        nlinarith only [hRhir, mul_nonneg (show 0 ≤ (j : ℝ)-(D : ℝ)-1 by linarith)
          (show 0 ≤ (j : ℝ)+(D : ℝ)+1-2*(xi : ℝ) by linarith)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsq)

/-- The exact henv inequality of #345, no probability-array oracle. The
only remaining computational obligation is to construct x from the
source by the already sound lower operations and prove its guard true. -/
theorem packed_henv (x D xi R B : ℕ) (A : ℝ[X]) (hm : 0 < polyMass A)
    (hx : Lower x (normalizedPoly A))
    (hsupp : ∀ k, D < k → A.coeff k = 0)
    (hc : sourceGuardCheck x D xi R B = true) (j : ℤ) :
    polyMass A*((B : ℝ)/2^60)*((R : ℝ)-((j : ℝ)-(xi : ℝ))^2) ≤
      second (coeffZ A) j := by
  have hm' : 0 < A.eval 1 := hm
  have hn := sourceGuardCheck_sound x D xi R B (normalizedPoly A) hx
    (normalized_mass A hm') (fun k hk => by rw [normalized_coeff, hsupp k hk, mul_zero]) hc j
  have hcoeff (i : ℤ) : coeffZ (normalizedPoly A) i = (1/A.eval 1)*coeffZ A i := by
    by_cases hi : 0 ≤ i
    · simp [coeffZ, hi, normalized_coeff]
    · simp [coeffZ, hi]
  unfold second at hn ⊢
  rw [hcoeff, hcoeff, hcoeff] at hn
  have hp := mul_le_mul_of_nonneg_left hn hm'.le
  unfold polyMass
  have hden : 2*coeffZ A j-coeffZ A (j-1)-coeffZ A (j+1) =
      A.eval 1*(2*(1/A.eval 1*coeffZ A j)-1/A.eval 1*coeffZ A (j-1)-
        1/A.eval 1*coeffZ A (j+1)) := by
    field_simp [hm'.ne']
  simpa [mul_assoc] using hp.trans_eq hden.symm

theorem actual_prefix_henv (x xi R B M a : ℕ) (ha : a ≤ M) (y : ℝ) (hy : 0 ≤ y)
    (hx : Lower x (normalizedPoly (tiltedPoly (prefixNumerator M a) y)))
    (hc : sourceGuardCheck x (2*center (2*M)) xi R B = true) (j : ℤ) :
    let A := tiltedPoly (prefixNumerator M a) y
    polyMass A*((B : ℝ)/2^60)*((R : ℝ)-((j : ℝ)-(xi : ℝ))^2) ≤
      second (coeffZ A) j := by
  have hm := polyMass_prefixFamily_pos M a 0 ha (by decide) trivial y hy
  rw [prefixFamily, ite_eq_left rfl] at hm
  apply packed_henv x (2*center (2*M)) xi R B _ hm hx _ hc j
  intro k hk
  have hle : (prefixNumerator M a).coeff k ≤ (numB (2*M)).coeff k := by
    rw [prefixNumerator_eq_blocks M a ha, numB_unrolled M,
      Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i _ _ => sourceBlock_nonneg M i k)
  have hz : (prefixNumerator M a).coeff k = 0 :=
    le_antisymm (hle.trans (le_of_eq (numB_support (2*M) k hk)))
      (prefixNumerator_nonnegative M a k)
  rw [tiltedPoly_coeff, hz]
  simp

end Swarm.BBFM7.CentralPackedEnvelope

#print axioms Swarm.BBFM7.CentralPackedEnvelope.lower_mixture
#print axioms Swarm.BBFM7.CentralPackedEnvelope.sourceGuardCheck_sound
#print axioms Swarm.BBFM7.CentralPackedEnvelope.actual_prefix_henv
