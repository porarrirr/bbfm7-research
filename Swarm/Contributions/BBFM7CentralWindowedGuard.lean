import Swarm.Contributions.BBFM7CentralWindowedCarry
import Swarm.Contributions.BBFM7CentralWitnessData

/-!
# Windowed precomputed guard with zero-tail extension

Precomputes `fastMoments` and `guardMask` once per window width `W`,
proves exact equality with the approved `CentralPackedGuard.guardCheck`,
and extends the guard on shifted state `X^s.off * decode 161 s.p` to
all integer indices via `CentralWitnessData.zero_tail_window`.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPackedDigits hiding scale Lower
open Swarm.BBFM7.CentralPackedGuard
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralWindowedCarry

namespace Swarm.BBFM7.CentralWindowedGuard

structure GuardTable where
  W : ℕ
  m0 : ℤ
  m1 : ℤ
  m2 : ℤ
  gmask : ℕ

def mkGuardTable (W : ℕ) : GuardTable :=
  let m := fastMoments (radix : ℤ) (W + 3)
  ⟨W, m.1, m.2.1, m.2.2, guardMask 161 (W + 3)⟩

def guardCheckFast (gt : GuardTable) (x xi R A E : ℕ) : Bool :=
  let c : ℤ := (xi : ℤ) + 1
  let k0 : ℤ := (guard : ℤ) - (E : ℤ) - (A : ℤ) * ((R : ℤ) - c * c)
  let v : ℤ := k0 * gt.m0 - (2 * (A : ℤ) * c) * gt.m1 + (A : ℤ) * gt.m2 -
    (((x <<< 322 : ℕ) : ℤ) - 2 * ((x <<< 161 : ℕ) : ℤ) + (x : ℤ))
  decide (0 ≤ v) && decide (v.toNat &&& gt.gmask = gt.gmask)

set_option exponentiation.threshold 322 in
theorem guardCheckFast_eq (W x xi R A E : ℕ) :
    guardCheckFast (mkGuardTable W) x xi R A E =
      CentralPackedGuard.guardCheck x W xi R A E := by
  unfold guardCheckFast mkGuardTable CentralPackedGuard.guardCheck CentralPackedGuard.guardValue
  have hx1 : ((x <<< 161 : ℕ) : ℤ) = (radix : ℤ) * (x : ℤ) := by
    rw [Nat.shiftLeft_eq, Nat.cast_mul, radix]
    ring
  have hx2 : ((x <<< 322 : ℕ) : ℤ) = (radix : ℤ)^2 * (x : ℤ) := by
    rw [Nat.shiftLeft_eq, Nat.cast_mul, radix]
    push_cast
    exact mul_comm _ _
  have hv :
      let m := fastMoments (radix : ℤ) (W + 3)
      let c : ℤ := (xi : ℤ) + 1
      let k0 : ℤ := (guard : ℤ) - (E : ℤ) - (A : ℤ) * ((R : ℤ) - c * c)
      k0 * m.1 - (2 * (A : ℤ) * c) * m.2.1 + (A : ℤ) * m.2.2 -
        (((x <<< 322 : ℕ) : ℤ) - 2 * ((x <<< 161 : ℕ) : ℤ) + (x : ℤ)) =
      ((guard : ℤ) - (E : ℤ)) * m.1 - ((radix : ℤ) - 1)^2 * (x : ℤ) -
        (A : ℤ) * ((R : ℤ) * m.1 - (m.2.2 - 2 * c * m.2.1 + c^2 * m.1)) := by
    dsimp only
    rw [hx1, hx2]
    ring
  dsimp only
  rw [hv]

/-- Windowed guard on a shifted state `s` using a precomputed `GuardTable` of width `gt.W`.
Checks `s.p < (2^161)^(gt.W - 1)` in O(1) via right-shift, pads one zero digit on the left,
and invokes the exact approved `CentralPackedGuard.guardCheck` (via `guardCheckFast`). -/
def windowGuard (gt : GuardTable) (xi R B : ℕ) (s : WState) : Bool :=
  let W := gt.W
  let L := s.p % (radix - 1)
  let E := s.u - L
  let A := B * L / 2^60
  s.ok && decide (2 ≤ W ∧ W ≤ 10000 ∧ 1 ≤ s.off ∧ s.off ≤ xi ∧ xi ≤ s.off + W - 2 ∧
    R ≤ 10^9 ∧ B * R ≤ 2^60 ∧ s.p >>> (161 * (W - 1)) = 0 ∧
    L ≤ s.u ∧ s.u ≤ CentralPackedDigits.scale ∧ A ≤ CentralPackedDigits.scale ∧
    2 * E + R ≤ CentralPackedDigits.scale) &&
    guardCheckFast gt (s.p <<< 161) (xi - (s.off - 1)) R A (2 * E + R)

noncomputable section

private lemma floor_div_pow60 (B L : ℕ) :
    ((B * L / 2^60 : ℕ) : ℝ) ≤ ((B : ℝ) / (2 : ℝ)^60) * (L : ℝ) := by
  have hN : B * L / 2^60 * 2^60 ≤ B * L := Nat.div_mul_le_self (B * L) (2^60)
  have hR : ((B * L / 2^60 : ℕ) : ℝ) * (2 : ℝ)^60 ≤ (B : ℝ) * (L : ℝ) := by exact_mod_cast hN
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^60)).mpr hR

private lemma digit_zero_of_shiftRight_eq_zero (x n k : ℕ)
    (h : x >>> (161 * n) = 0) (hk : n ≤ k) :
    digit 161 x k = 0 := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul] at h
  have hlt : x < (2^161)^n := by
    by_contra hge
    have hpos : 0 < x / (2^161)^n := Nat.div_pos (Nat.le_of_not_lt hge) (by positivity)
    omega
  have hpow : (2^161 : ℕ)^n ≤ (2^161)^k := Nat.pow_le_pow_right (by positivity) hk
  unfold digit
  rw [Nat.div_eq_of_lt (hlt.trans_le hpow), Nat.zero_mod]

private lemma zcoeff_mul_X_pow (P : ℤ[X]) (d : ℕ) (j : ℤ) :
    zcoeff (P * X^d) j = zcoeff P (j - (d : ℤ)) := by
  unfold zcoeff
  by_cases hj : 0 ≤ j
  · rw [ite_eq_left hj, Polynomial.coeff_mul_X_pow']
    by_cases hd : d ≤ j.toNat
    · have hsub : 0 ≤ j - (d : ℤ) := by omega
      rw [ite_eq_left hd, ite_eq_left hsub]
      congr 1
      omega
    · have hsub : ¬ 0 ≤ j - (d : ℤ) := by omega
      rw [ite_eq_right hd, ite_eq_right hsub]
  · have hsub : ¬ 0 ≤ j - (d : ℤ) := by omega
    rw [ite_eq_right hj, ite_eq_right hsub]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem windowGuard_sound (W xi R B : ℕ) (s : WState) (P : ℝ[X])
    (hrep : s.Rep P)
    (hc : windowGuard (mkGuardTable W) xi R B s = true) (j : ℤ) :
    P.eval 1 * ((B : ℝ) / 2^60) * ((R : ℝ) - ((j : ℝ) - (xi : ℝ))^2) ≤
      second (coeffZ P) j := by
  let L := s.p % (radix - 1)
  let E := s.u - L
  let A := B * L / 2^60
  let p' := s.p <<< 161
  let off' := s.off - 1
  let xi' := xi - off'
  unfold windowGuard at hc
  dsimp only [mkGuardTable] at hc
  obtain ⟨hleft, hguardFast⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨_, hmeta⟩ := Bool.and_eq_true_iff.mp hleft
  obtain ⟨hW2, hWmax, hoff1, hxiLo, hxiHi, hR, hBR, hshr, hLu, hu, hA, hE⟩ :=
    (of_decide_eq_true hmeta :
      2 ≤ W ∧ W ≤ 10000 ∧ 1 ≤ s.off ∧ s.off ≤ xi ∧ xi ≤ s.off + W - 2 ∧
      R ≤ 10^9 ∧ B * R ≤ 2^60 ∧ s.p >>> (161 * (W - 1)) = 0 ∧
      L ≤ s.u ∧ s.u ≤ CentralPackedDigits.scale ∧ A ≤ CentralPackedDigits.scale ∧
      2 * E + R ≤ CentralPackedDigits.scale)
  have hguard : CentralPackedGuard.guardCheck p' W xi' R A (2 * E + R) = true := by
    have heq := guardCheckFast_eq W p' xi' R A (2 * E + R)
    exact heq.symm.trans hguardFast
  have hQ'_eq : decode 161 p' = decode 161 s.p * X^1 :=
    decode_sh s.p 1
  -- Use the proved shift identities without unfolding the packed integer.
  clear_value p'
  let Q' := decode 161 p'
  let Q := decode 161 s.p * X^s.off
  have hQ'mass : Q'.eval 1 ≤ (s.u : ℤ) := by
    dsimp [Q']
    rw [hQ'_eq, Polynomial.eval_mul, pow_one, Polynomial.eval_X, mul_one]
    exact hrep.mass_le
  have huZ : (s.u : ℤ) ≤ (CentralPackedDigits.scale : ℤ) := by exact_mod_cast hu
  have hQ'nonneg (k : ℕ) : 0 ≤ Q'.coeff k :=
    decode_nonneg 161 p' k (by decide)
  have hQ'coeff (k : ℕ) : Q'.coeff k ≤ (CentralPackedDigits.scale : ℤ) := by
    have hcoeff : Q'.coeff k ≤ Q'.eval 1 := coeff_le_eval_one Q' hQ'nonneg k
    exact hcoeff.trans (hQ'mass.trans huZ)
  have hQ'hi (k : ℕ) (hk : W ≤ k) : Q'.coeff k = 0 := by
    dsimp [Q']
    rw [hQ'_eq, Polynomial.coeff_mul_X_pow', ite_eq_left (by omega : 1 ≤ k),
      decode_coeff 161 s.p (k - 1) (by decide),
      digit_zero_of_shiftRight_eq_zero s.p (W - 1) (k - 1) hshr (by omega)]
    rfl
  have hsuppQ' (k : ℕ) (hk : W < k) : Q'.coeff k = 0 := hQ'hi k hk.le
  have hxi'le : xi' ≤ W := by dsimp [xi', off']; omega
  have hQ_eq : Q = Q' * X^off' := by
    dsimp [Q, Q']
    rw [hQ'_eq, mul_assoc, ← pow_add, show 1 + off' = s.off by dsimp [off']; omega]
  have hzQ (t : ℤ) : zcoeff Q t = zcoeff Q' (t - (off' : ℤ)) := by
    rw [hQ_eq, zcoeff_mul_X_pow]
  have hz_out (t : ℤ) (ht : t < (s.off : ℤ) ∨ (s.off + W - 2 : ℤ) < t) : zcoeff Q t = 0 := by
    rw [hzQ]
    rcases ht with hlt | hgt
    · by_cases h0 : t - (off' : ℤ) < 0
      · rw [zcoeff, ite_eq_right (not_le_of_gt h0)]
      · have he0 : t - (off' : ℤ) = 0 := by dsimp [off'] at h0 ⊢; omega
        rw [he0]
        simp only [zcoeff, le_refl, ↓reduceIte, Int.toNat_zero, Q', hQ'_eq, pow_one,
          Polynomial.coeff_mul_X_zero]
    · have hnn : 0 ≤ t - (off' : ℤ) := by dsimp [off']; omega
      rw [zcoeff, ite_eq_left hnn]
      exact hQ'hi (t - (off' : ℤ)).toNat (by dsimp [off']; omega)
  have hwin (t : ℤ) (hlo : (s.off : ℤ) - 2 ≤ t) (hhi : t ≤ (s.off + W - 2 : ℤ) + 2) :
      (A : ℤ) * ((R : ℤ) - (t - (xi : ℤ))^2) ≤
        2 * zcoeff Q t - zcoeff Q (t - 1) - zcoeff Q (t + 1) - ((2 * E + R : ℕ) : ℤ) := by
    let i := (t - (off' : ℤ) + 1).toNat
    have hiz : (i : ℤ) = t - (off' : ℤ) + 1 := Int.toNat_of_nonneg (by dsimp [off']; omega)
    have hi : i < W + 3 := by dsimp [off'] at hiz ⊢; omega
    have hgi := guardCheck_sound p' W xi' R A (2 * E + R) hWmax hxi'le hR hA hE
      hQ'coeff hsuppQ' hguard i hi
    have hxi_eq : (i : ℤ) - (xi' : ℤ) - 1 = t - (xi : ℤ) := by
      rw [hiz]; dsimp [xi', off']; omega
    have h1 : (i : ℤ) - 1 = t - (off' : ℤ) := by rw [hiz]; omega
    have h2 : (i : ℤ) - 2 = (t - 1) - (off' : ℤ) := by rw [hiz]; omega
    have h3 : (i : ℤ) = (t + 1) - (off' : ℤ) := by rw [hiz]; omega
    rw [hxi_eq, h1, h2, h3] at hgi
    rw [hzQ t, hzQ (t - 1), hzQ (t + 1)]
    exact hgi
  have hglobal := zero_tail_window (zcoeff Q) (s.off : ℤ) (s.off + W - 2 : ℤ) (xi : ℤ)
    (A : ℤ) (R : ℤ) ((2 * E + R : ℕ) : ℤ)
    (by exact_mod_cast hxiLo) (by omega) (by positivity)
    hz_out hwin j
  have hr : (A : ℝ) * ((R : ℝ) - ((j : ℝ) - (xi : ℝ))^2) + (2 * (E : ℝ) + (R : ℝ)) ≤
      2 * (zcoeff Q j : ℝ) - (zcoeff Q (j - 1) : ℝ) - (zcoeff Q (j + 1) : ℝ) := by
    have h : (A : ℝ) * ((R : ℝ) - ((j : ℝ) - (xi : ℝ))^2) ≤
        2 * (zcoeff Q j : ℝ) - (zcoeff Q (j - 1) : ℝ) - (zcoeff Q (j + 1) : ℝ) -
          (2 * (E : ℝ) + (R : ℝ)) := by exact_mod_cast hglobal
    linarith only [h]
  let QR : ℝ[X] := decodeReal 161 s.p * X^s.off
  have hQR_eq : QR = Q.map (Int.castRingHom ℝ) := by
    dsimp [QR, Q, decodeReal]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  let V := C (S : ℝ) * P - QR
  have hmod : (L : ℤ) = (decode 161 s.p).eval 1 :=
    mass_mod 161 s.p (by decide) ((hrep.mass_le.trans huZ).trans_lt (by norm_num [CentralPackedDigits.scale]))
  have hmodR : QR.eval 1 = (L : ℝ) := by
    dsimp [QR]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
      decodeReal_eval_one, ← hmod]
    norm_cast
  have hV (k : ℕ) : 0 ≤ V.coeff k := by
    change 0 ≤ (C (S : ℝ) * P - QR).coeff k
    rw [coeff_sub, coeff_C_mul]
    exact sub_nonneg.mpr (hrep.shifted_coeff k)
  have hT : (L : ℝ) ≤ (S : ℝ) * P.eval 1 := by
    have h := real_eval_one_mono QR (C (S : ℝ) * P)
      (fun k => by rw [coeff_C_mul]; exact hrep.shifted_coeff k)
    rwa [hmodR, eval_mul, eval_C] at h
  have hEreal : (E : ℝ) = (s.u : ℝ) - (L : ℝ) := by
    dsimp [E]
    rw [Nat.cast_sub hLu]
  have hVmass : V.eval 1 ≤ (E : ℝ) := by
    change (C (S : ℝ) * P - QR).eval 1 ≤ (E : ℝ)
    rw [eval_sub, eval_mul, eval_C, hmodR, hEreal]
    exact sub_le_sub_right hrep.2 _
  have hVcoeff (i : ℤ) : coeffZ V i = (S : ℝ) * coeffZ P i - (zcoeff Q i : ℝ) := by
    by_cases hi : 0 ≤ i
    · simp [V, coeffZ, zcoeff, hi, hQR_eq, coeff_map]
    · simp [coeffZ, zcoeff, hi]
  have hpair := (CentralPackedEnvelope.pair_mass V hV (j - 1) (j + 1) (by omega)).trans hVmass
  rw [hVcoeff, hVcoeff] at hpair
  have hcenter : 0 ≤ coeffZ V j := by
    by_cases h : 0 ≤ j
    · simpa [coeffZ, h] using hV j.toNat
    · simp [coeffZ, h]
  rw [hVcoeff] at hcenter
  let c : ℝ := (B : ℝ) / 2^60
  let q : ℝ := (R : ℝ) - ((j : ℝ) - (xi : ℝ))^2
  have hc0 : 0 ≤ c := by positivity
  have hq : q ≤ (R : ℝ) := sub_le_self _ (sq_nonneg _)
  have hcR : c * (R : ℝ) ≤ 1 := by
    have hb : (B : ℝ) * (R : ℝ) ≤ (2 : ℝ)^60 := by exact_mod_cast hBR
    dsimp [c]
    norm_num at hb ⊢
    linarith only [hb]
  have hq1 : c * q ≤ 1 := (mul_le_mul_of_nonneg_left hq hc0).trans hcR
  have hmass : c * q * ((S : ℝ) * P.eval 1 - (L : ℝ)) ≤ (E : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hq1 (sub_nonneg.mpr hT)
    rw [one_mul] at hh
    exact hh.trans (by rw [hEreal]; linarith only [hrep.2])
  have hfloor : (A : ℝ) ≤ c * (L : ℝ) := floor_div_pow60 B L
  have hfloor' : c * (L : ℝ) ≤ (A : ℝ) + 1 := by
    have h0 := Nat.mod_add_div (B * L) (2^60)
    have h1 := Nat.mod_lt (B * L) (by decide : 0 < 2^60)
    have hN : B * L ≤ (A + 1) * 2^60 := by
      dsimp [A]
      norm_num at h0 h1 ⊢
      omega
    have hR' : (B : ℝ) * (L : ℝ) ≤ ((A : ℝ) + 1) * 2^60 := by exact_mod_cast hN
    dsimp [c]
    norm_num at hR' ⊢
    linarith only [hR']
  have hround : (c * (L : ℝ) - (A : ℝ)) * q ≤ (R : ℝ) := by
    calc
      _ ≤ (c * (L : ℝ) - (A : ℝ)) * (R : ℝ) :=
        mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hfloor)
      _ ≤ 1 * (R : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hfloor']) (by positivity)
      _ = _ := one_mul _
  have hS : 0 < (S : ℝ) := by norm_num [S]
  apply (mul_le_mul_iff_of_pos_left hS).mp
  change (S : ℝ) * (P.eval 1 * c * q) ≤ (S : ℝ) * second (coeffZ P) j
  change (A : ℝ) * q + (2 * (E : ℝ) + (R : ℝ)) ≤
      2 * (zcoeff Q j : ℝ) - (zcoeff Q (j - 1) : ℝ) - (zcoeff Q (j + 1) : ℝ) at hr
  unfold second
  nlinarith only [hr, hpair, hcenter, hmass, hround]

end

#print axioms guardCheckFast_eq
#print axioms windowGuard_sound

end Swarm.BBFM7.CentralWindowedGuard
