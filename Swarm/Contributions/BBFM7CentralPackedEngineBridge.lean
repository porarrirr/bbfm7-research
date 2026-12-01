import Swarm.Contributions.BBFM7CentralPackedEngine
import Swarm.Contributions.BBFM7CentralPackedEnvelope

/-!
The actual #372 engine and #375 semantic checker are independently
implemented. This module connects them; no assertion about their
agreement is accepted as an external premise.

In particular the natural-number guard subtractions are transported
only after their explicit non-underflow checks. The moment fuel is
proved adequate, and the two exterior radius conditions required by
the semantic checker follow from the first/last tested guard digits.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open scoped BigOperators

namespace Swarm.BBFM7.CentralPackedEngineBridge

open Swarm.BBFM7.CentralPackedEngine
open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPackedDigits (Lower decode decode_coeff decode_nonneg coeff_le_eval_one)
open Swarm.BBFM7.CentralPackedGuard (mom0 mom1 mom2 fastMoments_eq guardValue guardCheck zcoeff guardCheck_sound)
open Swarm.BBFM7.CentralPackedEnvelope (normalizedPoly normalized_mass sourceGuardCheck sourceGuardCheck_sound actual_prefix_henv)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

local notation "b" => CentralPackedEngine.radix
local notation "S" => CentralPackedEngine.scale
local notation "G" => CentralPackedEngine.guard

lemma shift_cast (x i : ℕ) :
    ((CentralPackedEngine.shift x i : ℕ) : ℤ) = (x : ℤ)*(b : ℤ)^i := by
  simp only [CentralPackedEngine.shift, Nat.shiftLeft_eq, CentralPackedEngine.radix,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

lemma guard_value_algebra (ge e bb p a r xi g h t : ℤ) :
    (ge-e)*g-(bb-1)^2*p-
      a*(r*g-(t-2*(xi+1)*h+(xi+1)^2*g)) =
    ge*g+a*((t+(xi+1)*(xi+1)*g)-2*(xi+1)*h)-
      ((bb-1)^2*p+(e+a*r)*g) := by
  ring

lemma mom_double (r : ℤ) (k : ℕ) :
    mom0 r (2*k) = mom0 r k+r^k*mom0 r k ∧
    mom1 r (2*k) = mom1 r k+r^k*(mom1 r k+(k : ℤ)*mom0 r k) ∧
    mom2 r (2*k) = mom2 r k+r^k*(mom2 r k+2*(k : ℤ)*mom1 r k+
      (k : ℤ)^2*mom0 r k) := by
  rw [show 2*k=k+k by omega]
  unfold mom0 mom1 mom2
  constructor
  · rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  constructor
  · rw [Finset.sum_range_add]
    congr 1
    calc
      _ = ∑ i ∈ Finset.range k, r^k*((i : ℤ)*r^i+(k : ℤ)*r^i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add, Nat.cast_add]
        ring
      _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  · rw [Finset.sum_range_add]
    congr 1
    calc
      _ = ∑ i ∈ Finset.range k, r^k*((i : ℤ)^2*r^i+
          (2*(k : ℤ))*((i : ℤ)*r^i)+(k : ℤ)^2*r^i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add, Nat.cast_add]
        ring
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, Finset.mul_sum]

lemma mom_succ (r : ℤ) (k : ℕ) :
    mom0 r (k+1) = mom0 r k+r^k ∧
    mom1 r (k+1) = mom1 r k+(k : ℤ)*r^k ∧
    mom2 r (k+1) = mom2 r k+(k : ℤ)^2*r^k := by
  simp [mom0, mom1, mom2, Finset.sum_range_succ]

/-- The exact moments of the actual doubling implementation, including
its finite fuel boundary. -/
theorem moments_correct (f N : ℕ) (hf : N < 2^f) :
    let m := CentralPackedEngine.moments f N
    (m.g : ℤ) = mom0 (b : ℤ) N ∧
    (m.h : ℤ) = mom1 (b : ℤ) N ∧
    (m.h2 : ℤ) = mom2 (b : ℤ) N := by
  induction f generalizing N with
  | zero =>
    have h : N = 0 := by norm_num at hf; omega
    subst N
    simp [CentralPackedEngine.moments, mom0, mom1, mom2]
  | succ f ih =>
    by_cases hN : N=0
    · subst N
      simp [CentralPackedEngine.moments, mom0, mom1, mom2]
    let k := N/2
    have hk : k < 2^f := by
      dsimp [k]
      rw [pow_succ] at hf
      omega
    let a := CentralPackedEngine.moments f k
    obtain ⟨hg,hh,ht⟩ := ih k hk
    have hg' : (a.g : ℤ) = mom0 (b : ℤ) k := hg
    have hh' : (a.h : ℤ) = mom1 (b : ℤ) k := hh
    have ht' : (a.h2 : ℤ) = mom2 (b : ℤ) k := ht
    obtain ⟨h0,h1,h2⟩ := mom_double (b : ℤ) k
    by_cases hp : N%2=0
    · have he : N=2*k := by dsimp [k]; omega
      change ((CentralPackedEngine.moments (f+1) N).g : ℤ) = _ ∧
        ((CentralPackedEngine.moments (f+1) N).h : ℤ) = _ ∧
        ((CentralPackedEngine.moments (f+1) N).h2 : ℤ) = _
      simp only [CentralPackedEngine.moments, ite_eq_right hN, ite_eq_left hp]
      change ((a.g+CentralPackedEngine.shift a.g k : ℕ) : ℤ) = _ ∧
        ((a.h+CentralPackedEngine.shift (a.h+k*a.g) k : ℕ) : ℤ) = _ ∧
        ((a.h2+CentralPackedEngine.shift (a.h2+2*k*a.h+k*k*a.g) k : ℕ) : ℤ) = _
      push_cast
      rw [shift_cast, shift_cast, shift_cast]
      push_cast
      rw [hg', hh', ht']
      -- Only the right-hand sum lengths are rewritten; k is a local constant.
      rw [show mom0 (b : ℤ) N = mom0 (b : ℤ) (2*k) by rw [← he],
        show mom1 (b : ℤ) N = mom1 (b : ℤ) (2*k) by rw [← he],
        show mom2 (b : ℤ) N = mom2 (b : ℤ) (2*k) by rw [← he], h0,h1,h2]
      exact ⟨by ring, by ring, by ring⟩
    · have he : N=2*k+1 := by dsimp [k]; omega
      change ((CentralPackedEngine.moments (f+1) N).g : ℤ) = _ ∧
        ((CentralPackedEngine.moments (f+1) N).h : ℤ) = _ ∧
        ((CentralPackedEngine.moments (f+1) N).h2 : ℤ) = _
      simp only [CentralPackedEngine.moments, ite_eq_right hN, ite_eq_right hp]
      change ((a.g+CentralPackedEngine.shift a.g k+
        CentralPackedEngine.shift 1 (2*k) : ℕ) : ℤ) = _ ∧
        ((a.h+CentralPackedEngine.shift (a.h+k*a.g) k+
        2*k*CentralPackedEngine.shift 1 (2*k) : ℕ) : ℤ) = _ ∧
        ((a.h2+CentralPackedEngine.shift (a.h2+2*k*a.h+k*k*a.g) k+
        (2*k)*(2*k)*CentralPackedEngine.shift 1 (2*k) : ℕ) : ℤ) = _
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, shift_cast]
      rw [hg', hh', ht']
      obtain ⟨hs0,hs1,hs2⟩ := mom_succ (b : ℤ) (2*k)
      rw [show mom0 (b : ℤ) N = mom0 (b : ℤ) (2*k+1) by rw [← he],
        show mom1 (b : ℤ) N = mom1 (b : ℤ) (2*k+1) by rw [← he],
        show mom2 (b : ℤ) N = mom2 (b : ℤ) (2*k+1) by rw [← he],
        hs0,hs1,hs2,h0,h1,h2]
      push_cast
      exact ⟨by ring, by ring, by ring⟩

lemma moment_guard_mask (f N : ℕ) (hf : N < 2^f) :
    guardMask 161 N = G*(CentralPackedEngine.moments f N).g := by
  let m := CentralPackedEngine.moments f N
  have hg : (m.g : ℤ) = mom0 (b : ℤ) N := (moments_correct f N hf).1
  have h := (CentralPackedGuard.moments_identity (b : ℤ) N).1
  rw [← hg] at h
  have hb : 1 ≤ b := by norm_num [CentralPackedEngine.radix]
  have hp : 1 ≤ b^N := by
    have h : 0 < b^N := pow_pos (by omega) _
    omega
  have hn : (b-1)*m.g = b^N-1 := by
    have he : (((b-1)*m.g : ℕ) : ℤ) = ((b^N-1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hb, Nat.cast_sub hp]
      exact h
    exact_mod_cast he
  unfold guardMask repeatDigits
  change (b^N-1)/(b-1)*G = G*m.g
  rw [← hn, Nat.mul_div_cancel_left _ (by norm_num [CentralPackedEngine.radix])]
  exact Nat.mul_comm _ _

theorem guardValue_cast_core (D p xi R A e : ℕ)
    (m : CentralPackedEngine.Moments)
    (hg : (m.g : ℤ) = mom0 (b : ℤ) (D+3))
    (hh : (m.h : ℤ) = mom1 (b : ℤ) (D+3))
    (ht : (m.h2 : ℤ) = mom2 (b : ℤ) (D+3))
    (h2 : 2*(xi+1)*m.h ≤ m.h2+(xi+1)*(xi+1)*m.g)
    (hsub : (b-1)^2*p+(e+A*R)*m.g ≤
      G*m.g+A*((m.h2+(xi+1)*(xi+1)*m.g)-2*(xi+1)*m.h)) :
    guardValue p D xi R A e =
      (((G*m.g+A*((m.h2+(xi+1)*(xi+1)*m.g)-2*(xi+1)*m.h))-
        ((b-1)^2*p+(e+A*R)*m.g) : ℕ) : ℤ) := by
  unfold guardValue
  dsimp only
  rw [fastMoments_eq _ _ (by norm_num [CentralPackedGuard.radix])]
  change ((G : ℤ)-(e : ℤ))*mom0 (b : ℤ) (D+3)-
    ((b : ℤ)-1)^2*(p : ℤ)-
    (A : ℤ)*((R : ℤ)*mom0 (b : ℤ) (D+3)-
      (mom2 (b : ℤ) (D+3)-2*((xi : ℤ)+1)*mom1 (b : ℤ) (D+3)+
        ((xi : ℤ)+1)^2*mom0 (b : ℤ) (D+3))) = _
  rw [← hg, ← hh, ← ht, Nat.cast_sub hsub]
  push_cast [Nat.cast_sub h2,
    Nat.cast_sub (show 1 ≤ b by norm_num [CentralPackedEngine.radix])]
  exact guard_value_algebra (G : ℤ) (e : ℤ) (b : ℤ) (p : ℤ) (A : ℤ) (R : ℤ)
    (xi : ℤ) (m.g : ℤ) (m.h : ℤ) (m.h2 : ℤ)

/-- The exact natural guard from #372 implies the actual signed guard
of #375. This includes all checked natural subtraction preconditions. -/
theorem engine_guard_implies (D p B R xi f : ℕ)
    (hf : D+3 < 2^f)
    (hc : CentralPackedEngine.packedGuard D p B R xi
      (CentralPackedEngine.moments f (D+3)) = true) :
    xi ≤ D ∧ 0 < B ∧ B ≤ 2^60 ∧ R < 10^9 ∧
      guardCheck p D xi R (B*2^20) (CentralPackedEnvelope.missingMass p) = true := by
  let m := CentralPackedEngine.moments f (D+3)
  let e := S-p%(b-1)
  let c := xi+1
  let A := B*2^20
  let l2 := m.h2+c*c*m.g
  let r2 := 2*c*m.h
  let lhs := G*m.g+A*(l2-r2)
  let rhs := (b-1)^2*p+(e+A*R)*m.g
  have h : (decide (xi ≤ D ∧ 0 < B ∧ B ≤ 2^60 ∧ R < 10^9 ∧
      p%(b-1) ≤ S ∧ r2 ≤ l2 ∧ rhs ≤ lhs) &&
      (((lhs-rhs) &&& (G*m.g)) == (G*m.g))) = true := hc
  obtain ⟨hm,hmask⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hxi,hB,hB',hR,_,h2,hsub⟩ :=
    (of_decide_eq_true hm : xi ≤ D ∧ 0 < B ∧ B ≤ 2^60 ∧ R < 10^9 ∧
      p%(b-1) ≤ S ∧ r2 ≤ l2 ∧ rhs ≤ lhs)
  have hmask' : ((lhs-rhs) &&& (G*m.g)) = G*m.g := by
    simpa only [beq_iff_eq] using hmask
  obtain ⟨hg,hh,ht⟩ := moments_correct f (D+3) hf
  have hv : guardValue p D xi R A e = ((lhs-rhs : ℕ) : ℤ) :=
    guardValue_cast_core D p xi R A e m hg hh ht h2 hsub
  have he : e = CentralPackedEnvelope.missingMass p := rfl
  have hv0 : 0 ≤ guardValue p D xi R A e := by rw [hv]; positivity
  have hvn : (guardValue p D xi R A e).toNat = lhs-rhs := by
    rw [hv]
    exact Int.toNat_natCast (lhs-rhs)
  have hG := moment_guard_mask f (D+3) hf
  refine ⟨hxi,hB,hB',hR,?_⟩
  rw [← he]
  unfold guardCheck
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true hv0, decide_eq_true (by rw [hvn,hG]; exact hmask')⟩

/-- The extra radius checks are logically forced by the exterior guard
digits. Thus the old accepted data need not be regenerated or strengthened. -/
theorem engine_guard_accepts (p D B R xi f : ℕ) (P : ℝ[X])
    (hx : Lower p P) (hm : P.eval 1 = 1)
    (hsupp : ∀ k, D < k → P.coeff k = 0)
    (hD : D ≤ 10000) (hf : D+3 < 2^f)
    (hc : CentralPackedEngine.packedGuard D p B R xi
      (CentralPackedEngine.moments f (D+3)) = true) :
    sourceGuardCheck p D xi R B = true := by
  obtain ⟨hxi,hB,hB',hR,hguard⟩ := engine_guard_implies D p B R xi f hf hc
  let L := decode 161 p
  have hmass : L.eval 1 ≤ (S : ℤ) :=
    CentralPackedDigits.Lower.mass_le hx hm.le
  have hL (k : ℕ) : L.coeff k ≤ (S : ℤ) :=
    (coeff_le_eval_one L (fun i => decode_nonneg 161 p i (by decide)) k).trans hmass
  have hout (k : ℕ) (hk : D < k) : L.coeff k = 0 := by
    have hd := hx k
    rw [hsupp k hk, mul_zero] at hd
    have hz : digit 161 p k = 0 := by
      exact_mod_cast (le_antisymm hd (show 0 ≤ (digit 161 p k : ℝ) by positivity))
    change (decode 161 p).coeff k = 0
    rw [decode_coeff _ _ _ (by decide),hz] <;> rfl
  have hA : B*2^20 ≤ CentralPackedDigits.scale := by
    exact (Nat.mul_le_mul_right (2^20) hB').trans (by norm_num [CentralPackedDigits.scale])
  have he : CentralPackedEnvelope.missingMass p ≤ CentralPackedDigits.scale := Nat.sub_le _ _
  have hleft := guardCheck_sound p D xi R (B*2^20)
    (CentralPackedEnvelope.missingMass p) hD hxi hR.le hA he hL hout hguard 0 (by omega)
  have hright := guardCheck_sound p D xi R (B*2^20)
    (CentralPackedEnvelope.missingMass p) hD hxi hR.le hA he hL hout hguard (D+2) (by omega)
  have hZ (k : ℤ) (hk : (D : ℤ) < k) : zcoeff L k = 0 := by
    rw [zcoeff, ite_eq_left (by omega)]
    exact hout _ (by omega)
  have hnonneg (k : ℤ) : 0 ≤ zcoeff L k := by
    unfold zcoeff
    split_ifs
    · exact decode_nonneg 161 p _ (by decide)
    · exact le_rfl
  have hpos : 0 < ((B*2^20 : ℕ) : ℤ) := by positivity
  have hleft' : ((B*2^20 : ℕ) : ℤ)*((R : ℤ)-((xi : ℤ)+1)^2) ≤ 0 := by
    simp [zcoeff] at hleft
    have hnn := decode_nonneg 161 p 0 (by decide)
    have hE0 : 0 ≤ (CentralPackedEnvelope.missingMass p : ℤ) := by positivity
    have hle0 : -(decode 161 p).coeff 0-
        (CentralPackedEnvelope.missingMass p : ℤ) ≤ 0 := by
      linarith only [hnn,hE0]
    rw [show ((B*2^20 : ℕ) : ℤ) = (B : ℤ)*1048576 by norm_num,
      show ((xi : ℤ)+1)^2 = (-(xi : ℤ)-1)^2 by ring]
    exact hleft.trans hle0
  have hright' : ((B*2^20 : ℕ) : ℤ)*((R : ℤ)-((D : ℤ)+1-(xi : ℤ))^2) ≤ 0 := by
    push_cast at hright
    have h1 : (D : ℤ)+2-1 > D := by omega
    have h2 : (D : ℤ)+2 > D := by omega
    rw [hZ _ h1, hZ _ h2] at hright
    simp only [mul_zero, zero_sub, sub_zero] at hright
    have hnn := hnonneg ((D : ℤ)+2-2)
    have hE0 : 0 ≤ (CentralPackedEnvelope.missingMass p : ℤ) := by positivity
    have hle0 : -zcoeff (decode 161 p) ((D : ℤ)+2-2)-
        (CentralPackedEnvelope.missingMass p : ℤ) ≤ 0 := by
      linarith only [hnn,hE0]
    rw [show ((B*2^20 : ℕ) : ℤ) = (B : ℤ)*1048576 by norm_num,
      show ((D : ℤ)+1-(xi : ℤ))^2 = ((D : ℤ)+2-(xi : ℤ)-1)^2 by ring]
    exact hright.trans hle0
  have hrl : R ≤ (xi+1)^2 := by
    have h : (R : ℤ) ≤ ((xi : ℤ)+1)^2 := by
      by_contra! hh
      exact (not_lt_of_ge hleft') (mul_pos hpos (sub_pos.mpr hh))
    exact_mod_cast h
  have hrr : R ≤ (D+1-xi)^2 := by
    have h : (R : ℤ) ≤ ((D : ℤ)+1-(xi : ℤ))^2 := by
      by_contra! hh
      exact (not_lt_of_ge hright') (mul_pos hpos (sub_pos.mpr hh))
    have h' : ((D+1-xi : ℕ) : ℤ) = (D : ℤ)+1-(xi : ℤ) := by
      rw [Nat.cast_sub (by omega : xi ≤ D+1), Nat.cast_add, Nat.cast_one]
    rw [← h'] at h
    exact_mod_cast h
  have hcheck : sourceGuardCheck p D xi R B = true := by
    unfold sourceGuardCheck
    rw [decide_eq_true (show D ≤ 10000 ∧ xi ≤ D ∧ R ≤ 10^9 ∧ B ≤ 2^60 ∧
      R ≤ (xi+1)^2 ∧ R ≤ (D+1-xi)^2 from ⟨hD,hxi,hR.le,hB',hrl,hrr⟩),hguard] <;> rfl
  exact hcheck

theorem engine_guard_sound (p D B R xi f : ℕ) (P : ℝ[X])
    (hx : Lower p P) (hm : P.eval 1 = 1)
    (hsupp : ∀ k, D < k → P.coeff k = 0)
    (hD : D ≤ 10000) (hf : D+3 < 2^f)
    (hc : CentralPackedEngine.packedGuard D p B R xi
      (CentralPackedEngine.moments f (D+3)) = true) (j : ℤ) :
    (B : ℝ)/2^60*((R : ℝ)-((j : ℝ)-(xi : ℝ))^2) ≤ second (coeffZ P) j :=
  sourceGuardCheck_sound p D xi R B P hx hm hsupp
    (engine_guard_accepts p D B R xi f P hx hm hsupp hD hf hc) j

end Swarm.BBFM7.CentralPackedEngineBridge

#print axioms Swarm.BBFM7.CentralPackedEngineBridge.moments_correct
#print axioms Swarm.BBFM7.CentralPackedEngineBridge.engine_guard_implies
#print axioms Swarm.BBFM7.CentralPackedEngineBridge.engine_guard_sound
