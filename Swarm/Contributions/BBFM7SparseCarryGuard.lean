import Swarm.Contributions.BBFM7SparseCarry

/-!
The old guard is sound for an arbitrary nonnegative finite source
polynomial with the new directed upper mass. In particular there is
no assumption that a normalized layer has mass one.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPackedDigits hiding scale Lower
open Swarm.BBFM7.CentralPackedGuard

namespace Swarm.BBFM7.SparseCarry

noncomputable section

private lemma floor_div_pow60 (B L : ℕ) :
    ((B * L / 2^60 : ℕ) : ℝ) ≤ ((B : ℝ) / (2 : ℝ)^60) * (L : ℝ) := by
  have hN : B * L / 2^60 * 2^60 ≤ B * L := Nat.div_mul_le_self (B * L) (2^60)
  have hR : ((B * L / 2^60 : ℕ) : ℝ) * (2 : ℝ)^60 ≤ (B : ℝ) * (L : ℝ) := by exact_mod_cast hN
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^60)).mpr hR

theorem boundedGuard_sound (D xi R B : ℕ) (s : State) (P : ℝ[X])
    (hrep : s.Rep P) (hsupp : ∀ k, D < k → P.coeff k = 0)
    (hc : boundedGuard D xi R B s = true) (j : ℤ) :
    P.eval 1*((B:ℝ)/2^60)*((R:ℝ)-((j:ℝ)-(xi:ℝ))^2) ≤ second (coeffZ P) j := by
  let L := s.p%(radix-1)
  let E := s.u-L
  let A := B*L/2^60
  have hc' : (s.ok && decide (D ≤ 10000 ∧ xi ≤ D ∧ R ≤ 10^9 ∧ B*R ≤ 2^60 ∧
      R ≤ (xi+1)^2 ∧ R ≤ (D+1-xi)^2 ∧ L ≤ s.u ∧
      s.u ≤ CentralPackedDigits.scale ∧ A ≤ CentralPackedDigits.scale ∧
      2*E+R ≤ CentralPackedDigits.scale) &&
      CentralPackedGuard.guardCheck s.p D xi R A (2*E+R)) = true := hc
  obtain ⟨hleft,hguard⟩ := Bool.and_eq_true_iff.mp hc'
  obtain ⟨_,hmeta⟩ := Bool.and_eq_true_iff.mp hleft
  obtain ⟨hD,hxi,hR,hBR,hRlo,hRhi,hLu,hu,hA,hE⟩ :=
    (of_decide_eq_true hmeta : D ≤ 10000 ∧ xi ≤ D ∧ R ≤ 10^9 ∧ B*R ≤ 2^60 ∧
      R ≤ (xi+1)^2 ∧ R ≤ (D+1-xi)^2 ∧ L ≤ s.u ∧
      s.u ≤ CentralPackedDigits.scale ∧ A ≤ CentralPackedDigits.scale ∧
      2*E+R ≤ CentralPackedDigits.scale)
  let Q := decode 161 s.p
  let V := C (S:ℝ)*P-decodeReal 161 s.p
  have hQmass : Q.eval 1 ≤ (s.u:ℤ) := hrep.mass_le
  have huZ : (s.u:ℤ) ≤ (CentralPackedDigits.scale:ℤ) := by exact_mod_cast hu
  have hQ (k : ℕ) : Q.coeff k ≤ (CentralPackedDigits.scale:ℤ) :=
    (coeff_le_eval_one Q (fun i => decode_nonneg 161 s.p i (by decide)) k).trans
      (hQmass.trans huZ)
  have hsuppQ (k : ℕ) (hk : D < k) : Q.coeff k = 0 := by
    have hd := hrep.1 k
    rw [hsupp k hk, mul_zero] at hd
    have he : digit 161 s.p k = 0 := by
      exact_mod_cast (le_antisymm hd (show 0 ≤ (digit 161 s.p k:ℝ) by positivity))
    change (decode 161 s.p).coeff k = 0
    rw [decode_coeff _ _ _ (by decide), he]
    simp
  have hmod : (L:ℤ) = Q.eval 1 :=
    mass_mod 161 s.p (by decide) ((hQmass.trans huZ).trans_lt (by norm_num [CentralPackedDigits.scale]))
  have hmodR : (decodeReal 161 s.p).eval 1 = (L:ℝ) := by
    rw [decodeReal_eval_one, ← hmod]
    norm_cast
  have hV (k : ℕ) : 0 ≤ V.coeff k := by
    change 0 ≤ (C (S:ℝ)*P-decodeReal 161 s.p).coeff k
    rw [coeff_sub, coeff_C_mul, decodeReal_coeff _ _ _ (by decide)]
    exact sub_nonneg.mpr (hrep.1 k)
  have hT : (L:ℝ) ≤ (S:ℝ)*P.eval 1 := by
    have h := real_eval_one_mono (decodeReal 161 s.p) (C (S:ℝ)*P)
      (fun k => by rw [decodeReal_coeff _ _ _ (by decide), coeff_C_mul]; exact hrep.1 k)
    rwa [hmodR, eval_mul, eval_C] at h
  have hEreal : (E:ℝ) = (s.u:ℝ)-(L:ℝ) := by
    dsimp [E]
    rw [Nat.cast_sub hLu]
  have hVmass : V.eval 1 ≤ (E:ℝ) := by
    change (C (S:ℝ)*P-decodeReal 161 s.p).eval 1 ≤ (E:ℝ)
    rw [eval_sub, eval_mul, eval_C, hmodR, hEreal]
    exact sub_le_sub_right hrep.2 _
  have hVcoeff (i : ℤ) : coeffZ V i =
      (S:ℝ)*coeffZ P i-(zcoeff Q i:ℝ) := by
    by_cases hi : 0 ≤ i
    · simp [V,Q,coeffZ,zcoeff,hi,decodeReal,coeff_map]
    · simp [coeffZ,zcoeff,hi]
  have hS : 0 < (S:ℝ) := by norm_num [S]
  by_cases hj : -1 ≤ j ∧ j ≤ (D:ℤ)+1
  · let i := (j+1).toNat
    have hiz : (i:ℤ) = j+1 := Int.toNat_of_nonneg (by omega)
    have hi : i < D+3 := by omega
    have hgi := guardCheck_sound s.p D xi R A (2*E+R) hD hxi hR hA hE hQ hsuppQ hguard i hi
    rw [hiz, show j+1-(xi:ℤ)-1=j-(xi:ℤ) by omega,
      show j+1-1=j by omega, show j+1-2=j-1 by omega] at hgi
    have hr : (A:ℝ)*((R:ℝ)-((j:ℝ)-(xi:ℝ))^2)+(2*(E:ℝ)+(R:ℝ)) ≤
        2*(zcoeff Q j:ℝ)-(zcoeff Q (j-1):ℝ)-(zcoeff Q (j+1):ℝ) := by
      have h : (A:ℝ)*((R:ℝ)-((j:ℝ)-(xi:ℝ))^2) ≤
          2*(zcoeff Q j:ℝ)-(zcoeff Q (j-1):ℝ)-(zcoeff Q (j+1):ℝ)-
            (2*(E:ℝ)+(R:ℝ)) := by exact_mod_cast hgi
      linarith only [h]
    have hpair := (CentralPackedEnvelope.pair_mass V hV (j-1) (j+1) (by omega)).trans hVmass
    rw [hVcoeff, hVcoeff] at hpair
    have hcenter : 0 ≤ coeffZ V j := by
      by_cases h : 0 ≤ j
      · simpa [coeffZ,h] using hV j.toNat
      · simp [coeffZ,h]
    rw [hVcoeff] at hcenter
    let c : ℝ := (B:ℝ)/2^60
    let q : ℝ := (R:ℝ)-((j:ℝ)-(xi:ℝ))^2
    have hc0 : 0 ≤ c := by positivity
    have hq : q ≤ (R:ℝ) := sub_le_self _ (sq_nonneg _)
    have hcR : c*(R:ℝ) ≤ 1 := by
      have hb : (B:ℝ)*(R:ℝ) ≤ (2:ℝ)^60 := by exact_mod_cast hBR
      dsimp [c]
      norm_num at hb ⊢
      linarith only [hb]
    have hq1 : c*q ≤ 1 := (mul_le_mul_of_nonneg_left hq hc0).trans hcR
    have hmass : c*q*((S:ℝ)*P.eval 1-(L:ℝ)) ≤ (E:ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hq1 (sub_nonneg.mpr hT)
      rw [one_mul] at hh
      exact hh.trans (by rw [hEreal]; linarith only [hrep.2])
    have hfloor : (A:ℝ) ≤ c*(L:ℝ) := floor_div_pow60 B L
    have hfloor' : c*(L:ℝ) ≤ (A:ℝ)+1 := by
      have h0 := Nat.mod_add_div (B*L) (2^60)
      have h1 := Nat.mod_lt (B*L) (by decide : 0 < 2^60)
      have hN : B*L ≤ (A+1)*2^60 := by
        dsimp [A]
        norm_num at h0 h1 ⊢
        omega
      have hR : (B:ℝ)*(L:ℝ) ≤ ((A:ℝ)+1)*2^60 := by exact_mod_cast hN
      dsimp [c]
      norm_num at hR ⊢
      linarith only [hR]
    have hround : (c*(L:ℝ)-(A:ℝ))*q ≤ (R:ℝ) := by
      calc
        _ ≤ (c*(L:ℝ)-(A:ℝ))*(R:ℝ) :=
          mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hfloor)
        _ ≤ 1*(R:ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hfloor']) (by positivity)
        _ = _ := one_mul _
    apply (mul_le_mul_iff_of_pos_left hS).mp
    change (S:ℝ)*(P.eval 1*c*q) ≤ (S:ℝ)*second (coeffZ P) j
    change (A:ℝ)*q+ (2*(E:ℝ)+(R:ℝ)) ≤
        2*(zcoeff Q j:ℝ)-(zcoeff Q (j-1):ℝ)-(zcoeff Q (j+1):ℝ) at hr
    unfold second
    nlinarith only [hr,hpair,hcenter,hmass,hround]
  · have hz (l : ℤ) (hl : l=j ∨ l=j-1 ∨ l=j+1) : coeffZ P l = 0 := by
      by_cases h : 0 ≤ l
      · rw [coeffZ, ite_eq_left h]
        exact hsupp _ (by omega)
      · simp [coeffZ,h]
    unfold second
    rw [hz j (Or.inl rfl), hz (j-1) (Or.inr (Or.inl rfl)),
      hz (j+1) (Or.inr (Or.inr rfl))]
    simp only [mul_zero, sub_zero]
    have hRlor : (R:ℝ) ≤ ((xi:ℝ)+1)^2 := by exact_mod_cast hRlo
    have hRhir : (R:ℝ) ≤ ((D:ℝ)+1-(xi:ℝ))^2 := by
      have he : ((D+1-xi:ℕ):ℝ) = (D:ℝ)+1-(xi:ℝ) := by
        rw [Nat.cast_sub (by omega : xi ≤ D+1)]
        push_cast
        ring
      have h : (R:ℝ) ≤ ((D+1-xi:ℕ):ℝ)^2 := by exact_mod_cast hRhi
      rwa [he] at h
    have hx0 : 0 ≤ (xi:ℝ) := by positivity
    have hxD : (xi:ℝ) ≤ (D:ℝ) := by exact_mod_cast hxi
    have hsq : (R:ℝ) ≤ ((j:ℝ)-(xi:ℝ))^2 := by
      have hside : j < -1 ∨ (D:ℤ)+1 < j := by omega
      rcases hside with h | h
      · have hjr : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        nlinarith only [hRlor, mul_nonneg (show 0 ≤ -1-(j:ℝ) by linarith)
          (show 0 ≤ 2*(xi:ℝ)+1-(j:ℝ) by linarith)]
      · have hjr : (D:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show (D:ℤ)+1 ≤ j by omega)
        nlinarith only [hRhir, mul_nonneg (show 0 ≤ (j:ℝ)-(D:ℝ)-1 by linarith)
          (show 0 ≤ (j:ℝ)+(D:ℝ)+1-2*(xi:ℝ) by linarith)]
    have hP : 0 ≤ P.eval 1 := by
      rw [eval_eq_sum, sum_def]
      simp only [one_pow, mul_one]
      exact Finset.sum_nonneg (fun k _ => hrep.nonneg k)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hP (by positivity)) (sub_nonpos.mpr hsq)

end

#print axioms boundedGuard_sound

end Swarm.BBFM7.SparseCarry
