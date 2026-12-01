import Swarm.Contributions.BBFM7SparseCarry

/-! Rational sparse factors and their literal source interpretation.
No externally supplied coefficient arrays enter these proofs. -/

open Polynomial BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPackedDigits hiding scale Lower
open Swarm.BBFM7.CentralPackedGuard
open Swarm.BBFM7.CommonScaleCarry
open Swarm.BBFM7.SourcePathKernel

namespace Swarm.BBFM7.SparseCarry

noncomputable section

def tri (a c e : ℝ) (w : ℕ) : ℝ[X] := C a+C c*X^w+C e*X^(2*w)

/-- A lower factor has its exact polynomial semantics even when some
of its monomials coincide (the proof does not assume distinct digits). -/
theorem factor_rep (f : Factor) (a c e : ℝ)
    (ha : (f.a:ℝ) ≤ (S:ℝ)*a) (hc : (f.c:ℝ) ≤ (S:ℝ)*c)
    (he : (f.e:ℝ) ≤ (S:ℝ)*e) (ht : a+c+e ≤ 1)
    (hu : (S:ℝ)*(a+c+e) ≤ (f.up:ℝ)) :
    (State.mk f.packed f.up true).Rep (tri a c e f.stride) := by
  let Q : ℤ[X] := C (f.a:ℤ)+C (f.c:ℤ)*X^f.stride+C (f.e:ℤ)*X^(2*f.stride)
  have hQ (k : ℕ) : 0 ≤ Q.coeff k := by
    simp only [Q, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
    split_ifs <;> positivity
  have htot : f.a+f.c+f.e ≤ S := by
    have h1 : (f.a:ℝ)+(f.c:ℝ)+(f.e:ℝ) ≤ (S:ℝ)*(a+c+e) := by
      linarith only [ha,hc,he]
    have h2 := h1.trans (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (S:ℝ)))
    have hh : (f.a:ℝ)+(f.c:ℝ)+(f.e:ℝ) ≤ (S:ℝ) := by simpa using h2
    exact_mod_cast hh
  have hmass : Q.eval 1 = (f.a:ℤ)+(f.c:ℤ)+(f.e:ℤ) := by simp [Q]
  have hbd (k : ℕ) : Q.coeff k < ((2^161:ℕ):ℤ) := by
    apply (coeff_le_eval_one Q hQ k).trans_lt
    rw [hmass]
    exact_mod_cast htot.trans_lt (by norm_num [S] : S < 2^161)
  have hval : Q.eval ((2^161:ℕ):ℤ) = (f.packed:ℤ) := by
    simp [Q, Factor.packed, sh_eq]
  have hdecode := decode_eq_of_eval 161 f.packed (by decide) Q hQ hbd hval
  constructor
  · intro k
    change (digit 161 f.packed k:ℝ) ≤ (S:ℝ)*(tri a c e f.stride).coeff k
    rw [← decodeReal_coeff _ _ _ (by decide), decodeReal, hdecode]
    have hmap : Q.map (Int.castRingHom ℝ) =
        tri (f.a:ℝ) (f.c:ℝ) (f.e:ℝ) f.stride := by
      simp [Q, tri]
    rw [hmap]
    simp only [tri, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
    split_ifs <;> simp_all <;> nlinarith only [ha,hc,he]
  · simpa [tri] using hu

def ratTilt (n q : ℕ) : ℝ := (n:ℝ)/(q:ℝ)

lemma ratTilt_nonneg (n q : ℕ) : 0 ≤ ratTilt n q := by unfold ratTilt; positivity

lemma ratTilt_square (n q : ℕ) : ratTilt (n*n) (q*q) = (ratTilt n q)^2 := by
  simp only [ratTilt, Nat.cast_mul]
  rw [← pow_two (n:ℝ), ← pow_two (q:ℝ), div_pow]

theorem squareFactor_rep (n q w r : ℕ) (hq : 0 < q) :
    let f := squareFactor n q w (decide (r≠0))
    (State.mk f.packed f.up true).Rep ((localFactor r (ratTilt n q)).comp (X^w)) := by
  dsimp only
  let z := ratTilt n q
  let a := ((1+z)^2)⁻¹
  let c := if r=0 then 0 else 2*z*a
  let e := z^2*a
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hnq : 0 < (n:ℝ)+(q:ℝ) := by positivity
  have hz : 0 ≤ z := ratTilt_nonneg _ _
  have hden : 0 < (n+q)^2 := by positivity
  have ha : ((q:ℝ)^2)/((n:ℝ)+(q:ℝ))^2 = a := by
    dsimp [a,z,ratTilt]
    field_simp [hqR.ne', hnq.ne']
    <;> ring
  have he : ((n:ℝ)^2)/((n:ℝ)+(q:ℝ))^2 = e := by
    dsimp [e,a,z,ratTilt]
    field_simp [hqR.ne', hnq.ne']
    <;> ring
  have hmid : (2*(n:ℝ)*(q:ℝ))/((n:ℝ)+(q:ℝ))^2 = 2*z*a := by
    dsimp [a,z,ratTilt]
    field_simp [hqR.ne', hnq.ne']
    <;> ring
  have hshape : (localFactor r z).comp (X^w) = tri a c e w := by
    rw [localFactor_expanded]
    simp [tri, a, c, e, add_comp, mul_comp, C_comp, X_comp, pow_comp,
      ← pow_mul, Nat.mul_comm w 2]
  rw [hshape]
  apply factor_rep
  · change ((S*q^2/(n+q)^2:ℕ):ℝ) ≤ (S:ℝ)*a
    have h := floor_ratio (S*q^2) ((n+q)^2) hden
    push_cast at h
    rw [← ha]
    simpa [mul_div_assoc] using h
  · by_cases hr : r=0
    · simp [squareFactor,hr,c]
    · simp only [squareFactor, hr, ne_eq, not_false_eq_true, decide_true, ite_true,
        c, ite_false]
      have h := floor_ratio (S*(2*n*q)) ((n+q)^2) hden
      push_cast at h
      rw [← hmid]
      simpa [mul_div_assoc, mul_assoc] using h
  · change ((S*n^2/(n+q)^2:ℕ):ℝ) ≤ (S:ℝ)*e
    have h := floor_ratio (S*n^2) ((n+q)^2) hden
    push_cast at h
    rw [← he]
    simpa [mul_div_assoc] using h
  · have h : (localFactor r z).eval 1 ≤ 1 := (localFactor_mass r z hz).2
    have hh := congrArg polyMass hshape
    rw [polyMass_comp_X_pow] at hh
    simp [tri,polyMass] at hh
    linarith only [h,hh]
  · by_cases hr : r=0
    · have h := ceilDiv_cast (S*(q^2+n^2)) ((n+q)^2) hden
      push_cast at h
      simp [squareFactor,hr,c]
      rw [← ha, ← he]
      simpa [mul_div_assoc, add_div, mul_add] using h
    · have h : (localFactor r z).eval 1 ≤ 1 := (localFactor_mass r z hz).2
      have hh := congrArg polyMass hshape
      rw [polyMass_comp_X_pow] at hh
      simp [tri,polyMass] at hh
      simp [squareFactor,hr]
      have htotal : a+c+e ≤ 1 := by linarith only [h,hh]
      exact (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ (S:ℝ))).trans_eq (mul_one _)

def bernPoly (z : ℝ) : ℝ[X] := C ((1+z)⁻¹)*(1+C z*X)

theorem bernFactor_rep (n q w : ℕ) (hq : 0 < q) :
    let f := bernFactor n q w
    (State.mk f.packed f.up true).Rep ((bernPoly (ratTilt n q)).comp (X^w)) := by
  dsimp only
  let a := (q:ℝ)/((n:ℝ)+(q:ℝ))
  let c := (n:ℝ)/((n:ℝ)+(q:ℝ))
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hdenR : 0 < (n:ℝ)+(q:ℝ) := by positivity
  have hden : 0 < n+q := by omega
  have hsum : a+c=1 := by dsimp [a,c]; field_simp [hdenR.ne']; ring
  have ha : ((1+ratTilt n q)⁻¹) = a := by
    dsimp [a,ratTilt]
    field_simp [hqR.ne',hdenR.ne']
    <;> ring
  have hc : a*ratTilt n q = c := by dsimp [a,c,ratTilt]; field_simp [hqR.ne',hdenR.ne']
  have hshape : (bernPoly (ratTilt n q)).comp (X^w) = tri a c 0 w := by
    rw [bernPoly,ha]
    simp only [tri, map_zero, zero_mul, add_zero, mul_comp, C_comp, add_comp,
      one_comp, X_comp]
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, hc]
  rw [hshape]
  apply factor_rep
  · change ((S*q/(n+q):ℕ):ℝ) ≤ (S:ℝ)*a
    have h := floor_ratio (S*q) (n+q) hden
    push_cast at h
    simpa [a,mul_div_assoc] using h
  · change ((S*n/(n+q):ℕ):ℝ) ≤ (S:ℝ)*c
    have h := floor_ratio (S*n) (n+q) hden
    push_cast at h
    simpa [c,mul_div_assoc] using h
  · simp [bernFactor]
  · linarith only [hsum]
  · simp [bernFactor,hsum]

lemma bernPoly_sq (z : ℝ) :
    (bernPoly (z^2)).comp (X^2) =
      C ((1+z^2)⁻¹)*tiltedPoly (1+X^2) z := by
  simp [bernPoly, tiltedPoly_one_add_X_sq, mul_comp, add_comp, C_comp,
    X_comp, mul_pow, ← map_pow]

theorem normJump_even (m : ℕ) (z : ℝ) (hm : m%2=0) :
    normJump m z = (bernPoly (z^2)).comp (X^2) := by
  rw [normJump, jump_even_local m hm, bernPoly_sq]
  simp [map_add, map_pow, mass_X]

theorem normJump_odd (m : ℕ) (z : ℝ) (_hz : 0 ≤ z) (hm : m%2≠0) :
    normJump m z = (bernPoly (z^2)).comp (X^2)*
      (normJump (m/2) (z^2)).comp (X^2) := by
  have hJ := jumpMass_pos (m/2) (z^2) (sq_nonneg z)
  have h1 : 1+z^2 ≠ 0 := by positivity
  rw [normJump, jump_odd_local m hm, bernPoly_sq]
  simp only [map_mul, map_add, map_one, map_pow, mass_X, mass_comp_square,
    tiltedPoly_mul, tiltedPoly_comp_X_sq]
  rw [normJump, mul_comp, C_comp]
  have he : ((1+z^2)*mass (z^2) (jump (m/2)))⁻¹ =
      (1+z^2)⁻¹*(mass (z^2) (jump (m/2)))⁻¹ := by
    field_simp [h1,hJ.ne']
  rw [he,map_mul]
  ring

end

#print axioms squareFactor_rep
#print axioms bernFactor_rep
#print axioms normJump_odd

end Swarm.BBFM7.SparseCarry
