import Swarm.Contributions.BBFM7CentralPackedEnvelope
import Swarm.Contributions.BBFM7CentralFusedReference

/-!
A checked abstract interpreter for fixed-point polynomials whose total
mass need not be one. The entry stores only a lower packed polynomial and
an upper scalar mass. Each carry bound is checked on the two scalar
upper masses, not on a supplied coefficient array. In particular, the
same lemmas apply to the reference-scaled algorithms of #373 and to the
fused even-reference recurrence.
-/

open Polynomial Finset
open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPackedDigits
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss

namespace Swarm.BBFM7.CentralBoundedPacked

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

structure Entry where
  packed : ℕ
  upper : ℕ

/-- All upper masses and coefficients are expressed in units of 2^-p. -/
structure Valid (w p : ℕ) (e : Entry) (P : ℝ[X]) : Prop where
  lower : ∀ k, (digit w e.packed k : ℝ) ≤ ((2^p : ℕ) : ℝ)*P.coeff k
  upper : ((2^p : ℕ) : ℝ)*P.eval 1 ≤ (e.upper : ℝ)

lemma Valid.nonneg {w p : ℕ} {e : Entry} {P : ℝ[X]}
    (h : Valid w p e P) (k : ℕ) : 0 ≤ P.coeff k := by
  have hd : 0 ≤ (digit w e.packed k : ℝ) := by positivity
  by_contra! hneg
  have hs := mul_neg_of_pos_of_neg
    (show 0 < ((2^p : ℕ) : ℝ) by positivity) hneg
  linarith [h.lower k]

lemma Valid.eval_nonneg {w p : ℕ} {e : Entry} {P : ℝ[X]}
    (h : Valid w p e P) : 0 ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  exact Finset.sum_nonneg (fun k _ => h.nonneg k)

lemma Valid.lower_mass {w p : ℕ} {e : Entry} {P : ℝ[X]}
    (h : Valid w p e P) (hw : 0 < w) :
    (decodeReal w e.packed).eval 1 ≤ ((2^p : ℕ) : ℝ)*P.eval 1 := by
  have hh := real_eval_one_mono (decodeReal w e.packed)
    (C (((2^p : ℕ) : ℝ))*P) (fun k => by
      rw [decodeReal_coeff _ _ _ hw, Polynomial.coeff_C_mul]
      exact h.lower k)
  rw [Polynomial.eval_mul, Polynomial.eval_C] at hh
  exact hh

lemma Valid.mass_int {w p : ℕ} {e : Entry} {P : ℝ[X]}
    (h : Valid w p e P) (hw : 0 < w) :
    (decode w e.packed).eval 1 ≤ (e.upper : ℤ) := by
  have hh := (h.lower_mass hw).trans h.upper
  rw [decodeReal_eval_one] at hh
  exact_mod_cast hh

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

theorem ceil_spec (a b : ℕ) (hb : 0 < b) : a ≤ b*ceilDiv a b := by
  have hm := Nat.mod_lt (a+b-1) hb
  have he := Nat.mod_add_div (a+b-1) b
  unfold ceilDiv
  omega

def addEntry (a b : Entry) : Entry :=
  ⟨a.packed+b.packed, a.upper+b.upper⟩

def mulEntry (w p N : ℕ) (a b : Entry) : Entry :=
  ⟨floorPacked w p N (a.packed*b.packed), ceilDiv (a.upper*b.upper) (2^p)⟩

/-- The inexpensive scalar test suffices to establish exact addition. -/
theorem valid_add (w p : ℕ) (a b : Entry) (P Q : ℝ[X])
    (hw : 0 < w) (ha : Valid w p a P) (hb : Valid w p b Q)
    (hc : a.upper+b.upper < 2^w) :
    Valid w p (addEntry a b) (P+Q) := by
  have hm : (decode w a.packed).eval 1+(decode w b.packed).eval 1 <
      ((2^w : ℕ) : ℤ) :=
    (add_le_add (ha.mass_int hw) (hb.mass_int hw)).trans_lt
      (by exact_mod_cast hc)
  have he := decode_add w a.packed b.packed hw hm
  constructor
  · intro k
    have hh := congrArg (fun R : ℤ[X] => (R.map (Int.castRingHom ℝ)).coeff k) he
    have hd : (digit w (a.packed+b.packed) k : ℝ) =
        (digit w a.packed k : ℝ)+(digit w b.packed k : ℝ) := by
      simpa [Polynomial.map_add, Polynomial.coeff_add, Polynomial.coeff_map,
        decode_coeff _ _ _ hw] using hh
    change (digit w (a.packed+b.packed) k : ℝ) ≤ _
    rw [hd, Polynomial.coeff_add, mul_add]
    exact add_le_add (ha.lower k) (hb.lower k)
  · change ((2^p : ℕ) : ℝ)*(P+Q).eval 1 ≤ ((a.upper+b.upper : ℕ) : ℝ)
    rw [Polynomial.eval_add, mul_add, Nat.cast_add]
    exact add_le_add ha.upper hb.upper

/-- Carry-free multiplication with directed coefficient floors AND directed
total-mass ceilings. No probability normalization is required. -/
theorem valid_mul (w p N : ℕ) (a b : Entry) (P Q : ℝ[X])
    (hw : 0 < w) (hp : p ≤ w) (ha : Valid w p a P) (hb : Valid w p b Q)
    (hc : a.upper*b.upper < 2^w) :
    Valid w p (mulEntry w p N a b) (P*Q) := by
  have hs : 0 < ((2^p : ℕ) : ℝ) := by positivity
  have hm : (decode w a.packed).eval 1*(decode w b.packed).eval 1 <
      ((2^w : ℕ) : ℤ) := by
    have hn := eval_one_nonneg (decode w b.packed)
      (fun k => decode_nonneg _ _ k hw)
    exact (mul_le_mul (ha.mass_int hw) (hb.mass_int hw) hn
      (show 0 ≤ (a.upper : ℤ) by positivity)).trans_lt (by exact_mod_cast hc)
  constructor
  · intro k
    change (digit w (floorPacked w p N (a.packed*b.packed)) k : ℝ) ≤ _
    by_cases hk : k < N
    · have hd : (digit w (a.packed*b.packed) k : ℝ) =
          (decodeReal w a.packed*decodeReal w b.packed).coeff k := by
        have hh := congrArg (fun R : ℤ[X] => (R.map (Int.castRingHom ℝ)).coeff k)
          (decode_mul w a.packed b.packed hw hm)
        simpa [decodeReal, Polynomial.map_mul, decode_coeff _ _ _ hw] using hh
      have hconv : (decodeReal w a.packed*decodeReal w b.packed).coeff k ≤
          (((2^p : ℕ) : ℝ))^2*(P*Q).coeff k := by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [decodeReal_coeff _ _ _ hw, decodeReal_coeff _ _ _ hw]
        calc
          _ ≤ (((2^p : ℕ) : ℝ)*P.coeff i.1)*(((2^p : ℕ) : ℝ)*Q.coeff i.2) :=
            mul_le_mul (ha.lower i.1) (hb.lower i.2) (by positivity)
              (mul_nonneg hs.le (ha.nonneg i.1))
          _ = _ := by ring
      have hf : ((digit w (a.packed*b.packed) k / 2^p : ℕ) : ℝ)*
          ((2^p : ℕ) : ℝ) ≤ (digit w (a.packed*b.packed) k : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (digit w (a.packed*b.packed) k) (2^p)
      rw [floorPacked_digit _ _ _ _ _ hw hp hk]
      apply (mul_le_mul_iff_of_pos_right hs).mp
      calc
        _ ≤ (digit w (a.packed*b.packed) k : ℝ) := hf
        _ ≤ (((2^p : ℕ) : ℝ))^2*(P*Q).coeff k := by rw [hd]; exact hconv
        _ = _ := by ring
    · rw [floorPacked_out _ _ _ _ _ hw (by omega)]
      have hn : 0 ≤ (P*Q).coeff k := by
        rw [Polynomial.coeff_mul]
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (ha.nonneg i.1) (hb.nonneg i.2))
      simpa using mul_nonneg hs.le hn
  · change ((2^p : ℕ) : ℝ)*(P*Q).eval 1 ≤
      (ceilDiv (a.upper*b.upper) (2^p) : ℝ)
    rw [Polynomial.eval_mul]
    have hm' := mul_le_mul ha.upper hb.upper
      (mul_nonneg hs.le hb.eval_nonneg) (show 0 ≤ (a.upper : ℝ) by positivity)
    have hceil : (a.upper : ℝ)*(b.upper : ℝ) ≤
        ((2^p : ℕ) : ℝ)*(ceilDiv (a.upper*b.upper) (2^p) : ℝ) := by
      exact_mod_cast ceil_spec (a.upper*b.upper) (2^p) (Nat.two_pow_pos p)
    apply (mul_le_mul_iff_of_pos_left hs).mp
    calc
      _ = (((2^p : ℕ) : ℝ)*P.eval 1)*(((2^p : ℕ) : ℝ)*Q.eval 1) := by ring
      _ ≤ (a.upper : ℝ)*(b.upper : ℝ) := hm'
      _ ≤ _ := hceil

/-- Checked arithmetic can fail, but any successful result has a semantic
lower polynomial and upper mass, with no external arithmetic oracle. -/
def addChecked (w : ℕ) (a b : Entry) : Option Entry :=
  if a.upper+b.upper < 2^w then some (addEntry a b) else none

def mulChecked (w p N : ℕ) (a b : Entry) : Option Entry :=
  if a.upper*b.upper < 2^w then some (mulEntry w p N a b) else none

theorem addChecked_sound (w p : ℕ) (a b e : Entry) (P Q : ℝ[X])
    (hw : 0 < w) (ha : Valid w p a P) (hb : Valid w p b Q)
    (h : addChecked w a b = some e) : Valid w p e (P+Q) := by
  unfold addChecked at h
  split_ifs at h with hc
  · have he := Option.some.inj h
    subst e
    exact valid_add w p a b P Q hw ha hb hc

theorem mulChecked_sound (w p N : ℕ) (a b e : Entry) (P Q : ℝ[X])
    (hw : 0 < w) (hp : p ≤ w) (ha : Valid w p a P) (hb : Valid w p b Q)
    (h : mulChecked w p N a b = some e) : Valid w p e (P*Q) := by
  unfold mulChecked at h
  split_ifs at h with hc
  · have he := Option.some.inj h
    subst e
    exact valid_mul w p N a b P Q hw hp ha hb hc

def monoEntry (w p n q k : ℕ) : Entry :=
  ⟨(2^p*n/q)*(2^w)^k, ceilDiv (2^p*n) q⟩

/-- Literal rational monomials are rounded using natural division only. -/
theorem valid_mono (w p n q k : ℕ) (hw : 0 < w) (hq : 0 < q)
    (hc : 2^p*n/q < 2^w) :
    Valid w p (monoEntry w p n q k) (monomial k ((n:ℝ)/(q:ℝ))) := by
  let c := 2^p*n/q
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hfloor : (c:ℝ) ≤ ((2^p:ℕ):ℝ)*((n:ℝ)/(q:ℝ)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hqR).mpr
    dsimp [c]
    exact_mod_cast Nat.div_mul_le_self (2^p*n) q
  have hceil : ((2^p:ℕ):ℝ)*((n:ℝ)/(q:ℝ)) ≤ (ceilDiv (2^p*n) q:ℝ) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hqR).mpr
    have hh := ceil_spec (2^p*n) q hq
    rw [Nat.mul_comm q] at hh
    exact_mod_cast hh
  have hdecode : decode w (c*(2^w)^k) = monomial k (c:ℤ) := by
    apply decode_eq_of_eval w _ hw
    · intro i
      by_cases h : i=k
      · subst i
        simp [Polynomial.coeff_monomial]
      · have h' : k ≠ i := fun hk => h hk.symm
        simp [Polynomial.coeff_monomial,h']
    · intro i
      have hc' : (c:ℤ) < ((2^w:ℕ):ℤ) := by exact_mod_cast hc
      by_cases h : i=k
      · subst i
        simpa [Polynomial.coeff_monomial,Nat.cast_pow] using hc'
      · have h' : k ≠ i := fun hk => h hk.symm
        simp only [Polynomial.coeff_monomial,h',ite_false]
        positivity
    · simp [Polynomial.eval_monomial]
  constructor
  · intro i
    change (digit w (c*(2^w)^k) i:ℝ) ≤ _
    have hd := congrArg (fun P : ℤ[X] => P.coeff i) hdecode
    rw [decode_coeff _ _ _ hw] at hd
    by_cases h : i=k
    · subst i
      simp [Polynomial.coeff_monomial] at hd ⊢
      have hh : digit w (c*(2^w)^k) k = c := by exact_mod_cast hd
      rw [hh]
      simpa [Nat.cast_pow] using hfloor
    · have h' : k ≠ i := fun hk => h hk.symm
      have hh : digit w (c*(2^w)^k) i = 0 := by
        simp [Polynomial.coeff_monomial,h'] at hd
        exact_mod_cast hd
      simp [hh,Polynomial.coeff_monomial,h']
  · change ((2^p:ℕ):ℝ)*(monomial k ((n:ℝ)/(q:ℝ))).eval 1 ≤
      (ceilDiv (2^p*n) q:ℝ)
    simpa [Polynomial.eval_monomial, Nat.cast_pow] using hceil

def packMass (w x : ℕ) : ℕ := x%(2^w-1)

theorem valid_packMass (w p : ℕ) (e : Entry) (P : ℝ[X])
    (hw : 0 < w) (h : Valid w p e P) (hc : e.upper < 2^w-1) :
    (packMass w e.packed : ℝ) = (decodeReal w e.packed).eval 1 := by
  have hm : (decode w e.packed).eval 1 < ((2^w-1:ℕ):ℤ) :=
    (h.mass_int hw).trans_lt (by exact_mod_cast hc)
  rw [decodeReal_eval_one]
  unfold packMass
  exact congrArg (fun z : ℤ => (z : ℝ)) (mass_mod w e.packed hw hm)

lemma coeffZ_sub' (P Q : ℝ[X]) (j : ℤ) :
    coeffZ (P-Q) j = coeffZ P j-coeffZ Q j := by
  by_cases hj : 0 ≤ j <;> simp [coeffZ,hj,Polynomial.coeff_sub]

/-- A single deficit pays both neighbors, even when the total scaled
source mass is greater than one. All signs of the quadratic envelope are
handled by the same extra R*deficit payment. -/
theorem valid_envelope (w p : ℕ) (e : Entry) (P : ℝ[X])
    (hw : 0 < w) (h : Valid w p e P) (B R xi : ℝ)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (j : ℤ)
    (hc : let L := decodeReal w e.packed
      let E := (e.upper:ℝ)-L.eval 1
      L.eval 1*B*(R-((j:ℝ)-xi)^2)+E*B*R ≤ second (coeffZ L) j-E) :
    P.eval 1*B*(R-((j:ℝ)-xi)^2) ≤ second (coeffZ P) j := by
  let S : ℝ := ((2^p:ℕ):ℝ)
  let L := decodeReal w e.packed
  let E : ℝ := (e.upper:ℝ)-L.eval 1
  let F := C S*P-L
  have hS : 0 < S := by dsimp [S]; positivity
  have hlow : L.eval 1 ≤ S*P.eval 1 := h.lower_mass hw
  have hup : S*P.eval 1 ≤ (e.upper:ℝ) := h.upper
  have hF (k : ℕ) : 0 ≤ F.coeff k := by
    dsimp [F,L,S]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, decodeReal_coeff _ _ _ hw]
    exact sub_nonneg.mpr (h.lower k)
  have hmass : F.eval 1 = S*P.eval 1-L.eval 1 := by simp [F,Polynomial.eval_mul]
  have hpair := Swarm.BBFM7.CentralPackedEnvelope.pair_mass F hF
    (j-1) (j+1) (by omega)
  rw [hmass] at hpair
  have heq (i : ℤ) : coeffZ F i = S*coeffZ P i-coeffZ L i := by
    rw [show F=C S*P-L by rfl,coeffZ_sub',coeffZ_C_mul]
  rw [heq,heq] at hpair
  have hcenter : coeffZ L j ≤ S*coeffZ P j := by
    by_cases hj : 0 ≤ j
    · simpa [coeffZ,hj,L,S,decodeReal_coeff _ _ _ hw] using h.lower j.toNat
    · simp [coeffZ,hj]
  have hdef : second (coeffZ L) j-E ≤ S*second (coeffZ P) j := by
    unfold second E
    linarith [hpair,hup,hcenter]
  have hq : (S*P.eval 1-L.eval 1)*(R-((j:ℝ)-xi)^2) ≤ E*R := by
    calc
      _ ≤ (S*P.eval 1-L.eval 1)*R :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sub_nonneg.mpr hlow)
      _ ≤ E*R := mul_le_mul_of_nonneg_right (sub_le_sub_right hup _) hR
  have hq' := mul_le_mul_of_nonneg_left hq hB
  change L.eval 1*B*(R-((j:ℝ)-xi)^2)+E*B*R ≤ second (coeffZ L) j-E at hc
  apply (mul_le_mul_iff_of_pos_left hS).mp
  calc
    _ ≤ L.eval 1*B*(R-((j:ℝ)-xi)^2)+E*B*R := by nlinarith only [hq']
    _ ≤ second (coeffZ L) j-E := hc
    _ ≤ _ := hdef

#print axioms valid_mul
#print axioms valid_mono
#print axioms valid_packMass
#print axioms valid_envelope

end Swarm.BBFM7.CentralBoundedPacked
