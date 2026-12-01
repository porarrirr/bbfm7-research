import Swarm.Contributions.BBFM7CentralBoundedPacked

/-!
Scaled (not probability-normalized) signed guard. All coefficients of the
offset polynomial are proved to lie in one radix digit using a scalar
budget. The budget is checked, not assumed from a machine computation.
-/

open Polynomial Finset
open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPackedDigits
open Swarm.BBFM7.CentralPackedGuard
open Swarm.BBFM7.CentralBoundedPacked
open Swarm.BBFM7.CentralFusedReference
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open scoped BigOperators

namespace Swarm.BBFM7.CentralBoundedGuard

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

abbrev K : ℕ := 2^60

def deficit (w : ℕ) (e : Entry) : ℕ := e.upper-packMass w e.packed

def budget (w : ℕ) (e : Entry) (D B R : ℕ) : ℕ :=
  K*(2*e.upper+deficit w e)+B*(packMass w e.packed*(R+(D+1)^2)+deficit w e*R)

def GuardMeta (w : ℕ) (e : Entry) (D B R xi : ℕ) : Prop :=
  0 < w ∧ xi ≤ D ∧ R ≤ (xi+1)^2 ∧ R ≤ (D+1-xi)^2 ∧
  e.upper < 2^w-1 ∧ packMass w e.packed ≤ e.upper ∧
  e.packed < (2^w)^(D+1) ∧ budget w e D B R < 2^(w-1)

instance (w : ℕ) (e : Entry) (D B R xi : ℕ) : Decidable (GuardMeta w e D B R xi) := by
  unfold GuardMeta
  infer_instance

/-- A proof-only polynomial; no coefficients of it are enumerated in
guardValue. The constant K is the denominator of the witness curvature. -/
noncomputable def offset (w : ℕ) (e : Entry) (D B R xi : ℕ) : ℤ[X] :=
  let l : ℤ := packMass w e.packed
  let E : ℤ := deficit w e
  rangePoly (D+3) (fun i => ((2^(w-1):ℕ):ℤ)-(K:ℤ)*E-(B:ℤ)*E*(R:ℤ)-
    (B:ℤ)*l*((R:ℤ)-((i:ℤ)-(xi:ℤ)-1)^2)) -
      C (K:ℤ)*((1-X)^2*decode w e.packed)

theorem offset_coeff (w : ℕ) (e : Entry) (D B R xi i : ℕ) (hi : i < D+3) :
    (offset w e D B R xi).coeff i =
      ((2^(w-1):ℕ):ℤ)+(K:ℤ)*(2*zcoeff (decode w e.packed) ((i:ℤ)-1)-
        zcoeff (decode w e.packed) ((i:ℤ)-2)-zcoeff (decode w e.packed) (i:ℤ)-
        (deficit w e:ℤ))-
      (B:ℤ)*((packMass w e.packed:ℤ)*((R:ℤ)-((i:ℤ)-(xi:ℤ)-1)^2)+
        (deficit w e:ℤ)*(R:ℤ)) := by
  unfold offset
  rw [Polynomial.coeff_sub, rangePoly_coeff, ite_eq_left hi, Polynomial.coeff_C_mul]
  have h := congrArg (fun a : ℤ => (K:ℤ)*a)
    (negative_curvature_coeff (decode w e.packed) i)
  linarith only [h]

theorem offset_eval (w : ℕ) (e : Entry) (D B R xi : ℕ) (b : ℤ) :
    (offset w e D B R xi).eval b =
      (((2^(w-1):ℕ):ℤ)-(K:ℤ)*(deficit w e:ℤ)-
        (B:ℤ)*(deficit w e:ℤ)*(R:ℤ))*mom0 b (D+3)-
      (K:ℤ)*(b-1)^2*(decode w e.packed).eval b-
      (B:ℤ)*(packMass w e.packed:ℤ)*
        ((R:ℤ)*mom0 b (D+3)-(mom2 b (D+3)-2*((xi:ℤ)+1)*mom1 b (D+3)+
          ((xi:ℤ)+1)^2*mom0 b (D+3))) := by
  let G : ℤ := ((2^(w-1):ℕ):ℤ)
  let A : ℤ := (B:ℤ)*(packMass w e.packed:ℤ)
  let E : ℤ := deficit w e
  let c : ℤ := (xi:ℤ)+1
  have hs :
      (∑ i ∈ range (D+3),
        (G-(K:ℤ)*E-(B:ℤ)*E*(R:ℤ)-A*((R:ℤ)-((i:ℤ)-(xi:ℤ)-1)^2))*b^i) =
      (G-(K:ℤ)*E-(B:ℤ)*E*(R:ℤ)-A*(R:ℤ)+A*c^2)*mom0 b (D+3)+
        A*mom2 b (D+3)-2*A*c*mom1 b (D+3) := by
    calc
      _ = ∑ i ∈ range (D+3),
        ((G-(K:ℤ)*E-(B:ℤ)*E*(R:ℤ)-A*(R:ℤ)+A*c^2)*b^i+
          A*((i:ℤ)^2*b^i)-2*A*c*((i:ℤ)*b^i)) := by
        apply sum_congr rfl
        intro i _
        dsimp [c]
        ring
      _ = _ := by
        rw [sum_sub_distrib,sum_add_distrib]
        simp only [mom0,mom1,mom2,Finset.mul_sum]
  simp only [offset,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_X,rangePoly,
    Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  change _ - _ = _
  change (∑ i ∈ range (D+3),
    (G-(K:ℤ)*E-(B:ℤ)*E*(R:ℤ)-A*((R:ℤ)-((i:ℤ)-(xi:ℤ)-1)^2))*b^i) -
      (K:ℤ)*((1-b)^2*(decode w e.packed).eval b) = _
  rw [hs]
  dsimp [G,A,E,c]
  ring

def guardValue (w : ℕ) (e : Entry) (D B R xi : ℕ) : ℤ :=
  let b : ℤ := ((2^w:ℕ):ℤ)
  let g : ℤ := ((2^(w-1):ℕ):ℤ)
  let l : ℤ := packMass w e.packed
  let E : ℤ := deficit w e
  let m := fastMoments b (D+3)
  let c : ℤ := (xi:ℤ)+1
  (g-(K:ℤ)*E-(B:ℤ)*E*(R:ℤ))*m.1-(K:ℤ)*(b-1)^2*(e.packed:ℤ)-
    (B:ℤ)*l*((R:ℤ)*m.1-(m.2.2-2*c*m.2.1+c^2*m.1))

def guardCheck (w : ℕ) (e : Entry) (D B R xi : ℕ) : Bool :=
  decide (GuardMeta w e D B R xi) &&
    (let v := guardValue w e D B R xi
     decide (0 ≤ v) && decide
       (v.toNat &&& guardMask w (D+3) = guardMask w (D+3)))

theorem guardValue_eq (w : ℕ) (e : Entry) (D B R xi : ℕ) (hw : 0 < w) :
    guardValue w e D B R xi = (offset w e D B R xi).eval ((2^w:ℕ):ℤ) := by
  have hb : 1 < ((2^w:ℕ):ℤ) := by exact_mod_cast base_gt_one w hw
  unfold guardValue
  dsimp only
  rw [fastMoments_eq _ _ (ne_of_gt hb),offset_eval,decode_eval]

lemma radix_twice_guard (w : ℕ) (hw : 0 < w) :
    ((2^w:ℕ):ℤ) = 2*((2^(w-1):ℕ):ℤ) := by
  have he : w=(w-1)+1 := by omega
  have hn : (2:ℕ)^w=2*2^(w-1) := by
    conv_lhs => rw [he,pow_succ]
    exact Nat.mul_comm _ _
  exact_mod_cast hn

lemma decoded_support (w x D k : ℕ) (hw : 0 < w)
    (h : x < (2^w)^(D+1)) (hk : D < k) :
    (decode w x).coeff k = 0 := by
  rw [decode_coeff _ _ _ hw]
  unfold digit
  have hp : (2^w:ℕ)^(D+1) ≤ (2^w)^k :=
    Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
  rw [Nat.div_eq_of_lt (h.trans_le hp),Nat.zero_mod]
  rfl

theorem offset_bounds (w : ℕ) (e : Entry) (D B R xi : ℕ)
    (hm : GuardMeta w e D B R xi)
    (hL : (decode w e.packed).eval 1 ≤ (e.upper:ℤ)) (i : ℕ) :
    0 ≤ (offset w e D B R xi).coeff i ∧
      (offset w e D B R xi).coeff i < ((2^w:ℕ):ℤ) := by
  rcases hm with ⟨hw,hxi,hlo,hhi,hU,hLU,hsupp,hbudget⟩
  let L := decode w e.packed
  let G : ℤ := ((2^(w-1):ℕ):ℤ)
  let E : ℤ := deficit w e
  let l : ℤ := packMass w e.packed
  have hrad := radix_twice_guard w hw
  have hG : 0 < G := by dsimp [G]; positivity
  have hz (j : ℤ) : 0 ≤ zcoeff L j ∧ zcoeff L j ≤ (e.upper:ℤ) := by
    unfold zcoeff
    split_ifs
    · exact ⟨decode_nonneg w e.packed _ hw,
        (coeff_le_eval_one L (fun k => decode_nonneg w e.packed k hw) _).trans hL⟩
    · exact ⟨le_rfl,by positivity⟩
  by_cases hi : i < D+3
  · let d : ℤ := (i:ℤ)-(xi:ℤ)-1
    have hdlo : -((D:ℤ)+1) ≤ d := by dsimp [d]; omega
    have hdhi : d ≤ (D:ℤ)+1 := by dsimp [d]; omega
    have hd2 : d^2 ≤ ((D:ℤ)+1)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hdhi)
        (show 0 ≤ (D:ℤ)+1+d by linarith)]
    have hcurvlo :
        -(2*(e.upper:ℤ)+E) ≤ 2*zcoeff L ((i:ℤ)-1)-
          zcoeff L ((i:ℤ)-2)-zcoeff L (i:ℤ)-E := by
      linarith [(hz ((i:ℤ)-1)).1,(hz ((i:ℤ)-2)).2,(hz (i:ℤ)).2]
    have hcurvhi :
        2*zcoeff L ((i:ℤ)-1)-zcoeff L ((i:ℤ)-2)-zcoeff L (i:ℤ)-E ≤
          2*(e.upper:ℤ)+E := by
      have hE : 0 ≤ E := by dsimp [E]; positivity
      linarith [(hz ((i:ℤ)-1)).2,(hz ((i:ℤ)-2)).1,(hz (i:ℤ)).1]
    have hqlo : -((R:ℤ)+((D:ℤ)+1)^2) ≤ (R:ℤ)-d^2 := by
      have hR : 0 ≤ (R:ℤ) := by positivity
      linarith
    have hqhi : (R:ℤ)-d^2 ≤ (R:ℤ)+((D:ℤ)+1)^2 := by
      nlinarith only [sq_nonneg d,sq_nonneg ((D:ℤ)+1)]
    have hl : 0 ≤ l := by dsimp [l]; positivity
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hER : 0 ≤ E*(R:ℤ) := mul_nonneg hE (by positivity)
    have hbl := mul_le_mul_of_nonneg_left hqlo hl
    have hbh := mul_le_mul_of_nonneg_left hqhi hl
    have hB0 : 0 ≤ (B:ℤ) := by positivity
    have hB_lo := mul_le_mul_of_nonneg_left
      (show -(l*((R:ℤ)+((D:ℤ)+1)^2)+E*(R:ℤ)) ≤ l*((R:ℤ)-d^2)+E*(R:ℤ) by
        linarith only [hbl,hER]) hB0
    have hB_hi := mul_le_mul_of_nonneg_left
      (show l*((R:ℤ)-d^2)+E*(R:ℤ) ≤ l*((R:ℤ)+((D:ℤ)+1)^2)+E*(R:ℤ) by
        linarith only [hbh]) hB0
    have hK0 : 0 ≤ (K:ℤ) := by positivity
    have hKlo := mul_le_mul_of_nonneg_left hcurvlo hK0
    have hKhi := mul_le_mul_of_nonneg_left hcurvhi hK0
    have hb : (K:ℤ)*(2*(e.upper:ℤ)+E)+(B:ℤ)*
        (l*((R:ℤ)+((D:ℤ)+1)^2)+E*(R:ℤ)) < G := by
      dsimp [G,E,l]
      exact_mod_cast hbudget
    rw [offset_coeff w e D B R xi i hi]
    change 0 ≤ G+(K:ℤ)*(2*zcoeff L ((i:ℤ)-1)-zcoeff L ((i:ℤ)-2)-
      zcoeff L (i:ℤ)-E)-(B:ℤ)*(l*((R:ℤ)-d^2)+E*(R:ℤ)) ∧
      G+(K:ℤ)*(2*zcoeff L ((i:ℤ)-1)-zcoeff L ((i:ℤ)-2)-
      zcoeff L (i:ℤ)-E)-(B:ℤ)*(l*((R:ℤ)-d^2)+E*(R:ℤ)) < ((2^w:ℕ):ℤ)
    change ((2^w:ℕ):ℤ) = 2*G at hrad
    constructor <;> linarith only [hKlo,hKhi,hB_lo,hB_hi,hb,hrad]
  · have hout (j : ℤ) (hj : (D:ℤ)<j) : zcoeff L j = 0 := by
      rw [zcoeff,ite_eq_left (by omega)]
      exact decoded_support w e.packed D _ hw hsupp (by omega)
    have hcurv := negative_curvature_coeff L i
    rw [hout ((i:ℤ)-1) (by omega),hout ((i:ℤ)-2) (by omega),
      hout (i:ℤ) (by omega)] at hcurv
    have hc : ((1-X)^2*L).coeff i=0 := by linarith only [hcurv]
    unfold offset
    rw [Polynomial.coeff_sub,rangePoly_coeff,ite_eq_right hi,Polynomial.coeff_C_mul]
    change 0 ≤ 0-(K:ℤ)*((1-X)^2*L).coeff i ∧
      0-(K:ℤ)*((1-X)^2*L).coeff i < ((2^w:ℕ):ℤ)
    rw [hc]
    constructor <;> positivity

/-- The accepted guard implies every signed integer point check in the
window, with the exact deficit computed from the lower packed mass. -/
theorem guardCheck_point (w : ℕ) (e : Entry) (D B R xi : ℕ)
    (hL : (decode w e.packed).eval 1 ≤ (e.upper:ℤ))
    (hcheck : guardCheck w e D B R xi = true)
    (j : ℤ) (hjlo : -1 ≤ j) (hjhi : j ≤ (D:ℤ)+1) :
    (B:ℤ)*((packMass w e.packed:ℤ)*((R:ℤ)-(j-(xi:ℤ))^2)+
      (deficit w e:ℤ)*(R:ℤ)) ≤
      (K:ℤ)*(2*zcoeff (decode w e.packed) j-zcoeff (decode w e.packed) (j-1)-
        zcoeff (decode w e.packed) (j+1)-(deficit w e:ℤ)) := by
  let v := guardValue w e D B R xi
  have hh : (decide (GuardMeta w e D B R xi) &&
    (decide (0 ≤ v) && decide
      (v.toNat &&& guardMask w (D+3)=guardMask w (D+3)))) = true := hcheck
  obtain ⟨hm,hv⟩ := Bool.and_eq_true_iff.mp hh
  have hm' : GuardMeta w e D B R xi := of_decide_eq_true hm
  have hw := hm'.1
  obtain ⟨hv0,hvm⟩ := Bool.and_eq_true_iff.mp hv
  have hv0' : 0 ≤ v := of_decide_eq_true hv0
  have hvm' : v.toNat &&& guardMask w (D+3)=guardMask w (D+3) := of_decide_eq_true hvm
  have hbound := offset_bounds w e D B R xi hm' hL
  have he : (offset w e D B R xi).eval ((2^w:ℕ):ℤ)=(v.toNat:ℤ) := by
    rw [Int.toNat_of_nonneg hv0']
    exact (guardValue_eq w e D B R xi hw).symm
  have hd := decode_eq_of_eval w v.toNat hw _ (fun k => (hbound k).1)
    (fun k => (hbound k).2) he
  let i := (j+1).toNat
  have hi : i < D+3 := by dsimp [i]; omega
  have hj1 : (i:ℤ)-1=j := by dsimp [i]; omega
  have hj2 : (i:ℤ)-2=j-1 := by dsimp [i]; omega
  have hj3 : (i:ℤ)=j+1 := by dsimp [i]; omega
  have hg := guard_digit w (D+3) v.toNat i hw hi hvm'
  have hg' : ((2^(w-1):ℕ):ℤ) ≤ (digit w v.toNat i:ℤ) := by exact_mod_cast hg
  rw [← decode_coeff w v.toNat i hw,hd,offset_coeff w e D B R xi i hi,
    hj1,hj2,hj3] at hg'
  rw [show j+1-(xi:ℤ)-1=j-(xi:ℤ) by ring] at hg'
  linarith only [hg']

lemma zcoeff_real (w x : ℕ) (j : ℤ) :
    (zcoeff (decode w x) j:ℝ) = coeffZ (decodeReal w x) j := by
  by_cases hj : 0 ≤ j <;> simp [zcoeff,coeffZ,hj,decodeReal,Polynomial.coeff_map]

/-- Direct semantic endpoint of the new checker. In addition to the
arithmetic invariant, only actual support is required, not an external
coefficient array or the correctness of a generated witness. -/
theorem guardCheck_henv (w p : ℕ) (e : Entry) (D B R xi : ℕ) (P : ℝ[X])
    (h : Valid w p e P) (hsupp : ∀ k, D < k → P.coeff k=0)
    (hc : guardCheck w e D B R xi=true) (j : ℤ) :
    P.eval 1*((B:ℝ)/2^60)*((R:ℝ)-((j:ℝ)-(xi:ℝ))^2) ≤ second (coeffZ P) j := by
  have hmeta : GuardMeta w e D B R xi :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  obtain ⟨hw,hxi,hRlo,hRhi,hcap,hLcap,hpacked,hbudget⟩ := hmeta
  by_cases hj : -1 ≤ j ∧ j ≤ (D:ℤ)+1
  · have hp := guardCheck_point w e D B R xi (h.mass_int hw) hc j hj.1 hj.2
    have hpR : (B:ℝ)*((packMass w e.packed:ℝ)*((R:ℝ)-((j:ℝ)-(xi:ℝ))^2)+
        (deficit w e:ℝ)*(R:ℝ)) ≤
        (K:ℝ)*(2*(zcoeff (decode w e.packed) j:ℝ)-
          (zcoeff (decode w e.packed) (j-1):ℝ)-
          (zcoeff (decode w e.packed) (j+1):ℝ)-(deficit w e:ℝ)) := by
      push_cast
      exact_mod_cast hp
    have hmass := valid_packMass w p e P hw h hcap
    have hE : (deficit w e:ℝ)=(e.upper:ℝ)-(decodeReal w e.packed).eval 1 := by
      unfold deficit
      rw [Nat.cast_sub hLcap,hmass]
    rw [hE,hmass,zcoeff_real,zcoeff_real,zcoeff_real] at hpR
    apply valid_envelope w p e P hw h ((B:ℝ)/2^60) R xi (by positivity) (by positivity) j
    dsimp
    unfold second
    apply (mul_le_mul_iff_of_pos_left (show 0 < (2:ℝ)^60 by positivity)).mp
    convert hpR using 1
    · rfl
    · ring
    · ring
  · have hside : j < -1 ∨ (D:ℤ)+1 < j := by omega
    have hq : (R:ℝ)-((j:ℝ)-(xi:ℝ))^2 ≤ 0 := by
      rcases hside with hl | hu
      · have hR : (R:ℝ) ≤ ((xi:ℝ)+1)^2 := by exact_mod_cast hRlo
        have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        have hs := mul_nonneg (show 0 ≤ -1-(j:ℝ) by linarith)
          (show 0 ≤ 2*(xi:ℝ)+1-(j:ℝ) by linarith [show 0 ≤ (xi:ℝ) by positivity])
        nlinarith only [hR,hs]
      · have hx : xi ≤ D+1 := by omega
        have hcast : ((D+1-xi:ℕ):ℝ)=(D:ℝ)+1-(xi:ℝ) := by
          rw [Nat.cast_sub hx,Nat.cast_add,Nat.cast_one]
        have hR : (R:ℝ) ≤ ((D:ℝ)+1-(xi:ℝ))^2 := by
          have hh : (R:ℝ) ≤ ((D+1-xi:ℕ):ℝ)^2 := by exact_mod_cast hRhi
          rwa [hcast] at hh
        have hj' : (D:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show (D:ℤ)+1 ≤ j by omega)
        have hx' : (xi:ℝ) ≤ (D:ℝ) := by exact_mod_cast hxi
        have hs := mul_nonneg (show 0 ≤ (j:ℝ)-(D:ℝ)-1 by linarith)
          (show 0 ≤ (j:ℝ)+(D:ℝ)+1-2*(xi:ℝ) by linarith)
        nlinarith only [hR,hs]
    have hz (k : ℤ) (hk : k<0 ∨ (D:ℤ)<k) : coeffZ P k=0 := by
      rcases hk with hn | hp
      · simp [coeffZ,show ¬ 0≤k by omega]
      · rw [coeffZ,ite_eq_left (by omega)]
        exact hsupp _ (by omega)
    unfold second
    rcases hside with hl | hu
    · rw [hz j (by omega),hz (j-1) (by omega),hz (j+1) (by omega)]
      norm_num
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg h.eval_nonneg (by positivity)) hq
    · rw [hz j (by omega),hz (j-1) (by omega),hz (j+1) (by omega)]
      norm_num
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg h.eval_nonneg (by positivity)) hq

#print axioms guardValue_eq
#print axioms offset_bounds
#print axioms guardCheck_point
#print axioms guardCheck_henv

end Swarm.BBFM7.CentralBoundedGuard
