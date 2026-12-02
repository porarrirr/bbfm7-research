import Swarm.Contributions.BBFM7HalfPackedArithmetic
import Swarm.Contributions.BBFM7ShiftStreamReplay
import Swarm.Contributions.BBFM7StructuralReduction

open Polynomial BinaryCertificate BinaryResearch BinaryShape
namespace Swarm.BBFM7.HalfPacked

/-- Only the shape actually needed for reflected exact arithmetic;
unimodality or log-concavity is NOT a hypothesis on intermediate layers. -/
structure SymShape (c : ℕ) (P : ℤ[X]) : Prop where
  support : ∀ k, 2*c < k → P.coeff k = 0
  reflect : ∀ z : ℤ, intCoeff P (2*(c:ℤ)-z) = intCoeff P z
  nonneg : ∀ k, 0 ≤ P.coeff k

theorem SymShape.zero {c : ℕ} {P : ℤ[X]} (h : SymShape c P)
    (z : ℤ) (hz : z < 0 ∨ 2*(c:ℤ) < z) : intCoeff P z = 0 := by
  by_cases hp : 0 ≤ z
  · have hk : 2*c < z.toNat := by omega
    simp [intCoeff,hp,h.support _ hk]
  · simp [intCoeff,hp]

theorem shape_one : SymShape 0 (1 : ℤ[X]) := by
  have hs : ∀ k : ℕ, 0 < k → (1 : ℤ[X]).coeff k = 0 := by
    intro k hk
    simp [coeff_one,show k ≠ 0 by omega]
  refine ⟨by simpa using hs, ?_, ?_⟩
  · intro z
    have hr := intCoeff_reflection (1 : ℤ[X]) 0 hs
      (fun k hk => by
        have he : k=0 := by omega
        rw [he]) z
    simpa using hr
  · intro k
    simp only [coeff_one]
    split_ifs <;> omega

theorem intCoeff_add' (P Q : ℤ[X]) (z : ℤ) :
    intCoeff (P+Q) z = intCoeff P z+intCoeff Q z := by
  by_cases hz : 0 ≤ z <;> simp [intCoeff,hz,coeff_add]

theorem intCoeff_C_mul' (P : ℤ[X]) (t z : ℤ) :
    intCoeff (C t*P) z = t*intCoeff P z := by
  by_cases hz : 0 ≤ z
  · simp [intCoeff,hz]
  · simp [intCoeff,hz]

theorem intCoeff_shift' (P : ℤ[X]) (w : ℕ) (z : ℤ) :
    intCoeff (X^w*P) z = intCoeff P (z-w) := by
  by_cases hz : 0 ≤ z
  · by_cases hw : 0 ≤ z-(w:ℤ)
    · have hn : w ≤ z.toNat := by omega
      have he : (z-(w:ℤ)).toNat=z.toNat-w := by omega
      simp only [intCoeff,ite_eq_left hz,ite_eq_left hw,coeff_X_pow_mul',
        ite_eq_left hn,he]
    · have hn : ¬ w ≤ z.toNat := by omega
      simp only [intCoeff,ite_eq_left hz,ite_eq_right hw,coeff_X_pow_mul',
        ite_eq_right hn]
  · have hw : ¬ 0 ≤ z-(w:ℤ) := by omega
    simp only [intCoeff,ite_eq_right hz,ite_eq_right hw]

noncomputable def polyMask (w t : ℕ) : ℤ[X] :=
  1+X^(2*w)+C (t:ℤ)*X^w

theorem intCoeff_mask (P : ℤ[X]) (w t : ℕ) (z : ℤ) :
    intCoeff (polyMask w t*P) z =
      intCoeff P z+intCoeff P (z-2*(w:ℤ))+(t:ℤ)*intCoeff P (z-w) := by
  have he : polyMask w t*P=P+X^(2*w)*P+C (t:ℤ)*(X^w*P) := by
    unfold polyMask
    ring
  rw [he,intCoeff_add',intCoeff_add',intCoeff_C_mul',intCoeff_shift',intCoeff_shift']
  push_cast
  ring

theorem shape_mask {c : ℕ} {P : ℤ[X]} (h : SymShape c P) (w t : ℕ) :
    SymShape (c+w) (polyMask w t*P) := by
  constructor
  · intro k hk
    rw [← intCoeff_nat,intCoeff_mask]
    rw [h.zero (k:ℤ) (Or.inr (by omega)),
      h.zero ((k:ℤ)-2*(w:ℤ)) (Or.inr (by omega)),
      h.zero ((k:ℤ)-(w:ℤ)) (Or.inr (by omega))]
    ring
  · intro z
    have h1 : intCoeff P (2*((c+w:ℕ):ℤ)-z) =
        intCoeff P (z-2*(w:ℤ)) := by
      rw [show 2*((c+w:ℕ):ℤ)-z=2*(c:ℤ)-(z-2*(w:ℤ)) by push_cast; ring,
        h.reflect]
    have h2 : intCoeff P (2*((c+w:ℕ):ℤ)-z-2*(w:ℤ))=intCoeff P z := by
      rw [show 2*((c+w:ℕ):ℤ)-z-2*(w:ℤ)=2*(c:ℤ)-z by push_cast; ring,
        h.reflect]
    have h3 : intCoeff P (2*((c+w:ℕ):ℤ)-z-w)=intCoeff P (z-w) := by
      rw [show 2*((c+w:ℕ):ℤ)-z-w=2*(c:ℤ)-(z-w) by push_cast; ring,
        h.reflect]
    rw [intCoeff_mask,intCoeff_mask,h1,h2,h3]
    ring
  · intro k
    rw [← intCoeff_nat,intCoeff_mask]
    exact add_nonneg
      (add_nonneg (intCoeff_nonneg P h.nonneg _) (intCoeff_nonneg P h.nonneg _))
      (mul_nonneg (by positivity) (intCoeff_nonneg P h.nonneg _))

theorem shape_add {c : ℕ} {P Q : ℤ[X]} (hP : SymShape c P)
    (hQ : SymShape c Q) : SymShape c (P+Q) := by
  constructor
  · intro k hk
    rw [coeff_add,hP.support k hk,hQ.support k hk,add_zero]
  · intro z
    rw [intCoeff_add',intCoeff_add',hP.reflect,hQ.reflect]
  · intro k
    rw [coeff_add]
    exact add_nonneg (hP.nonneg k) (hQ.nonneg k)

/-- Actual coefficient extraction follows from one exact evaluation and
the mass guard. This includes the zero tail. -/
theorem coeff_digit {c b mass v : ℕ} {P : ℤ[X]} (h : SymShape c P)
    (hmass : mass<b) (hm : (mass:ℤ)=P.eval 1)
    (hv : (v:ℤ)=P.eval (b:ℤ)) (k : ℕ) :
    P.coeff k = (digit b v k:ℤ) := by
  let q := coeffList P (2*c)
  have hq : listPoly q=P := listPoly_coeffList P (2*c) h.support h.nonneg
  have h1 : Nat.ofDigits 1 q=mass := by
    have he := listPoly_eval q 1
    have hm' : (mass:ℤ)=P.eval ((1:ℕ):ℤ) := by simpa using hm
    rw [hq,← hm'] at he
    exact_mod_cast he.symm
  have hval : Nat.ofDigits b q=v := by
    have he := listPoly_eval q b
    rw [hq,← hv] at he
    exact_mod_cast he.symm
  have hb : 0 < b := by omega
  have hbound : ∀ a ∈ q, a<b := by
    intro a ha
    exact (mem_le_ofDigits_one q ha).trans_lt (by rwa [h1])
  simp only [digit,← hq,listPoly_coeff,getD_eq_packed_digit q b hb hbound k,hval]

theorem digits_reflect {c b mass v : ℕ} {P : ℤ[X]} (h : SymShape c P)
    (hmass : mass<b) (hm : (mass:ℤ)=P.eval 1)
    (hv : (v:ℤ)=P.eval (b:ℤ)) (j : ℕ) :
    digit b v (c+j+1)=if j+1 ≤ c then digit b v (c-(j+1)) else 0 := by
  by_cases hj : j+1 ≤ c
  · have he : 2*(c:ℤ)-((c+j+1:ℕ):ℤ)=((c-(j+1):ℕ):ℤ) := by omega
    have hs := h.reflect ((c+j+1:ℕ):ℤ)
    rw [he,intCoeff_nat,intCoeff_nat,coeff_digit h hmass hm hv,
      coeff_digit h hmass hm hv] at hs
    rw [ite_eq_left hj]
    exact_mod_cast hs.symm
  · have hz := h.support (c+j+1) (by omega)
    rw [coeff_digit h hmass hm hv] at hz
    rw [ite_eq_right hj]
    exact_mod_cast hz

structure State where
  radius : ℕ
  word : ℕ
  mass : ℕ
  ok : Bool

/-- The flag makes every mass overflow, odd pair exponent or unequal
radius an explicit rejection, not a correctness premise of the checker. -/
def State.Rep (b : ℕ) (s : State) (P : ℤ[X]) : Prop :=
  s.ok=true → SymShape s.radius P ∧ s.mass<b ∧
    (s.mass:ℤ)=P.eval 1 ∧ ∃ v : ℕ,
      (v:ℤ)=P.eval (b:ℤ) ∧ s.word=v%b^(s.radius+1)

def State.init : State := ⟨0,1,1,true⟩
def State.bad : State := ⟨0,0,0,false⟩

theorem State.init_rep (b : ℕ) (hb : 1<b) : State.init.Rep b 1 := by
  intro _
  refine ⟨shape_one,hb,by simp [State.init],1,by simp,?_⟩
  simpa [State.init] using (Nat.mod_eq_of_lt hb).symm

def State.mask (p : ℕ) (s : State) (w t : ℕ) : State :=
  ⟨s.radius+w,fastMaskWord p s.radius w s.word t,(2+t)*s.mass,
    s.ok && decide ((2+t)*s.mass<2^p)⟩

theorem State.mask_rep (p : ℕ) (s : State) (P : ℤ[X])
    (h : s.Rep (2^p) P) (w t : ℕ) :
    (s.mask p w t).Rep (2^p) (polyMask w t*P) := by
  intro hg
  change (s.ok && decide ((2+t)*s.mass<2^p))=true at hg
  have hp := Bool.and_eq_true_iff.mp hg
  obtain ⟨hs,hbound,hm,v,hv,hw⟩ := h hp.1
  have hb : 0 < (2:ℕ)^p := by positivity
  refine ⟨shape_mask hs w t,of_decide_eq_true hp.2,?_,
    (1+(2^p)^(2*w)+t*(2^p)^w)*v,?_,?_⟩
  · change (((2+t)*s.mass:ℕ):ℤ)=(polyMask w t*P).eval 1
    rw [eval_mul,← hm,Nat.cast_mul]
    congr 1
    simp [polyMask]
  · rw [eval_mul,← hv,Nat.cast_mul]
    congr 1
    simp [polyMask]
  · change fastMaskWord p s.radius w s.word t =
      ((1+(2^p)^(2*w)+t*(2^p)^w)*v)%(2^p)^(s.radius+w+1)
    rw [fastMaskWord_eq]
    exact maskWord_correct _ _ _ _ _ _ hb hw
      (digits_reflect hs hbound hm hv)

def State.sum (p : ℕ) (s t : State) : State :=
  ⟨s.radius,(s.word+t.word) &&& (2^(p*(s.radius+1))-1),s.mass+t.mass,
    (s.ok && t.ok) && (decide (s.radius=t.radius) && decide (s.mass+t.mass<2^p))⟩

theorem State.sum_rep (p : ℕ) (s t : State) (P Q : ℤ[X])
    (hs : s.Rep (2^p) P) (ht : t.Rep (2^p) Q) :
    (s.sum p t).Rep (2^p) (P+Q) := by
  intro hg
  change ((s.ok && t.ok) && (decide (s.radius=t.radius) &&
    decide (s.mass+t.mass<2^p)))=true at hg
  have hp := Bool.and_eq_true_iff.mp hg
  have hok := Bool.and_eq_true_iff.mp hp.1
  have hc := Bool.and_eq_true_iff.mp hp.2
  have hr : s.radius=t.radius := of_decide_eq_true hc.1
  obtain ⟨hS,_,hm,v,hv,hw⟩ := hs hok.1
  obtain ⟨hT,_,hn,u,hu,hz⟩ := ht hok.2
  rw [← hr] at hT hz
  refine ⟨shape_add hS hT,of_decide_eq_true hc.2,?_,v+u,?_,?_⟩
  · change ((s.mass+t.mass:ℕ):ℤ)=(P+Q).eval 1
    rw [eval_add,← hm,← hn,Nat.cast_add]
  · rw [eval_add,← hv,← hu,Nat.cast_add]
  · change ((s.word+t.word) &&& (2^(p*(s.radius+1))-1))=
      (v+u)%(2^p)^(s.radius+1)
    rw [Nat.and_two_pow_sub_one_eq_mod,pow_mul,hw,hz]
    simp

end Swarm.BBFM7.HalfPacked

#print axioms Swarm.BBFM7.HalfPacked.coeff_digit
#print axioms Swarm.BBFM7.HalfPacked.State.mask_rep
#print axioms Swarm.BBFM7.HalfPacked.State.sum_rep
