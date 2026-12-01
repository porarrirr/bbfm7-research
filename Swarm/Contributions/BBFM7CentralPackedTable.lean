import Swarm.Contributions.BBFM7CentralPackedEnvelope
import Swarm.Contributions.BBFM7CentralPackedEngine
import Swarm.Contributions.BBFM7CentralHomogeneousMass

/-!
The cached packed row table is the executable #372 table, not a new
reference evaluator. Its entries are simultaneously proved to have
the exact homogeneous masses and coefficientwise lower representations
of the protected normalized source and carry products.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.SourcePathKernel
open scoped BigOperators

namespace Swarm.BBFM7.CentralPackedTable

open Swarm.BBFM7.CentralPackedEngine
open Swarm.BBFM7.CentralPackedDigits (Lower)
open Swarm.BBFM7.CentralPackedEnvelope (floor_ratio_le lower_monomial lower_const lower_add lower_mixture)
open Swarm.BBFM7.CentralHomogeneousMass

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

local notation "S" => CentralPackedEngine.scale
local notation "b" => CentralPackedEngine.radix

lemma mask_eq (D : ℕ) :
    CentralPackedEngine.mask D =
      CentralPackedReplay.repeatDigits (2^161) (2^(161-80)-1) (D+1) := by
  unfold CentralPackedEngine.mask CentralPackedEngine.shift CentralPackedReplay.repeatDigits
  rw [Nat.shiftLeft_eq, one_mul, pow_mul] <;> rfl

theorem mulFloor_lower (D x y : ℕ) (P Q : ℝ[X])
    (hx : Lower x P) (hy : Lower y Q)
    (hp : P.eval 1 ≤ 1) (hq : Q.eval 1 ≤ 1) :
    Lower (CentralPackedEngine.mulFloor (CentralPackedEngine.mask D) x y) (P*Q) := by
  rw [CentralPackedEngine.mulFloor, mask_eq]
  exact CentralPackedDigits.lower_mul (D+1) x y P Q hx hy hp hq

lemma unit_lower : Lower S (1 : ℝ[X]) := by
  simpa only [Polynomial.C_1] using
    lower_const S 1 (by norm_num) (by norm_num)
      (by norm_num [CentralPackedEngine.scale, CentralPackedDigits.scale])

lemma normAt_mass_one (P : ℤ[X]) (z : ℝ) (hp : 0 < mass z P) :
    (normAt P z).eval 1 = 1 := by
  unfold normAt
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  change (1/mass z P)*polyMass (tiltedPoly P z) = 1
  rw [polyMass_tiltedPoly]
  field_simp [ne_of_gt hp]

lemma comp_mass_one (P : ℝ[X]) (w : ℕ) (hp : P.eval 1 = 1) :
    (P.comp (X^w)).eval 1 = 1 := by
  simpa [Polynomial.eval_comp] using hp

noncomputable def bernLaw (n q w : ℕ) : ℝ[X] :=
  C ((q : ℝ)/((n+q : ℕ) : ℝ)) +
    monomial w ((n : ℝ)/((n+q : ℕ) : ℝ))

lemma bernLaw_mass (n q w : ℕ) (hq : 0 < q) : (bernLaw n q w).eval 1 = 1 := by
  unfold bernLaw
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_monomial]
  simp only [one_pow, mul_one, ← add_div, Nat.cast_add]
  rw [add_comm (q : ℝ) (n : ℝ)]
  exact div_self (show (n : ℝ)+(q : ℝ) ≠ 0 by positivity)

theorem bernoulli_lower (n q w : ℕ) (hq : 0 < q) :
    Lower (CentralPackedEngine.bernoulli n q w) (bernLaw n q w) := by
  have hd : 0 < n+q := by omega
  have hqr : 0 ≤ (q : ℝ)/((n+q : ℕ) : ℝ) := by positivity
  have hnr : 0 ≤ (n : ℝ)/((n+q : ℕ) : ℝ) := by positivity
  have hq1 : (q : ℝ)/((n+q : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < ((n+q : ℕ) : ℝ))).2
    push_cast
    linarith
  have hn1 : (n : ℝ)/((n+q : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < ((n+q : ℕ) : ℝ))).2
    push_cast
    linarith
  have h1 := lower_const (S*q/(n+q)) _ hqr hq1 (floor_ratio_le q (n+q) hd)
  have h2 := lower_monomial (S*n/(n+q)) w _ hnr hn1 (floor_ratio_le n (n+q) hd)
  unfold CentralPackedEngine.bernoulli bernLaw
  rw [CentralPackedEngine.shift, Nat.shiftLeft_eq, pow_mul]
  apply lower_add _ _ _ _ h1 h2
  · simpa using hq1
  · simpa using hn1

lemma bernLaw_norm (n q w : ℕ) (hq : 0 < q) :
    bernLaw n q w = (normAt (1+X : ℤ[X]) ((n:ℝ)/(q:ℝ))).comp (X^w) := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hd : ((n:ℝ)+(q:ℝ)) ≠ 0 := by positivity
  have he0 : (1:ℝ)/(1+(n:ℝ)/(q:ℝ)) = (q:ℝ)/(n+q) := by
    field_simp [hq', hd]
    <;> ring
  have he1 : (q:ℝ)/(n+q)*((n:ℝ)/(q:ℝ)) = (n:ℝ)/(n+q) := by
    field_simp [hq', hd]
  unfold bernLaw normAt
  rw [one_X_mass, tiltedPoly_one_add_X, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, he0, mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, he1,
    Polynomial.C_mul_X_pow_eq_monomial]
  push_cast <;> rfl

noncomputable def rowLaw (m n q w : ℕ) : ℝ[X] :=
  (normAt (numB (2*m)) ((n:ℝ)/(q:ℝ))).comp (X^w)

noncomputable def jumpLaw (m n q w : ℕ) : ℝ[X] :=
  (normAt (jump (m-1)) ((n:ℝ)/(q:ℝ))).comp (X^w)

lemma rowLaw_mass (m n q w : ℕ) (hq : 0 < q) : (rowLaw m n q w).eval 1 = 1 :=
  comp_mass_one _ _ (normAt_mass_one _ _ (source_mass_pos m _ (by positivity)))

lemma jumpLaw_mass (m n q w : ℕ) (hq : 0 < q) : (jumpLaw m n q w).eval 1 = 1 :=
  comp_mass_one _ _ (normAt_mass_one _ _ (jump_mass_pos (m-1) _ (by positivity)))

lemma rowLaw_zero (n q w : ℕ) : rowLaw 0 n q w = 1 := by
  simp [rowLaw, normAt, numB_zero, tiltedPoly]

lemma rowLaw_step (m n q w : ℕ) (hq : 0 < q) :
    rowLaw (m+1) n q w =
      C ((leftMass m n q : ℝ)/(homEven (m+1) n q : ℝ)) *
        (rowLaw m n q w * jumpLaw (m+1) n q w) +
      C ((rightMass m n q : ℝ)/(homEven (m+1) n q : ℝ)) *
        (bernLaw n q w^(2*(m+1)) * rowLaw ((m+1)/2) (n*n) (q*q) (2*w)) := by
  have h := congrArg (fun P : ℝ[X] => P.comp (X^w)) (normalized_source_step m n q hq)
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.comp_assoc, Polynomial.X_comp, ← pow_mul] at h
  rw [← bernLaw_norm n q w hq] at h
  unfold rowLaw jumpLaw
  rw [Nat.add_sub_cancel, ratio_sq]
  rw [mul_comm ((normAt (jump m) ((n:ℝ)/(q:ℝ))).comp (X^w))
    ((normAt (numB (2*m)) ((n:ℝ)/(q:ℝ))).comp (X^w))] at h
  rw [Nat.mul_comm 2 w]
  exact h

/-! Carry table: a general accumulated product of the successive
Bernoulli factors. Both the exact mass and the polynomial are proved
from the same sequence of squaring operations as the executable table. -/

def chainMass : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | t+1, n, q => (n+q)*chainMass t (n*n) (q*q)

noncomputable def chainLaw : ℕ → ℕ → ℕ → ℕ → ℝ[X]
  | 0, _, _, _ => 1
  | t+1, n, q, w => bernLaw n q w*chainLaw t (n*n) (q*q) (2*w)

lemma chainLaw_mass (t n q w : ℕ) (hq : 0 < q) :
    (chainLaw t n q w).eval 1 = 1 := by
  induction t generalizing n q w with
  | zero => simp [chainLaw]
  | succ t ih =>
    rw [chainLaw, Polynomial.eval_mul, bernLaw_mass _ _ _ hq,
      ih _ _ _ (by positivity), one_mul]

private lemma square_power (x i : ℕ) : (x*x)^(2^i) = x^(2^(i+1)) := by
  rw [← pow_two, ← pow_mul, pow_succ']
  
theorem chainMass_prod (t n q : ℕ) :
    chainMass t n q = ∏ i ∈ Finset.range t, (n^(2^i)+q^(2^i)) := by
  induction t generalizing n q with
  | zero => simp [chainMass]
  | succ t ih =>
    rw [chainMass, ih, Finset.prod_range_succ']
    simp only [pow_zero, pow_one, square_power]
    exact Nat.mul_comm _ _

theorem chainLaw_prod (t n q w : ℕ) :
    chainLaw t n q w =
      ∏ i ∈ Finset.range t, bernLaw (n^(2^i)) (q^(2^i)) (w*2^i) := by
  induction t generalizing n q w with
  | zero => simp [chainLaw]
  | succ t ih =>
    rw [chainLaw, ih, Finset.prod_range_succ']
    simp only [pow_zero, pow_one, Nat.mul_one, square_power]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    rw [pow_succ']
    ring

def EntryRep (a : Entry) (P : ℝ[X]) (m : ℕ) : Prop :=
  Lower a.lower P ∧ a.mass = m

lemma unit_rep : EntryRep unitEntry (1 : ℝ[X]) 1 := ⟨unit_lower,rfl⟩

/-- Every entry of the *existing* jumpTable is sound. No call to a
second evaluator is needed to certify any accumulated factor. -/
theorem jumpTable_entry (D f n q w i : ℕ) (a : Entry) (P : ℝ[X]) (m : ℕ)
    (ha : EntryRep a P m) (hm : P.eval 1 = 1) (hq : 0 < q) (hi : i < f) :
    EntryRep ((jumpTable (CentralPackedEngine.mask D) f n q w a).getD i unitEntry)
      (P*chainLaw (i+1) n q w) (m*chainMass (i+1) n q) := by
  induction f generalizing n q w i a P m with
  | zero => omega
  | succ f ih =>
    let e : Entry := ⟨mulFloor (CentralPackedEngine.mask D) a.lower (bernoulli n q w),
      a.mass*(n+q)⟩
    have he : EntryRep e (P*bernLaw n q w) (m*(n+q)) :=
      ⟨mulFloor_lower D _ _ _ _ ha.1 (bernoulli_lower n q w hq) hm.le
        (bernLaw_mass n q w hq).le, by simp [e,ha.2]⟩
    have heMass : (P*bernLaw n q w).eval 1 = 1 := by
      rw [Polynomial.eval_mul,hm,bernLaw_mass _ _ _ hq,one_mul]
    cases i with
    | zero =>
      simpa only [jumpTable, List.getD_cons_zero, chainLaw, chainMass,
        mul_one] using he
    | succ i =>
      have hh := ih (n*n) (q*q) (2*w) i e (P*bernLaw n q w) (m*(n+q))
        he heMass (by positivity) (by omega)
      simpa only [jumpTable, List.getD_cons_succ, chainLaw, chainMass,
        mul_assoc] using hh

lemma normAt_prod (s : Finset ℕ) (F : ℕ → ℤ[X]) (z : ℝ)
    (hF : ∀ i ∈ s, 0 < mass z (F i)) :
    normAt (∏ i ∈ s,F i) z = ∏ i ∈ s,normAt (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normAt,tiltedPoly]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, normAt_mul]
    · rw [ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
    · exact hF a (Finset.mem_insert_self _ _)
    · rw [map_prod]
      exact Finset.prod_pos (fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma normalized_power_bit (n q w e : ℕ) (hq : 0 < q) :
    (normAt (1+X^e : ℤ[X]) ((n:ℝ)/(q:ℝ))).comp (X^w) =
      bernLaw (n^e) (q^e) (w*e) := by
  rw [bernLaw_norm _ _ _ (by positivity)]
  have he : ((n^e : ℕ):ℝ)/((q^e : ℕ):ℝ) = ((n:ℝ)/(q:ℝ))^e := by
    push_cast
    rw [div_pow]
  rw [he]
  have ht : (1+X^e : ℤ[X]) = (1+X : ℤ[X]).comp (X^e) := by simp
  rw [ht]
  unfold normAt
  rw [tiltedPoly_comp_X_pow, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
    Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
  have hm : mass ((n:ℝ)/(q:ℝ)) ((1+X : ℤ[X]).comp (X^e)) =
      mass (((n:ℝ)/(q:ℝ))^e) (1+X : ℤ[X]) := by
    simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
      map_add, map_one, map_pow, mass_X]
  rw [hm]

theorem actual_jump_chain (m n q w : ℕ) (hm : 0 < m) (hq : 0 < q) :
    chainLaw (padicValNat 2 m+1) (n*n) (q*q) (2*w) = jumpLaw m n q w ∧
    chainMass (padicValNat 2 m+1) (n*n) (q*q) = carryMass (carryLength (m-1)) n q := by
  have he : m-1+1=m := by omega
  constructor
  · rw [jumpLaw, jump_carry_product, he, normAt_prod]
    · rw [Polynomial.prod_comp, chainLaw_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [normalized_power_bit _ _ _ _ hq, square_power, square_power]
      congr 1
      rw [pow_succ']
      ring
    · intro i _
      simp only [map_add, map_one, map_pow, mass_X]
      positivity
  · simp only [chainMass_prod, carryMass, carryLength, he, square_power]

theorem jump_entries (D f n q w m : ℕ) (hm : 0 < m)
    (hq : 0 < q) (hi : padicValNat 2 m < f) :
    EntryRep ((jumpTable (CentralPackedEngine.mask D) f (n*n) (q*q)
      (2*w) unitEntry).getD (padicValNat 2 m) unitEntry)
      (jumpLaw m n q w) (carryMass (carryLength (m-1)) n q) := by
  have h := jumpTable_entry D f (n*n) (q*q) (2*w) (padicValNat 2 m)
    unitEntry 1 1 unit_rep (by simp) (by positivity) hi
  have he := actual_jump_chain m n q w hm hq
  simpa only [one_mul, he.1, he.2] using h

end Swarm.BBFM7.CentralPackedTable

#print axioms Swarm.BBFM7.CentralPackedTable.bernoulli_lower
#print axioms Swarm.BBFM7.CentralPackedTable.rowLaw_step
#print axioms Swarm.BBFM7.CentralPackedTable.jump_entries
