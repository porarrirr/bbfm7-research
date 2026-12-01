import Swarm.Contributions.BBFM7CentralPackedTable

/-!
Shared table invariant for the actual #372 fold. The scalar masses and
lower polynomial approximants are tracked together. This is independent
of the number or location of the accepted coefficient certificates.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.SourcePathKernel

namespace Swarm.BBFM7.CentralPackedTable

open Swarm.BBFM7.CentralPackedEngine
open Swarm.BBFM7.CentralPackedDigits (Lower)
open Swarm.BBFM7.CentralPackedEnvelope (floor_ratio_le lower_mixture)
open Swarm.BBFM7.CentralHomogeneousMass

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

local notation "S" => CentralPackedEngine.scale

lemma mulFloor_eq (D x y : ℕ) :
    CentralPackedEngine.mulFloor (CentralPackedEngine.mask D) x y =
      CentralPackedReplay.floorPacked 161 80 (D+1) (x*y) := by
  rw [CentralPackedEngine.mulFloor,mask_eq]
  rfl

lemma padic_lt_fuel (m f : ℕ) (hm : 0 < m) (hf : m < 2^f) :
    padicValNat 2 m < f := by
  have hd : 2^(padicValNat 2 m) ∣ m := by
    first
    | exact pow_padicValNat_dvd
    | exact pow_padicValNat_dvd 2 m
    | exact pow_padicValNat_dvd (p := 2) (n := m)
  have hl := Nat.le_of_dvd hm hd
  by_contra! hn
  have hp : (2:ℕ)^f ≤ 2^(padicValNat 2 m) :=
    Nat.pow_le_pow_right (by decide) hn
  omega

structure TableRep (T : Table) (M n q w : ℕ) : Prop where
  top_eq : T.top = M
  row_rep : ∀ i ≤ M, EntryRep (T.row i) (rowLaw i n q w) (homEven i n q)
  jump_rep : ∀ i, 0 < i → i ≤ M →
    EntryRep (T.jumpAt i) (jumpLaw i n q w) (carryMass (carryLength (i-1)) n q)

structure AccRep (a : Acc) (m n q w : ℕ) : Prop where
  row_rep : ∀ i ≤ m, EntryRep (a.revRows.getD (m-i) unitEntry)
    (rowLaw i n q w) (homEven i n q)
  bin_rep : Lower a.bin (bernLaw n q w^(2*m))
  bin_mass : a.binMass = (n+q)^(2*m)

lemma accInit_rep (n q w : ℕ) :
    AccRep (⟨[unitEntry],S,1⟩ : Acc) 0 n q w := by
  constructor
  · intro i hi
    have he : i=0 := by omega
    subst i
    simpa [rowLaw_zero, homEven] using unit_rep
  · simpa using unit_lower
  · simp

theorem rowStep_rep (D n q w pair m : ℕ) (sub : Table) (js : List Entry)
    (a : Acc) (hq : 0 < q) (ha : AccRep a m n q w)
    (hpair : Lower pair (bernLaw n q w^2))
    (hchild : EntryRep (sub.row ((m+1)/2))
      (rowLaw ((m+1)/2) (n*n) (q*q) (2*w))
      (homEven ((m+1)/2) (n*n) (q*q)))
    (hjump : EntryRep (js.getD (padicValNat 2 (m+1)) unitEntry)
      (jumpLaw (m+1) n q w) (carryMass (carryLength m) n q)) :
    AccRep (rowStep (CentralPackedEngine.mask D) n q pair sub js a (m+1))
      (m+1) n q w := by
  let K := CentralPackedEngine.mask D
  let prev := a.revRows.headD unitEntry
  let child := sub.row ((m+1)/2)
  let j := js.getD (padicValNat 2 (m+1)) unitEntry
  let bin := mulFloor K a.bin pair
  let bm := a.binMass*(n+q)^2
  let left := prev.mass*j.mass
  let right := bm*child.mass
  let em := left+right
  let p := mulFloor K (mulFloor K prev.lower j.lower) (S*left/em) +
    mulFloor K (mulFloor K bin child.lower) (S*right/em)
  have hp : EntryRep prev (rowLaw m n q w) (homEven m n q) := by
    simpa [prev,List.headD_eq_getD] using ha.row_rep m le_rfl
  have hbin : Lower bin (bernLaw n q w^(2*(m+1))) := by
    have hb := mulFloor_lower D a.bin pair _ _ ha.bin_rep hpair
      (by rw [Polynomial.eval_pow,bernLaw_mass _ _ _ hq,one_pow])
      (by rw [Polynomial.eval_pow,bernLaw_mass _ _ _ hq,one_pow])
    rw [← pow_add, show 2*m+2=2*(m+1) by omega] at hb
    exact hb
  have hbm : bm = (n+q)^(2*(m+1)) := by
    dsimp [bm]
    rw [ha.bin_mass, ← pow_add, show 2*m+2=2*(m+1) by omega]
  have hleft : left = leftMass m n q := by
    dsimp [left,leftMass]
    rw [hp.2,hjump.2,Nat.mul_comm]
  have hright : right = rightMass m n q := by
    dsimp [right,rightMass]
    rw [hbm,hchild.2]
  have hem : em = homEven (m+1) n q := by
    dsimp [em]
    rw [hleft,hright,homogeneous_sum]
  have hempos : 0 < em := hem ▸ homEven_pos (m+1) n q hq
  let P := rowLaw m n q w*jumpLaw (m+1) n q w
  let Q := bernLaw n q w^(2*(m+1))*rowLaw ((m+1)/2) (n*n) (q*q) (2*w)
  have hP : P.eval 1 = 1 := by
    simp only [P,Polynomial.eval_mul,rowLaw_mass _ _ _ _ hq,
      jumpLaw_mass _ _ _ _ hq,one_mul]
  have hQ : Q.eval 1 = 1 := by
    simp only [Q,Polynomial.eval_mul,Polynomial.eval_pow,
      bernLaw_mass _ _ _ hq,rowLaw_mass _ _ _ _ (by positivity : 0 < q*q),
      one_pow,one_mul]
  have hpl : Lower (mulFloor K prev.lower j.lower) P :=
    mulFloor_lower D _ _ _ _ hp.1 hjump.1 (rowLaw_mass _ _ _ _ hq).le
      (jumpLaw_mass _ _ _ _ hq).le
  have hqr : Lower (mulFloor K bin child.lower) Q :=
    mulFloor_lower D _ _ _ _ hbin hchild.1
      (by rw [Polynomial.eval_pow,bernLaw_mass _ _ _ hq,one_pow])
      (rowLaw_mass _ _ _ _ (by positivity : 0 < q*q)).le
  have hel : (left:ℝ)/(em:ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hempos)).2
    have h : left ≤ em := by dsimp [em]; omega
    simpa using (show (left:ℝ) ≤ (em:ℝ) by exact_mod_cast h)
  have her : (right:ℝ)/(em:ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hempos)).2
    have h : right ≤ em := by dsimp [em]; omega
    simpa using (show (right:ℝ) ≤ (em:ℝ) by exact_mod_cast h)
  have hnew := lower_mixture (D+1) (mulFloor K prev.lower j.lower)
    (mulFloor K bin child.lower) (S*left/em) (S*right/em) P Q
    ((left:ℝ)/(em:ℝ)) ((right:ℝ)/(em:ℝ))
    hpl hqr hP.le hQ.le (by positivity) hel (by positivity) her
    (floor_ratio_le left em hempos) (floor_ratio_le right em hempos)
  rw [← mulFloor_eq, ← mulFloor_eq] at hnew
  rw [hleft,hright,hem] at hnew
  have hpnew : Lower p (rowLaw (m+1) n q w) := by
    -- Keep the executable p definition fixed; only its semantic polynomial
    -- is rewritten by the exact homogeneous source identity.
    rw [rowLaw_step m n q w hq]
    change Lower p (C ((leftMass m n q:ℝ)/(homEven (m+1) n q:ℝ))*P+
      C ((rightMass m n q:ℝ)/(homEven (m+1) n q:ℝ))*Q)
    have hh : Lower p (C ((left:ℝ)/(em:ℝ))*P+C ((right:ℝ)/(em:ℝ))*Q) := by
      -- Repeat the exact rounding lemma with the local scalar names, so the
      -- packed arithmetic expression is definitionally identical.
      simpa only [p,K,mulFloor_eq] using
        (lower_mixture (D+1) (mulFloor K prev.lower j.lower)
          (mulFloor K bin child.lower) (S*left/em) (S*right/em) P Q
          ((left:ℝ)/(em:ℝ)) ((right:ℝ)/(em:ℝ))
          hpl hqr hP.le hQ.le (by positivity) hel (by positivity) her
          (floor_ratio_le left em hempos) (floor_ratio_le right em hempos))
    simpa only [hleft,hright,hem] using hh
  have hstep : rowStep K n q pair sub js a (m+1) =
      ⟨⟨p,em⟩::a.revRows,bin,bm⟩ := rfl
  rw [hstep]
  constructor
  · intro i hi
    by_cases he : i=m+1
    · subst i
      simpa only [Nat.sub_self,List.getD_cons_zero] using
        (show EntryRep ⟨p,em⟩ (rowLaw (m+1) n q w) (homEven (m+1) n q) from ⟨hpnew,hem⟩)
    · have hle : i ≤ m := by omega
      have hn : m+1-i = (m-i)+1 := by omega
      rw [hn,List.getD_cons_succ]
      exact ha.row_rep i hle
  · exact hbin
  · exact hbm

/-- Fold exactly the executable sequence of row steps. -/
def accAt (K n q pair : ℕ) (sub : Table) (js : List Entry) (M : ℕ) : Acc :=
  (List.range M).foldl (fun a m => rowStep K n q pair sub js a (m+1))
    (⟨[unitEntry],S,1⟩ : Acc)

lemma accAt_succ (K n q pair : ℕ) (sub : Table) (js : List Entry) (m : ℕ) :
    accAt K n q pair sub js (m+1) =
      rowStep K n q pair sub js (accAt K n q pair sub js m) (m+1) := by
  simp [accAt,List.range_succ,List.foldl_append]

theorem accAt_rep (D n q w pair M : ℕ) (sub : Table) (js : List Entry)
    (hq : 0 < q) (hpair : Lower pair (bernLaw n q w^2))
    (hchild : ∀ i ≤ M/2, EntryRep (sub.row i)
      (rowLaw i (n*n) (q*q) (2*w)) (homEven i (n*n) (q*q)))
    (hjumps : ∀ i, 0 < i → i ≤ M →
      EntryRep (js.getD (padicValNat 2 i) unitEntry)
        (jumpLaw i n q w) (carryMass (carryLength (i-1)) n q)) :
    AccRep (accAt (CentralPackedEngine.mask D) n q pair sub js M) M n q w := by
  induction M with
  | zero => exact accInit_rep n q w
  | succ M ih =>
    rw [accAt_succ]
    apply rowStep_rep D n q w pair M sub js _ hq
    · apply ih
      · intro i hi
        exact hchild i (by omega)
      · intro i hi hle
        exact hjumps i hi (by omega)
    · exact hpair
    · exact hchild ((M+1)/2) le_rfl
    · simpa only [Nat.add_sub_cancel] using hjumps (M+1) (by omega) le_rfl

lemma zero_table_rep (n q w : ℕ) :
    TableRep ⟨0,[unitEntry],[]⟩ 0 n q w := by
  constructor
  · rfl
  · intro i hi
    have he : i=0 := by omega
    subst i
    simpa [Table.row,rowLaw_zero,homEven] using unit_rep
  · intro i hi hle
    omega

/-- Soundness of the actual nested shared table, including finite fuel,
dyadic child stride, carry lookup, binomial accumulation and both exact
homogeneous mixture weights. The mask is allowed to truncate: the
coefficientwise lower property is preserved under any truncation. -/
theorem rows_rep (D f M n q w : ℕ) (hq : 0 < q) (hM : M < 2^f) :
    TableRep (rows (CentralPackedEngine.mask D) f M n q w) M n q w := by
  induction f generalizing M n q w with
  | zero =>
    have he : M=0 := by norm_num at hM; omega
    subst M
    exact zero_table_rep n q w
  | succ f ih =>
    by_cases h0 : M=0
    · subst M
      simpa [rows] using zero_table_rep n q w
    let K := CentralPackedEngine.mask D
    let sub := rows K f (M/2) (n*n) (q*q) (2*w)
    let js := jumpTable K (f+1) (n*n) (q*q) (2*w) unitEntry
    let b := bernoulli n q w
    let pair := mulFloor K b b
    let a := accAt K n q pair sub js M
    have hsub : TableRep sub (M/2) (n*n) (q*q) (2*w) := by
      apply ih _ _ _ _ (by positivity)
      rw [pow_succ] at hM
      omega
    have hjumps (i : ℕ) (hi : 0 < i) (hle : i ≤ M) :
        EntryRep (js.getD (padicValNat 2 i) unitEntry)
          (jumpLaw i n q w) (carryMass (carryLength (i-1)) n q) :=
      jump_entries D (f+1) n q w i hi hq (padic_lt_fuel i (f+1) hi (hle.trans_lt hM))
    have hpair : Lower pair (bernLaw n q w^2) := by
      simpa only [pow_two] using mulFloor_lower D b b _ _
        (bernoulli_lower n q w hq) (bernoulli_lower n q w hq)
        (bernLaw_mass _ _ _ hq).le (bernLaw_mass _ _ _ hq).le
    have ha : AccRep a M n q w :=
      accAt_rep D n q w pair M sub js hq hpair hsub.row_rep hjumps
    have he : rows K (f+1) M n q w = ⟨M,a.revRows,js⟩ := by
      simp only [rows,if_neg h0]
      rfl
    rw [he]
    exact ⟨rfl,ha.row_rep,hjumps⟩

end Swarm.BBFM7.CentralPackedTable

#print axioms Swarm.BBFM7.CentralPackedTable.rowStep_rep
#print axioms Swarm.BBFM7.CentralPackedTable.rows_rep
