import Swarm.Contributions.BBFM7ShiftStreamCompare
import BBFM.Binary.Results

/-!
Executable array operations for the finite certificate. Store the entire
coefficient array rather than a reflected half: this makes the connection
to the original integer polynomial and its zero tail direct. The per-entry
proof witnesses are not stored by the executable checker.
-/

open Polynomial

namespace Swarm.BBFM7.ShiftStream

def mzero : Mantissa := ⟨0,0⟩

def arrRead (xs : Array Mantissa) (k : ℕ) : Mantissa :=
  xs[k]?.getD mzero

theorem arrRead_out (xs : Array Mantissa) (k : ℕ) (h : xs.size ≤ k) :
    arrRead xs k = mzero := by
  simp [arrRead, Array.getElem?_eq_none h]


theorem arrRead_toList (xs : Array Mantissa) (k : ℕ) :
    arrRead xs k = xs.toList[k]?.getD mzero := by
  simp [arrRead]

theorem zipWith_addDown_getD (as bs : List Mantissa) (hlen : as.length = bs.length) (k : ℕ) :
    (List.zipWith addDown as bs)[k]?.getD mzero =
      addDown (as[k]?.getD mzero) (bs[k]?.getD mzero) := by
  induction as generalizing bs k with
  | nil =>
    cases bs with
    | nil => simp; rfl
    | cons b bs => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ k => exact ih bs (by simpa using hlen) k

theorem map_doubleExact_getD (as : List Mantissa) (k : ℕ) :
    (as.map doubleExact)[k]?.getD mzero = doubleExact (as[k]?.getD mzero) := by
  rw [List.getElem?_map]
  cases as[k]? <;> rfl

theorem list_pad_right (as : List Mantissa) (w k : ℕ) :
    ((as ++ List.replicate w mzero)[k]?).getD mzero = as[k]?.getD mzero := by
  rw [List.getElem?_append]
  by_cases hk : k < as.length
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk]
    have ho : as[k]? = none := List.getElem?_eq_none (by omega)
    rw [ho, List.getElem?_replicate]
    by_cases hr : k-as.length < w <;> simp [hr]

theorem arrRead_ofFn {n : ℕ} (f : Fin n → Mantissa) (k : ℕ) :
    arrRead (Array.ofFn f) k = if h : k < n then f ⟨k,h⟩ else mzero := by
  rw [arrRead, Array.getElem?_ofFn]
  split <;> rfl

def shiftRead (xs : Array Mantissa) (w k : ℕ) : Mantissa :=
  if w ≤ k then arrRead xs (k-w) else mzero

theorem list_shift (xs : Array Mantissa) (w k : ℕ) :
    ((List.replicate w mzero ++ xs.toList)[k]?).getD mzero = shiftRead xs w k := by
  rw [List.getElem?_append, List.getElem?_replicate, List.length_replicate]
  unfold shiftRead
  rw [arrRead_toList]
  by_cases hw : w ≤ k
  · rw [ite_eq_left hw]
    have hkw : ¬ k < w := by omega
    rw [ite_eq_right hkw]
  · rw [ite_eq_right hw]
    have hk : k < w := by omega
    simp [hk]

theorem list_shift_pad (xs : Array Mantissa) (w z k : ℕ) :
    (((List.replicate w mzero ++ xs.toList) ++ List.replicate z mzero)[k]?).getD mzero =
      shiftRead xs w k := by
  rw [list_pad_right, list_shift]

/-- Zero padding used by the kernel-reducible list operations. -/
def zeros (n : ℕ) : List Mantissa := List.replicate n mzero

/-- Multiply by 1 + X^w, where w is the actual exponent. -/
def pairArray (xs : Array Mantissa) (w : ℕ) : Array Mantissa :=
  ⟨List.zipWith addDown (xs.toList ++ zeros w) (zeros w ++ xs.toList)⟩

/-- Multiply by (1 + X^w)^2, in the same two-addition order as #160. -/
def squareArray (xs : Array Mantissa) (w : ℕ) : Array Mantissa :=
  ⟨List.zipWith addDown
    (List.zipWith addDown (xs.toList ++ zeros (2*w)) (zeros (2*w) ++ xs.toList))
    ((zeros w ++ xs.toList ++ zeros w).map doubleExact)⟩

def sumArray (xs ys : Array Mantissa) : Array Mantissa :=
  let n := max xs.size ys.size
  ⟨List.zipWith addDown (xs.toList ++ zeros (n-xs.size))
    (ys.toList ++ zeros (n-ys.size))⟩

theorem arrRead_pair (xs : Array Mantissa) (w k : ℕ) :
    arrRead (pairArray xs w) k =
      addDown (arrRead xs k) (shiftRead xs w k) := by
  unfold pairArray zeros
  rw [arrRead_toList]
  rw [zipWith_addDown_getD _ _ (by simp; omega) k,
    list_pad_right, list_shift, ← arrRead_toList]

theorem arrRead_square (xs : Array Mantissa) (w k : ℕ) :
    arrRead (squareArray xs w) k =
      addDown (addDown (arrRead xs k) (shiftRead xs (2*w) k))
        (doubleExact (shiftRead xs w k)) := by
  unfold squareArray zeros
  rw [arrRead_toList]
  rw [zipWith_addDown_getD _ _ (by simp; omega) k,
    zipWith_addDown_getD _ _ (by simp; omega) k,
    map_doubleExact_getD, list_pad_right, list_shift, list_shift_pad, ← arrRead_toList]

theorem arrRead_sum (xs ys : Array Mantissa) (k : ℕ) :
    arrRead (sumArray xs ys) k = addDown (arrRead xs k) (arrRead ys k) := by
  unfold sumArray zeros
  rw [arrRead_toList]
  rw [zipWith_addDown_getD _ _ (by simp) k,
    list_pad_right, list_pad_right, ← arrRead_toList, ← arrRead_toList]

structure RowState where
  data : Array Mantissa
  depth : ℕ

def RowState.Rep (s : RowState) (p : ℤ[X]) : Prop :=
  ∀ k : ℕ, ∃ t : Expr, t.eval = arrRead s.data k ∧
    (t.exactValue : ℤ) = p.coeff k ∧ t.depth ≤ s.depth

def RowState.init : RowState := ⟨#[⟨1,0⟩],0⟩

def RowState.pair (s : RowState) (w : ℕ) : RowState :=
  ⟨pairArray s.data w, s.depth+1⟩

def RowState.square (s : RowState) (w : ℕ) : RowState :=
  ⟨squareArray s.data w, s.depth+2⟩

def RowState.sum (s t : RowState) : RowState :=
  ⟨sumArray s.data t.data, max s.depth t.depth+1⟩

theorem RowState.init_rep : RowState.init.Rep 1 := by
  intro k
  cases k with
  | zero =>
    exact ⟨.one, rfl, by simp [Expr.exactValue], by decide⟩
  | succ k =>
    refine ⟨.zero, ?_, ?_, Nat.zero_le _⟩
    · rw [arrRead_out _ _ (by simp [RowState.init])]
      rfl
    · simp [Expr.exactValue, coeff_one]

theorem RowState.shift_rep (s : RowState) (p : ℤ[X]) (h : s.Rep p) (w k : ℕ) :
    ∃ t : Expr, t.eval = shiftRead s.data w k ∧
      (t.exactValue : ℤ) = (X^w*p).coeff k ∧ t.depth ≤ s.depth := by
  rw [coeff_X_pow_mul']
  by_cases hk : w ≤ k
  · simpa only [shiftRead, ite_eq_left hk] using h (k-w)
  · refine ⟨.zero, ?_, ?_, Nat.zero_le _⟩
    · simp [Expr.eval, shiftRead, hk, mzero]
    · simp [Expr.exactValue, hk]

theorem RowState.pair_rep (s : RowState) (p : ℤ[X]) (h : s.Rep p) (w : ℕ) :
    (s.pair w).Rep ((1+X^w)*p) := by
  intro k
  obtain ⟨t, ht, ht', hd⟩ := h k
  obtain ⟨u, hu, hu', he⟩ := s.shift_rep p h w k
  refine ⟨.plus t u, ?_, ?_, ?_⟩
  · change addDown t.eval u.eval = arrRead (pairArray s.data w) k
    rw [arrRead_pair, ht, hu]
  · change ((t.exactValue+u.exactValue : ℕ):ℤ) = ((1+X^w)*p).coeff k
    rw [Nat.cast_add, ht', hu', add_mul, one_mul, coeff_add]
  · change max t.depth u.depth+1 ≤ s.depth+1
    exact Nat.add_le_add_right (max_le_iff.mpr ⟨hd,he⟩) 1

theorem RowState.square_rep (s : RowState) (p : ℤ[X]) (h : s.Rep p) (w : ℕ) :
    (s.square w).Rep ((1+X^w)^2*p) := by
  intro k
  obtain ⟨t, ht, ht', hd⟩ := h k
  obtain ⟨u, hu, hu', he⟩ := s.shift_rep p h (2*w) k
  obtain ⟨v, hv, hv', hf⟩ := s.shift_rep p h w k
  refine ⟨.plus (.plus t u) (.twice v), ?_, ?_, ?_⟩
  · change addDown (addDown t.eval u.eval) (doubleExact v.eval) =
      arrRead (squareArray s.data w) k
    rw [arrRead_square, ht, hu, hv]
  · have hp : (1+X^w)^2*p = p+X^(2*w)*p+2*(X^w*p) := by
      rw [Nat.mul_comm 2 w, pow_mul]
      ring
    change (((t.exactValue+u.exactValue)+2*v.exactValue : ℕ):ℤ) =
      ((1+X^w)^2*p).coeff k
    rw [hp, coeff_add, coeff_add, coeff_ofNat_mul]
    push_cast
    rw [ht', hu', hv']
  · change max (max t.depth u.depth+1) v.depth+1 ≤ s.depth+2
    have hm : max t.depth u.depth ≤ s.depth := max_le_iff.mpr ⟨hd,he⟩
    have hm' : max (max t.depth u.depth+1) v.depth ≤ s.depth+1 :=
      max_le_iff.mpr ⟨by omega, by omega⟩
    omega

theorem RowState.sum_rep (s t : RowState) (p q : ℤ[X])
    (hs : s.Rep p) (ht : t.Rep q) : (s.sum t).Rep (p+q) := by
  intro k
  obtain ⟨u, hu, hu', hd⟩ := hs k
  obtain ⟨v, hv, hv', he⟩ := ht k
  refine ⟨.plus u v, ?_, ?_, ?_⟩
  · change addDown u.eval v.eval = arrRead (sumArray s.data t.data) k
    rw [arrRead_sum, hu, hv]
  · change ((u.exactValue+v.exactValue : ℕ):ℤ) = (p+q).coeff k
    rw [Nat.cast_add, hu', hv', coeff_add]
  · change max u.depth v.depth+1 ≤ max s.depth t.depth+1
    exact Nat.add_le_add_right (max_le_iff.mpr
      ⟨hd.trans (le_max_left _ _), he.trans (le_max_right _ _)⟩) 1

theorem RowState.coeff_out (s : RowState) (p : ℤ[X]) (h : s.Rep p)
    (k : ℕ) (hk : s.data.size ≤ k) : p.coeff k = 0 := by
  obtain ⟨t, ht, ht', _⟩ := h k
  rw [arrRead_out _ _ hk] at ht
  have he : t.eval.e = 0 := by rw [ht]; rfl
  have hv := t.eval_zero_exp_exact he
  rw [ht] at hv
  have hz : t.exactValue = 0 := hv.symm
  rw [← ht', hz]
  rfl

/-- The exact-row flag is determined only by actual array entries; the
zero tail has exponent zero by construction. -/
def RowState.exactFlag (s : RowState) : Bool :=
  (List.range s.data.size).all fun k => (arrRead s.data k).e == 0

theorem RowState.exactFlag_sound (s : RowState) (h : s.exactFlag = true) (k : ℕ) :
    (arrRead s.data k).e = 0 := by
  by_cases hk : k < s.data.size
  · unfold RowState.exactFlag at h
    have hh := List.all_eq_true.mp h k (List.mem_range.mpr hk)
    simpa using hh
  · rw [arrRead_out _ _ (by omega)]
    rfl

def RowState.check (s : RowState) : Bool :=
  let exactRow := s.exactFlag
  decide (s.depth ≤ 2^23) &&
    (List.range s.data.size).all (fun k =>
      if k = 0 then true else
        goodTriple (arrRead s.data (k-1)) (arrRead s.data k)
          (arrRead s.data (k+1)) exactRow)

/-- A successful executable row check gives the original polynomial
inequality at every index, including all indices outside the array. -/
theorem RowState.check_sound (s : RowState) (p : ℤ[X]) (hrep : s.Rep p)
    (hc : s.check = true) (k : ℕ) (hk : 1 ≤ k) :
    p.coeff (k-1)*p.coeff (k+1) ≤ (p.coeff k)^2 := by
  by_cases hi : k < s.data.size
  · unfold RowState.check at hc
    have hparts := Bool.and_eq_true_iff.mp hc
    have hd : s.depth ≤ 2^23 := of_decide_eq_true hparts.1
    have hg := List.all_eq_true.mp hparts.2 k (List.mem_range.mpr hi)
    have hn : k ≠ 0 := by omega
    simp only [ite_eq_right hn] at hg
    obtain ⟨l, hl, hl', hld⟩ := hrep (k-1)
    obtain ⟨a, ha, ha', _⟩ := hrep k
    obtain ⟨r, hr, hr', hrd⟩ := hrep (k+1)
    have hex : s.exactFlag = true → l.eval.e = 0 ∧ a.eval.e = 0 ∧ r.eval.e = 0 := by
      intro he
      rw [hl,ha,hr]
      exact ⟨s.exactFlag_sound he _, s.exactFlag_sound he _, s.exactFlag_sound he _⟩
    have ht := goodTriple_sound l a r s.exactFlag (hld.trans hd) (hrd.trans hd)
      hex (by simpa only [hl,ha,hr] using hg)
    have hz : (l.exactValue : ℤ)*(r.exactValue : ℤ) ≤ (a.exactValue : ℤ)^2 := by
      exact_mod_cast ht
    simpa only [hl',ha',hr'] using hz
  · rw [s.coeff_out p hrep (k+1) (by omega), mul_zero]
    positivity

end Swarm.BBFM7.ShiftStream

#print axioms Swarm.BBFM7.ShiftStream.RowState.check_sound
