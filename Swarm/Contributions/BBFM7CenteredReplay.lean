import Swarm.Contributions.BBFM7ShiftStreamReplay
import Swarm.Contributions.BBFM7StructuralReduction

/-!
Reflected half-array storage for the finite bridge. The reference
full-array replay is #179; the new executable path does not expand
half arrays, except for an explicitly sound fallback. All reflections
are proved for the actual directed arithmetic, not just exact values.
-/

open Polynomial BinaryResearch
namespace Swarm.BBFM7.CenteredReplay
open Swarm.BBFM7.ShiftStream

theorem addDown_swap (x y : Mantissa) : addDown x y = addDown y x := by
  by_cases he : x.e = y.e
  · cases x with
    | mk a e =>
      cases y with
      | mk b f =>
        change e = f at he
        subst f
        simp [addDown, addOrdered, orderedSum, Nat.add_comm]
  · by_cases h : y.e ≤ x.e
    · have h' : ¬ x.e ≤ y.e := by omega
      simp [addDown, h, h']
    · have h' : x.e ≤ y.e := by omega
      simp [addDown, h, h']

/-- Store coefficients from the left edge through the center. Reflection
is performed on signed indices, so no natural subtraction saturation
can turn a negative coefficient index into the constant coefficient. -/
def read (c : ℕ) (xs : Array Mantissa) (k : ℤ) : Mantissa :=
  if k < 0 ∨ 2*(c:ℤ) < k then mzero
  else arrRead xs (min k (2*(c:ℤ)-k)).toNat

theorem read_out (c : ℕ) (xs : Array Mantissa) (k : ℤ)
    (h : k < 0 ∨ 2*(c:ℤ) < k) : read c xs k = mzero := by
  simp [read, h]

theorem read_reflect (c : ℕ) (xs : Array Mantissa) (k : ℤ) :
    read c xs (2*(c:ℤ)-k) = read c xs k := by
  have h : (2*(c:ℤ)-k < 0 ∨ 2*(c:ℤ) < 2*(c:ℤ)-k) ↔
      (k < 0 ∨ 2*(c:ℤ) < k) := by omega
  unfold read
  simp only [h, show 2*(c:ℤ)-(2*(c:ℤ)-k) = k by ring, min_comm]

def build (c : ℕ) (f : ℤ → Mantissa) : Array Mantissa :=
  Array.ofFn fun k : Fin (c+1) => f (k.val:ℤ)

/-- Every signed index of a symmetric, zero-extended function is
recovered by the newly constructed half array. -/
theorem read_build (c : ℕ) (f : ℤ → Mantissa)
    (hs : ∀ k : ℤ, f (2*(c:ℤ)-k) = f k)
    (hz : ∀ k : ℤ, (k < 0 ∨ 2*(c:ℤ) < k) → f k = mzero)
    (k : ℤ) : read c (build c f) k = f k := by
  by_cases hout : k < 0 ∨ 2*(c:ℤ) < k
  · rw [read_out _ _ _ hout, hz k hout]
  · have hk0 : 0 ≤ k := by omega
    have hk2 : k ≤ 2*(c:ℤ) := by omega
    by_cases hk : k ≤ (c:ℤ)
    · have hmin : min k (2*(c:ℤ)-k) = k := min_eq_left (by omega)
      have hidx : k.toNat < c+1 := by omega
      simp only [read, hout, ↓reduceIte, hmin, build, arrRead_ofFn, hidx, ↓reduceDIte]
      rw [Int.toNat_of_nonneg hk0]
    · let j : ℤ := 2*(c:ℤ)-k
      have hj0 : 0 ≤ j := by dsimp [j]; omega
      have hjc : j ≤ (c:ℤ) := by dsimp [j]; omega
      have hmin : min k (2*(c:ℤ)-k) = j := min_eq_right (by omega)
      have hidx : j.toNat < c+1 := by omega
      simp only [read, hout, ↓reduceIte, hmin, build, arrRead_ofFn, hidx, ↓reduceDIte]
      rw [Int.toNat_of_nonneg hj0]
      exact hs k

def pairFn (c : ℕ) (xs : Array Mantissa) (w : ℕ) (k : ℤ) : Mantissa :=
  addDown (read c xs k) (read c xs (k-2*(w:ℤ)))

def squareFn (c : ℕ) (xs : Array Mantissa) (w : ℕ) (k : ℤ) : Mantissa :=
  addDown (pairFn c xs w k) (doubleExact (read c xs (k-(w:ℤ))))

theorem pairFn_reflect (c : ℕ) (xs : Array Mantissa) (w : ℕ) (k : ℤ) :
    pairFn c xs w (2*((c+w:ℕ):ℤ)-k) = pairFn c xs w k := by
  have h1 : 2*((c+w:ℕ):ℤ)-k = 2*(c:ℤ)-(k-2*(w:ℤ)) := by push_cast; ring
  unfold pairFn
  rw [h1, show 2*(c:ℤ)-(k-2*(w:ℤ))-2*(w:ℤ) = 2*(c:ℤ)-k by ring]
  rw [read_reflect c xs (k-2*(w:ℤ)), read_reflect c xs k]
  exact addDown_swap _ _

theorem pairFn_out (c : ℕ) (xs : Array Mantissa) (w : ℕ) (k : ℤ)
    (h : k < 0 ∨ 2*((c+w:ℕ):ℤ) < k) : pairFn c xs w k = mzero := by
  unfold pairFn
  rw [read_out c xs k (by omega), read_out c xs (k-2*(w:ℤ)) (by omega)]; rfl

theorem squareFn_reflect (c : ℕ) (xs : Array Mantissa) (w : ℕ) (k : ℤ) :
    squareFn c xs w (2*((c+w:ℕ):ℤ)-k) = squareFn c xs w k := by
  unfold squareFn
  rw [pairFn_reflect]
  rw [show 2*((c+w:ℕ):ℤ)-k-(w:ℤ) = 2*(c:ℤ)-(k-(w:ℤ)) by push_cast; ring,
    read_reflect]

theorem squareFn_out (c : ℕ) (xs : Array Mantissa) (w : ℕ) (k : ℤ)
    (h : k < 0 ∨ 2*((c+w:ℕ):ℤ) < k) : squareFn c xs w k = mzero := by
  unfold squareFn
  rw [pairFn_out c xs w k h, read_out c xs (k-(w:ℤ)) (by omega)]; rfl

def sumFn (c : ℕ) (xs ys : Array Mantissa) (k : ℤ) : Mantissa :=
  addDown (read c xs k) (read c ys k)

theorem sumFn_reflect (c : ℕ) (xs ys : Array Mantissa) (k : ℤ) :
    sumFn c xs ys (2*(c:ℤ)-k) = sumFn c xs ys k := by
  simp only [sumFn, read_reflect]

theorem sumFn_out (c : ℕ) (xs ys : Array Mantissa) (k : ℤ)
    (h : k < 0 ∨ 2*(c:ℤ) < k) : sumFn c xs ys k = mzero := by
  simp only [sumFn, read_out c xs k h, read_out c ys k h]; rfl

/-- Logical reference expansion. It is not evaluated by normal
half-array arithmetic. -/
def expandHalf (c : ℕ) (xs : Array Mantissa) (d : ℕ) : RowState :=
  ⟨Array.ofFn (fun k : Fin (2*c+1) => read c xs (k.val:ℤ)), d⟩

theorem expand_read (c : ℕ) (xs : Array Mantissa) (d k : ℕ) :
    arrRead (expandHalf c xs d).data k = read c xs (k:ℤ) := by
  change arrRead (Array.ofFn (fun j : Fin (2*c+1) => read c xs (j.val:ℤ))) k = _
  rw [arrRead_ofFn]
  split
  · rfl
  · rename_i hk
    exact (read_out c xs (k:ℤ) (Or.inr (by omega))).symm

theorem expand_shift (c : ℕ) (xs : Array Mantissa) (d w k : ℕ) :
    shiftRead (expandHalf c xs d).data w k = read c xs ((k:ℤ)-(w:ℤ)) := by
  by_cases hk : w ≤ k
  · simp only [shiftRead, hk, ↓reduceIte]; rw [expand_read]
    rw [show ((k-w:ℕ):ℤ) = (k:ℤ)-(w:ℤ) by omega]
  · simp only [shiftRead, hk, ↓reduceIte]; exact (read_out c xs ((k:ℤ)-(w:ℤ)) (Or.inl (by omega))).symm

theorem rep_transfer (a b : RowState) (p : ℤ[X])
    (hd : a.depth = b.depth)
    (hr : ∀ k : ℕ, arrRead a.data k = arrRead b.data k)
    (h : b.Rep p) : a.Rep p := by
  intro k
  obtain ⟨t, ht, hp, he⟩ := h k
  exact ⟨t, ht.trans (hr k).symm, hp, by omega⟩

theorem halfPair_rep (c : ℕ) (xs : Array Mantissa) (d w : ℕ) (p : ℤ[X])
    (h : (expandHalf c xs d).Rep p) :
    (expandHalf (c+w) (build (c+w) (pairFn c xs w)) (d+1)).Rep
      ((1+X^(2*w))*p) := by
  refine rep_transfer _ ((expandHalf c xs d).pair (2*w)) _ rfl ?_ ?_
  · intro k
    rw [expand_read, read_build (c+w) (pairFn c xs w)
      (pairFn_reflect c xs w) (pairFn_out c xs w)]
    change pairFn c xs w (k:ℤ) = arrRead (pairArray (expandHalf c xs d).data (2*w)) k
    rw [arrRead_pair, expand_read, expand_shift]
    simp [pairFn]
  · exact (expandHalf c xs d).pair_rep p h (2*w)

theorem halfSquare_rep (c : ℕ) (xs : Array Mantissa) (d w : ℕ) (p : ℤ[X])
    (h : (expandHalf c xs d).Rep p) :
    (expandHalf (c+w) (build (c+w) (squareFn c xs w)) (d+2)).Rep
      ((1+X^w)^2*p) := by
  refine rep_transfer _ ((expandHalf c xs d).square w) _ rfl ?_ ?_
  · intro k
    rw [expand_read, read_build (c+w) (squareFn c xs w)
      (squareFn_reflect c xs w) (squareFn_out c xs w)]
    change squareFn c xs w (k:ℤ) = arrRead (squareArray (expandHalf c xs d).data w) k
    rw [arrRead_square, expand_read, expand_shift, expand_shift]
    simp [squareFn, pairFn]
  · exact (expandHalf c xs d).square_rep p h w

theorem halfSum_rep (c : ℕ) (xs ys : Array Mantissa) (d e : ℕ) (p q : ℤ[X])
    (hp : (expandHalf c xs d).Rep p) (hq : (expandHalf c ys e).Rep q) :
    (expandHalf c (build c (sumFn c xs ys)) (max d e+1)).Rep (p+q) := by
  refine rep_transfer _ ((expandHalf c xs d).sum (expandHalf c ys e)) _ rfl ?_ ?_
  · intro k
    rw [expand_read, read_build c (sumFn c xs ys) (sumFn_reflect c xs ys) (sumFn_out c xs ys)]
    change sumFn c xs ys (k:ℤ) =
      arrRead (sumArray (expandHalf c xs d).data (expandHalf c ys e).data) k
    rw [arrRead_sum, expand_read, expand_read]; rfl
  · exact (expandHalf c xs d).sum_rep (expandHalf c ys e) p q hp hq

/-- Total executable representation. A non-even pair or mismatched
sum radius falls back to the already verified full-array operations;
no unproved center-matching premise is used for soundness. -/
inductive PackedRow where
  | half (c : ℕ) (data : Array Mantissa) (depth : ℕ)
  | full (state : RowState)

def PackedRow.expand : PackedRow → RowState
  | .half c xs d => expandHalf c xs d
  | .full s => s

def PackedRow.Rep (s : PackedRow) (p : ℤ[X]) : Prop := s.expand.Rep p

def PackedRow.init : PackedRow := .half 0 #[⟨1,0⟩] 0

def PackedRow.pair (s : PackedRow) (w : ℕ) : PackedRow :=
  match s with
  | .full a => .full (a.pair w)
  | .half c xs d =>
    if 2*(w/2) = w then .half (c+w/2) (build (c+w/2) (pairFn c xs (w/2))) (d+1)
    else .full (s.expand.pair w)

def PackedRow.square (s : PackedRow) (w : ℕ) : PackedRow :=
  match s with
  | .full a => .full (a.square w)
  | .half c xs d => .half (c+w) (build (c+w) (squareFn c xs w)) (d+2)

def PackedRow.sum (s t : PackedRow) : PackedRow :=
  match s,t with
  | .half c xs d, .half e ys f =>
    if c = e then .half c (build c (sumFn c xs ys)) (max d f+1)
    else .full (s.expand.sum t.expand)
  | _,_ => .full (s.expand.sum t.expand)

theorem PackedRow.init_rep : PackedRow.init.Rep 1 := by
  apply rep_transfer _ RowState.init _ rfl
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change arrRead (expandHalf 0 #[⟨1,0⟩] 0).data (k+1) = _
      rw [expand_read, read_out _ _ _ (Or.inr (by omega)),
        arrRead_out _ _ (by simp [RowState.init])]
  · exact RowState.init_rep

theorem PackedRow.pair_rep (s : PackedRow) (p : ℤ[X]) (h : s.Rep p) (w : ℕ) :
    (s.pair w).Rep ((1+X^w)*p) := by
  cases s with
  | full a => exact a.pair_rep p h w
  | half c xs d =>
    by_cases hw : 2*(w/2) = w
    · have hh := halfPair_rep c xs d (w/2) p h
      simp only [PackedRow.pair, hw, ↓reduceIte]
      change (expandHalf (c+w/2) (build (c+w/2) (pairFn c xs (w/2))) (d+1)).Rep _
      simpa only [hw] using hh
    · simp only [PackedRow.pair, hw, ↓reduceIte]
      exact (expandHalf c xs d).pair_rep p h w

theorem PackedRow.square_rep (s : PackedRow) (p : ℤ[X]) (h : s.Rep p) (w : ℕ) :
    (s.square w).Rep ((1+X^w)^2*p) := by
  cases s with
  | full a => exact a.square_rep p h w
  | half c xs d => exact halfSquare_rep c xs d w p h

theorem PackedRow.sum_rep (s t : PackedRow) (p q : ℤ[X])
    (hs : s.Rep p) (ht : t.Rep q) : (s.sum t).Rep (p+q) := by
  cases s with
  | full a => cases t <;> exact a.sum_rep _ p q hs ht
  | half c xs d =>
    cases t with
    | full a => exact (expandHalf c xs d).sum_rep a p q hs ht
    | half e ys f =>
      by_cases he : c = e
      · subst e
        simpa only [PackedRow.sum, ↓reduceIte, PackedRow.Rep, PackedRow.expand] using
          halfSum_rep c xs ys d f p q hs ht
      · simp only [PackedRow.sum, he, ↓reduceIte]
        exact (expandHalf c xs d).sum_rep (expandHalf e ys f) p q hs ht

def applyMask (op : MaskOp) (s : PackedRow) : PackedRow :=
  match op with
  | .pair w => s.pair w
  | .square w => s.square w

theorem applyMask_rep (op : MaskOp) (s : PackedRow) (p : ℤ[X]) (h : s.Rep p) :
    (applyMask op s).Rep (op.poly*p) := by
  cases op with
  | pair w => exact s.pair_rep p h w
  | square w => exact s.square_rep p h w

def applyMasks : List MaskOp → PackedRow → PackedRow
  | [],s => s
  | op::ops,s => applyMasks ops (applyMask op s)

theorem applyMasks_rep (ops : List MaskOp) (s : PackedRow) (p : ℤ[X]) (h : s.Rep p) :
    (applyMasks ops s).Rep (opsPoly ops*p) := by
  induction ops generalizing s p with
  | nil => simpa [applyMasks, opsPoly] using h
  | cons op ops ih =>
    have hh := ih (applyMask op s) (op.poly*p) (applyMask_rep op s p h)
    change (applyMasks ops (applyMask op s)).Rep ((op.poly*opsPoly ops)*p)
    rw [show (op.poly*opsPoly ops)*p = opsPoly ops*(op.poly*p) by ring]
    exact hh

def maskPass (s : PackedRow) (r m : ℕ) : PackedRow :=
  applyMasks (maskOps r m 1) s

theorem maskPass_rep (s : PackedRow) (r m : ℕ) (h : s.Rep (row r m)) :
    (maskPass s r m).Rep (mask r m * row r m) := by
  have hh := applyMasks_rep (maskOps r m 1) s (row r m) h
  rw [maskOps_poly, pow_one, comp_X] at hh
  exact hh

def nextLayers (m : ℕ) : ℕ → List PackedRow → List PackedRow
  | _,[] => []
  | r,s::ss =>
    let tail := nextLayers m (r+1) ss
    let pre := maskPass s r m
    (if carry r m then pre.sum (tail.headD PackedRow.init) else pre) :: tail

def LayerRep (m : ℕ) : ℕ → List PackedRow → Prop
  | _,[] => True
  | r,s::ss => s.Rep (row r m) ∧ LayerRep m (r+1) ss

theorem nextLayers_length (m r : ℕ) (ss : List PackedRow) :
    (nextLayers m r ss).length = ss.length := by
  induction ss generalizing r with
  | nil => rfl
  | cons s ss ih => simp [nextLayers, ih]

theorem head_rep (m r : ℕ) (ss : List PackedRow) (hne : ss ≠ [])
    (h : LayerRep m r ss) : (ss.headD PackedRow.init).Rep (row r m) := by
  cases ss with
  | nil => contradiction
  | cons s ss => exact h.1

theorem nextLayers_rep (m r : ℕ) (ss : List PackedRow)
    (h : LayerRep m r ss) (hcap : m+1 < 2^(r+ss.length-1)) :
    LayerRep (m+1) r (nextLayers m r ss) := by
  induction ss generalizing r with
  | nil => trivial
  | cons s ss ih =>
    have hs : s.Rep (row r m) := h.1
    have ht : LayerRep m (r+1) ss := h.2
    have hpre := maskPass_rep s r m hs
    have hrec := row_step r m
    cases ss with
    | nil =>
      have htop : m+1 < 2^r := by simpa using hcap
      have hc := carry_false_of_lt r m htop
      simp [hc] at hrec
      rw [← hrec] at hpre
      exact ⟨by simpa [nextLayers, hc] using hpre, trivial⟩
    | cons t ts =>
      have hcap' : m+1 < 2^((r+1)+(t::ts).length-1) := by
        convert hcap using 1
        simp
        omega
      have htnew := ih (r+1) ht hcap'
      have hne : nextLayers m (r+1) (t::ts) ≠ [] := by
        intro hz
        have hh := nextLayers_length m (r+1) (t::ts)
        rw [hz] at hh
        simp at hh
      have hnext := head_rep (m+1) (r+1) _ hne htnew
      by_cases hc : carry r m = true
      · simp [hc] at hrec
        have hsum := (maskPass s r m).sum_rep _ _ _ hpre hnext
        rw [← hrec] at hsum
        exact ⟨by simpa [nextLayers, hc] using hsum, htnew⟩
      · have hc' : carry r m = false := by cases hh : carry r m <;> simp_all
        simp [hc'] at hrec
        rw [← hrec] at hpre
        exact ⟨by simpa [nextLayers, hc'] using hpre, htnew⟩

def checkAt (c : ℕ) (xs : Array Mantissa) (k : ℕ) : Bool :=
  let l := read c xs ((k:ℤ)-1)
  let a := read c xs (k:ℤ)
  let r := read c xs ((k:ℤ)+1)
  goodTriple l a r (decide (l.e=0 ∧ a.e=0 ∧ r.e=0))

theorem checkAt_sound (c : ℕ) (xs : Array Mantissa) (d : ℕ) (P : ℤ[X])
    (hrep : (expandHalf c xs d).Rep P) (hd : d ≤ 2^23)
    (k : ℕ) (hk : 1 ≤ k) (h : checkAt c xs k = true) :
    P.coeff (k-1)*P.coeff (k+1) ≤ (P.coeff k)^2 := by
  obtain ⟨l, hl, hl', hld⟩ := hrep (k-1)
  obtain ⟨a, ha, ha', _⟩ := hrep k
  obtain ⟨r, hr, hr', hrd⟩ := hrep (k+1)
  rw [expand_read, show ((k-1:ℕ):ℤ) = (k:ℤ)-1 by omega] at hl
  rw [expand_read] at ha
  rw [expand_read, Nat.cast_add, Nat.cast_one] at hr
  have hg : goodTriple l.eval a.eval r.eval
      (decide (l.eval.e=0 ∧ a.eval.e=0 ∧ r.eval.e=0)) = true := by
    simpa only [checkAt, hl, ha, hr] using h
  have ht := goodTriple_sound l a r
    (decide (l.eval.e=0 ∧ a.eval.e=0 ∧ r.eval.e=0))
    (hld.trans hd) (hrd.trans hd) (fun he => of_decide_eq_true he) hg
  have hz : (l.exactValue : ℤ)*(r.exactValue : ℤ) ≤ (a.exactValue : ℤ)^2 := by
    exact_mod_cast ht
  simpa only [hl',ha',hr'] using hz

def PackedRow.check (s : PackedRow) : Bool :=
  match s with
  | .full a => a.check
  | .half c xs d => decide (d ≤ 2^23) &&
      (List.range c).all (fun j => checkAt c xs (j+1))

theorem PackedRow.check_sound (s : PackedRow) (m : ℕ) (hm : 3 ≤ m)
    (hrep : s.Rep (numB (2*m))) (h : s.check = true)
    (k : ℕ) (hk : 1 ≤ k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      ((numB (2*m)).coeff k)^2 := by
  cases s with
  | full a => exact a.check_sound _ hrep h k hk
  | half c xs d =>
    have hr : (expandHalf c xs d).Rep (numB (2*m)) := hrep
    -- If the stored radius is too small, positivity of the source
    -- contradicts its certified zero tail.
    have hc : center (2*m) ≤ c := by
      by_contra! hn
      have hz := (expandHalf c xs d).coeff_out _ hr (2*c+1) (by simp [expandHalf])
      have hp := BinaryResearch.numB_coeff_pos (2*m) (by omega) (2*c+1) (by omega)
      omega
    refine Swarm.BBFM7Structural.coefficientLC_of_lower_half _ _
      (BinaryResearch.numB_shape (2*m) (by omega)) ?_ k hk
    intro j hj hjhi
    unfold Swarm.BBFM7Structural.CoefficientLC
    have hp := Bool.and_eq_true_iff.mp h
    have hd : d ≤ 2^23 := of_decide_eq_true hp.1
    have hj' : j-1 < c := by omega
    have hh := List.all_eq_true.mp hp.2 (j-1) (List.mem_range.mpr hj')
    rw [show j-1+1=j by omega] at hh
    exact checkAt_sound c xs d _ hr hd j hj hh

def initialLayers : List PackedRow := List.replicate 14 PackedRow.init

theorem replicate_rep (n r : ℕ) : LayerRep 0 r (List.replicate n PackedRow.init) := by
  induction n generalizing r with
  | zero => trivial
  | succ n ih =>
    have hp : PackedRow.init.Rep (row r 0) := by
      rw [row_zero_index]
      exact PackedRow.init_rep
    exact ⟨hp, ih _⟩

def runCheck : ℕ → List PackedRow → ℕ → Bool
  | 0,_,_ => true
  | n+1,state,m =>
    let next := nextLayers m 0 state
    (if 3 ≤ m+1 then (next.headD PackedRow.init).check else true) &&
      runCheck n next (m+1)

theorem runCheck_sound (n m : ℕ) (state : List PackedRow)
    (hrep : LayerRep m 0 state) (hlen : state.length = 14)
    (hmax : m+n ≤ 8191) (hc : runCheck n state m = true)
    (j k : ℕ) (hj : 3 ≤ j) (hlo : m < j) (hhi : j ≤ m+n) (hk : 1 ≤ k) :
    (numB (2*j)).coeff (k-1)*(numB (2*j)).coeff (k+1) ≤
      ((numB (2*j)).coeff k)^2 := by
  induction n generalizing m state with
  | zero => omega
  | succ n ih =>
    let next := nextLayers m 0 state
    have hnlen : next.length = 14 := (nextLayers_length m 0 state).trans hlen
    have hcap : m+1 < 2^(0+state.length-1) := by
      rw [hlen]
      norm_num
      omega
    have hnrep : LayerRep (m+1) 0 next := nextLayers_rep m 0 state hrep hcap
    change ((if 3 ≤ m+1 then (next.headD PackedRow.init).check else true) &&
      runCheck n next (m+1)) = true at hc
    have hp := Bool.and_eq_true_iff.mp hc
    by_cases hje : j = m+1
    · have h3 : 3 ≤ m+1 := by omega
      have hrow := hp.1
      simp only [h3, ↓reduceIte] at hrow
      have hne : next ≠ [] := by
        intro hz
        rw [hz] at hnlen
        simp at hnlen
      have hr := head_rep (m+1) 0 next hne hnrep
      rw [hje]
      exact (next.headD PackedRow.init).check_sound _ h3 hr hrow k hk
    · exact ih (m+1) next hnrep hnlen (by omega) hp.2 (by omega) (by omega)

def finiteBridgeCheck : Bool := runCheck 8191 initialLayers 0

theorem finiteBridgeCheck_sound (h : finiteBridgeCheck = true)
    (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 8191) (hk : 1 ≤ k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      ((numB (2*m)).coeff k)^2 := by
  exact runCheck_sound 8191 0 initialLayers (replicate_rep 14 0) (by decide)
    (by decide) h m k hm (by omega) (by omega) hk

end Swarm.BBFM7.CenteredReplay

#print axioms Swarm.BBFM7.CenteredReplay.finiteBridgeCheck_sound
