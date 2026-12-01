import Swarm.Contributions.BBFM7ShiftStreamArrays
import Swarm.Contributions.BBFM7ShiftStream

/-!
Executable full-array replay of the exact layered recurrence. This is
a proof candidate for the finite bridge's soundness, not yet a proof
that the full 8191-row Boolean check evaluates to true.
-/

open Polynomial BinaryResearch

namespace Swarm.BBFM7.ShiftStream

inductive MaskOp where
  | pair (w : ℕ)
  | square (w : ℕ)

noncomputable def MaskOp.poly : MaskOp → ℤ[X]
  | .pair w => 1+X^w
  | .square w => (1+X^w)^2

def MaskOp.apply (op : MaskOp) (s : RowState) : RowState :=
  match op with
  | .pair w => s.pair w
  | .square w => s.square w

theorem MaskOp.apply_rep (op : MaskOp) (s : RowState) (p : ℤ[X])
    (h : s.Rep p) : (op.apply s).Rep (op.poly*p) := by
  cases op with
  | pair w => exact s.pair_rep p h w
  | square w => exact s.square_rep p h w

noncomputable def opsPoly : List MaskOp → ℤ[X]
  | [] => 1
  | op::ops => op.poly * opsPoly ops

def applyOps : List MaskOp → RowState → RowState
  | [], s => s
  | op::ops, s => applyOps ops (op.apply s)

theorem applyOps_rep (ops : List MaskOp) (s : RowState) (p : ℤ[X])
    (h : s.Rep p) : (applyOps ops s).Rep (opsPoly ops*p) := by
  induction ops generalizing s p with
  | nil => simpa [applyOps, opsPoly] using h
  | cons op ops ih =>
    have hh := ih (op.apply s) (op.poly*p) (op.apply_rep s p h)
    change (applyOps ops (op.apply s)).Rep ((op.poly*opsPoly ops)*p)
    rw [show (op.poly*opsPoly ops)*p = opsPoly ops*(op.poly*p) by ring]
    exact hh

theorem opsPoly_append (a b : List MaskOp) :
    opsPoly (a++b) = opsPoly a*opsPoly b := by
  induction a with
  | nil => simp [opsPoly]
  | cons op ops ih => simp [opsPoly, ih, mul_assoc]

/-- Kernel-reducible two-adic valuation with structural recursion on fuel. -/
def v2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _fuel+1, 0 => 0
  | fuel+1, n+1 => if (n+1)%2 = 0 then v2Fuel fuel ((n+1)/2)+1 else 0

def v2 (n : ℕ) : ℕ := v2Fuel n n


theorem v2Fuel_correct : ∀ fuel n : ℕ, n ≠ 0 → n ≤ fuel+1 →
    v2Fuel fuel n = padicValNat 2 n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn hf
    have hn1 : n = 1 := by omega
    subst n
    change (0:ℕ) = padicValNat 2 1
    simp
  | succ fuel ih =>
    intro n hn hf
    cases n with
    | zero => contradiction
    | succ n =>
      by_cases he : (n+1)%2 = 0
      · have hhalf_ne : (n+1)/2 ≠ 0 := by omega
        have hhalf_le : (n+1)/2 ≤ fuel+1 := by omega
        have ihv := ih ((n+1)/2) hhalf_ne hhalf_le
        have hn_eq : n+1 = 2*((n+1)/2) := by omega
        calc
          v2Fuel (fuel+1) (n+1) = v2Fuel fuel ((n+1)/2)+1 := by
            simp [v2Fuel, he]
          _ = padicValNat 2 ((n+1)/2)+1 := by rw [ihv]
          _ = padicValNat 2 (n+1) := by
            have hp := padicValNat_base_mul (p:=2) (n:=(n+1)/2)
              (by norm_num : 1 < 2) hhalf_ne
            rw [← hn_eq] at hp
            exact hp.symm
      · have hnd : ¬ 2 ∣ n+1 := by
          rw [Nat.dvd_iff_mod_eq_zero]
          exact he
        rw [padicValNat.eq_zero_of_not_dvd hnd]
        simp [v2Fuel, he]

theorem v2_correct (n : ℕ) (hn : n ≠ 0) : v2 n = padicValNat 2 n := by
  exact v2Fuel_correct n n hn (Nat.le_succ n)

/-- Ascending shift order, matching the external positive shift stream. -/
def jumpOps (w : ℕ) : ℕ → List MaskOp
  | 0 => []
  | n+1 => jumpOps w n ++ [.pair (w*2^(n+1))]

theorem jumpOps_poly (w n : ℕ) :
    opsPoly (jumpOps w n) =
      (∏ j ∈ Finset.range n, (1+X^(2^(j+1)) : ℤ[X])).comp (X^w) := by
  induction n with
  | zero => simp [jumpOps, opsPoly]
  | succ n ih =>
    simp only [jumpOps, opsPoly_append, opsPoly, MaskOp.poly, mul_one,
      Finset.prod_range_succ, mul_comp, ih, add_comp, one_comp, X_pow_comp]
    rw [← pow_mul]

/-- Mask with stride w, using the valuation only at its final jump.
All preceding steps follow parity and halving, as in row_step. -/
def maskOps : ℕ → ℕ → ℕ → List MaskOp
  | 0, m, w => jumpOps w (v2 (m+1)+1)
  | r+1, m, w => .square w ::
      if m%2=0 then [] else maskOps r (m/2) (2*w)

theorem maskOps_poly (r m w : ℕ) :
    opsPoly (maskOps r m w) = (mask r m).comp (X^w) := by
  induction r generalizing m w with
  | zero =>
    rw [maskOps, mask, jump_carry_product, jumpOps_poly,
      v2_correct (m+1) (Nat.succ_ne_zero m)]
  | succ r ih =>
    by_cases he : m%2=0
    · simp [maskOps, mask, he, opsPoly, MaskOp.poly, pow_comp, add_comp, X_comp]
    · simp only [maskOps, mask, he, ite_false, opsPoly, MaskOp.poly,
        mul_comp, pow_comp, add_comp, one_comp, X_comp]
      rw [ih, comp_assoc, X_pow_comp, ← pow_mul, Nat.mul_comm w 2]

def maskPass (s : RowState) (r m : ℕ) : RowState :=
  applyOps (maskOps r m 1) s

theorem maskPass_rep (s : RowState) (r m : ℕ) (h : s.Rep (row r m)) :
    (maskPass s r m).Rep (mask r m * row r m) := by
  have hh := applyOps_rep (maskOps r m 1) s (row r m) h
  rw [maskOps_poly, pow_one, comp_X] at hh
  exact hh

theorem carry_false_of_lt (r m : ℕ) (h : m+1 < 2^r) : carry r m = false := by
  induction r generalizing m with
  | zero => simp at h
  | succ r ih =>
    by_cases he : m%2=0
    · simp [carry, he]
    · have ht : m/2+1 < 2^r := by
        rw [pow_succ] at h
        omega
      simp [carry, he, ih _ ht]

/-- A list of layers beginning at r. The deepest layer is processed
first, so the carry term always uses the NEW row, not the old row. -/
def nextLayers (m : ℕ) : ℕ → List RowState → List RowState
  | _, [] => []
  | r, s::ss =>
    let tail := nextLayers m (r+1) ss
    let pre := maskPass s r m
    let next := if carry r m then pre.sum (tail.headD RowState.init) else pre
    next :: tail

def LayerRep (m : ℕ) : ℕ → List RowState → Prop
  | _, [] => True
  | r, s::ss => s.Rep (row r m) ∧ LayerRep m (r+1) ss

theorem nextLayers_length (m r : ℕ) (ss : List RowState) :
    (nextLayers m r ss).length = ss.length := by
  induction ss generalizing r with
  | nil => rfl
  | cons s ss ih => simp [nextLayers, ih]

theorem nextLayers_head_rep (m r : ℕ) (ss : List RowState)
    (hne : ss ≠ []) (h : LayerRep m r ss) :
    (ss.headD RowState.init).Rep (row r m) := by
  cases ss with
  | nil => contradiction
  | cons s ss => exact h.1

theorem nextLayers_rep (m r : ℕ) (ss : List RowState)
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
      have hnext := nextLayers_head_rep (m+1) (r+1) _ hne htnew
      by_cases hc : carry r m = true
      · simp [hc] at hrec
        have hsum := (maskPass s r m).sum_rep _ _ _ hpre hnext
        rw [← hrec] at hsum
        exact ⟨by simpa [nextLayers, hc] using hsum, htnew⟩
      · have hc' : carry r m = false := by cases hh : carry r m <;> simp_all
        simp [hc'] at hrec
        rw [← hrec] at hpre
        exact ⟨by simpa [nextLayers, hc'] using hpre, htnew⟩

def initialLayers : List RowState := List.replicate 14 RowState.init

theorem replicate_rep (n r : ℕ) :
    LayerRep 0 r (List.replicate n RowState.init) := by
  induction n generalizing r with
  | zero => trivial
  | succ n ih =>
    have hp : RowState.init.Rep (row r 0) := by
      rw [row_zero_index]
      exact RowState.init_rep
    exact ⟨hp, ih _⟩

/-- One streaming pass. The only logical acceptance is the resulting
Boolean equality, which must be proved in the kernel, not via a native
shortcut or the output of the external C++ program. -/
def runCheck : ℕ → List RowState → ℕ → Bool
  | 0, _, _ => true
  | n+1, state, m =>
    let next := nextLayers m 0 state
    (if 3 ≤ m+1 then (next.headD RowState.init).check else true) &&
      runCheck n next (m+1)

theorem runCheck_sound (n m : ℕ) (state : List RowState)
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
    change ((if 3 ≤ m+1 then (next.headD RowState.init).check else true) &&
      runCheck n next (m+1)) = true at hc
    have hp := Bool.and_eq_true_iff.mp hc
    by_cases hje : j = m+1
    · have h3 : 3 ≤ m+1 := by omega
      have hrow := hp.1
      rw [ite_eq_left h3] at hrow
      have hne : next ≠ [] := by
        intro hz
        rw [hz] at hnlen
        simp at hnlen
      have hr := nextLayers_head_rep (m+1) 0 next hne hnrep
      rw [hje]
      exact (next.headD RowState.init).check_sound _ hr hrow k hk
    · exact ih (m+1) next hnrep hnlen (by omega) hp.2 (by omega) (by omega)

def finiteBridgeCheck : Bool := runCheck 8191 initialLayers 0

/-- All original even rows of the finite bridge, conditional solely on
the explicit kernel-computable Boolean check. It is not a terminal
theorem until the Boolean premise has been discharged. -/
theorem finiteBridgeCheck_sound (h : finiteBridgeCheck = true)
    (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 8191) (hk : 1 ≤ k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      ((numB (2*m)).coeff k)^2 := by
  exact runCheck_sound 8191 0 initialLayers (replicate_rep 14 0) (by decide)
    (by decide) h m k hm (by omega) (by omega) hk

end Swarm.BBFM7.ShiftStream

#print axioms Swarm.BBFM7.ShiftStream.finiteBridgeCheck_sound
