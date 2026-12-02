import Swarm.Contributions.BBFM7CentralWindowedGuard
import Swarm.Contributions.BBFM7CentralReferenceConverse

/-!
# Sparse-layer shared-tilt source rows and timeline verifier

Computes the 9-level dyadic factor list and the 8 recursive block
polynomials `B_2 .. B_9` once per tilt, advances higher layers `r ≥ 2`
only when `2^(r - 1) ∣ (m + 1)`, and checks contiguous prefix timelines
using the precomputed windowed guard. Recovers the exact approved
`referenceCheck` Boolean via `CentralReferenceConverse.reference_of_henv`.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.CommonScaleCarry
open Swarm.BBFM7.ShiftStream
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralSourceEnvelope
open Swarm.BBFM7.CentralReferenceConverse
open Swarm.BBFM7.CentralWindowedCarry
open Swarm.BBFM7.CentralWindowedGuard
open scoped BigOperators

namespace Swarm.BBFM7.CentralSparseRows

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

def defaultWitness : Witness := ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩

def buildFactorList (n q w : ℕ) : ℕ → List (Factor × Factor × Factor)
  | 0 => []
  | k + 1 =>
    (squareFactor n q w true, squareFactor n q w false, bernFactor (n * n) (q * q) (2 * w)) ::
    buildFactorList (n * n) (q * q) (2 * w) k

def maskPassL (fmask : ℕ) : List (Factor × Factor × Factor) → ℕ → ℕ → WState → WState
  | [], _, _, s => s
  | (fK, fD, _) :: rest, r, m, s =>
    let t := s.apply fmask (if r = 0 then fD else fK)
    if m % 2 = 0 then t else maskPassL fmask rest (r - 1) (m / 2) t

def jumpPassL (fmask : ℕ) : List (Factor × Factor × Factor) → ℕ → WState → WState
  | [], _, s => s
  | (_, _, fB) :: rest, m, s =>
    let t := s.apply fmask fB
    if m % 2 = 0 then t else jumpPassL fmask rest (m / 2) t

def buildBlockList (fmask : ℕ) : List (Factor × Factor × Factor) → WState → List WState
  | [], b => [b]
  | (fK, _, _) :: rest, b =>
    let b' := ((b.mul fmask b).apply fmask fK).apply fmask fK
    b :: buildBlockList fmask rest b'

def sparseUpdate (fmask : ℕ) (fs : List (Factor × Factor × Factor))
    (bs : List WState) (m : ℕ) : ℕ → List WState → List WState
  | _, [] => []
  | r, s :: ss =>
    let m1 := m + 1
    if r = 0 then
      let tail := sparseUpdate fmask fs bs m 1 ss
      let pre := maskPassL fmask fs 0 m s
      pre.add (tail.headD wInit) :: tail
    else if r = 1 then
      let tail := sparseUpdate fmask fs bs m 2 ss
      let pre := maskPassL fmask fs 1 m s
      (if m1 % 2 = 0 then pre.add (tail.headD wInit) else pre) :: tail
    else
      let step := 2^(r - 1)
      if m1 % step ≠ 0 then
        s :: ss
      else
        let tail := sparseUpdate fmask fs bs m (r + 1) ss
        let c := m1 / step - 1
        let b := bs.getD (r - 1) wInit
        let pre := maskPassL fmask (fs.drop (r - 1)) 1 c (s.mul fmask b)
        (if c % 2 = 1 then pre.add (tail.headD wInit) else pre) :: tail

/-- Build rows `alo .. ahi` (storing only states from `alo` onward in the array). -/
def sparseRowsSlice (Wmax n alo ahi : ℕ) : Array WState :=
  let fmask := floorMask Wmax
  let fs := buildFactorList n 4096 1 9
  let bs := buildBlockList fmask (fs.take 8) wInit
  let initArr : Array WState := if alo = 0 then #[wInit] else #[]
  ((List.range ahi).foldl (fun (st : List WState × Array WState) m =>
    let next := sparseUpdate fmask fs bs m 0 st.1
    let m1 := m + 1
    let arr := if alo ≤ m1 then st.2.push (next.headD wInit) else st.2
    (next, arr))
    (List.replicate 10 wInit, initArr)).2

def checkTimeline (fmask : ℕ) (fs : List (Factor × Factor × Factor))
    (gt : GuardTable) (n a : ℕ) (ws : Array Witness) : ℕ → ℕ → WState → Bool
  | _, 0, _ => true
  | M, rem + 1, cur =>
    let okM :=
      if M < 256 then true
      else
        let w := ws[M - 256]?.getD defaultWitness
        let d := M - a
        decide (a ≤ M ∧ d ≤ 32 ∧ 32 ≤ M ∧ degree9 M = 2 * BinaryResearch.center (2 * M) ∧
          w.n = n ∧ 0 < w.B ∧ w.modeAt (32 - d) ≤ degree9 M) &&
        windowGuard gt (w.modeAt (32 - d)) w.R2 w.B cur
    if !okM then false
    else
      match rem with
      | 0 => true
      | rem' + 1 => checkTimeline fmask fs gt n a ws (M + 1) (rem' + 1) (jumpPassL fmask fs M cur)

def checkTiltRange (Wmax n top alo ahi : ℕ) (ws : Array Witness) : Bool :=
  let fmask := floorMask Wmax
  let fs := buildFactorList n 4096 1 9
  let gt := mkGuardTable Wmax
  let T := sparseRowsSlice Wmax n alo ahi
  decide (top < 512 ∧ alo ≤ ahi ∧ ahi ≤ top ∧ ws.size = top - 255) &&
  (List.range (ahi + 1 - alo)).all (fun i =>
    let a := alo + i
    let stop := min top (a + 32)
    checkTimeline fmask fs gt n a ws a (stop + 1 - a) (T[i]?.getD wInit))

/-! ### Correctness proofs -/

lemma maskPassL_ok (fmask : ℕ) (fs : List (Factor × Factor × Factor))
    (r m : ℕ) (s : WState) (h : (maskPassL fmask fs r m s).ok = true) :
    s.ok = true := by
  induction fs generalizing r m s with
  | nil => exact h
  | cons hd rest ih =>
    rcases hd with ⟨fK, fD, fB⟩
    unfold maskPassL at h
    by_cases he : m % 2 = 0
    · rw [ite_eq_left he] at h
      exact WState.apply_ok _ _ _ h
    · rw [ite_eq_right he] at h
      exact WState.apply_ok _ _ _ (ih _ _ _ h)

lemma jumpPassL_ok (fmask : ℕ) (fs : List (Factor × Factor × Factor))
    (m : ℕ) (s : WState) (h : (jumpPassL fmask fs m s).ok = true) :
    s.ok = true := by
  induction fs generalizing m s with
  | nil => exact h
  | cons hd rest ih =>
    rcases hd with ⟨fK, fD, fB⟩
    unfold jumpPassL at h
    by_cases he : m % 2 = 0
    · rw [ite_eq_left he] at h
      exact WState.apply_ok _ _ _ h
    · rw [ite_eq_right he] at h
      exact WState.apply_ok _ _ _ (ih _ _ h)

lemma buildFactorList_drop (n q w d k : ℕ) (hk : k ≤ d) :
    (buildFactorList n q w d).drop k =
      buildFactorList (n^(2^k)) (q^(2^k)) (w * 2^k) (d - k) := by
  induction k generalizing n q w d with
  | zero => simp
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [buildFactorList, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih (n * n) (q * q) (2 * w) d (by omega)]
      congr 1
      · rw [← pow_two, ← pow_mul, ← pow_succ']
      · rw [← pow_two, ← pow_mul, ← pow_succ']
      · rw [pow_succ']; ring

lemma buildFactorList_take (n q w d k : ℕ) (hk : k ≤ d) :
    (buildFactorList n q w d).take k = buildFactorList n q w k := by
  induction k generalizing n q w d with
  | zero => simp [buildFactorList]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [buildFactorList, List.take_succ_cons]
      rw [ih (n * n) (q * q) (2 * w) d (by omega)]

lemma carry_iff_dvd (r m : ℕ) :
    carry r m = true ↔ 2^r ∣ m + 1 := by
  induction r generalizing m with
  | zero => simp [carry]
  | succ r ih =>
    by_cases he : m % 2 = 0
    · rw [carry, ite_eq_left he]
      simp only [Bool.false_eq_true, false_iff]
      intro hdvd
      have h2 : 2 ∣ m + 1 := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero r)) hdvd
      omega
    · rw [carry, ite_eq_right he, ih (m / 2)]
      have hm : m + 1 = 2 * (m / 2 + 1) := by omega
      rw [hm, pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

lemma sparseUpdate_length (fmask : ℕ) (fs : List (Factor × Factor × Factor))
    (bs : List WState) (m r : ℕ) (ss : List WState) :
    (sparseUpdate fmask fs bs m r ss).length = ss.length := by
  induction ss generalizing r with
  | nil => rfl
  | cons s ss ih =>
    unfold sparseUpdate
    dsimp only
    split_ifs <;> simp [ih]

noncomputable section

private lemma comp_sq_stride (P : ℝ[X]) (w : ℕ) :
    (P.comp (X^2)).comp (X^w) = P.comp (X^(2 * w)) := by
  rw [comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Nat.mul_comm w 2]

lemma maskPassL_rep (Wmax d r m n q w : ℕ) (s : WState) (P : ℝ[X])
    (hq : 0 < q) (hs : s.Rep P)
    (hc : (maskPassL (floorMask Wmax) (buildFactorList n q w d) r m s).ok = true) :
    (maskPassL (floorMask Wmax) (buildFactorList n q w d) r m s).Rep
      ((normalizedMask d r m (ratTilt n q)).comp (X^w) * P) := by
  induction d generalizing r m n q w s P with
  | zero => simpa [buildFactorList, maskPassL, normalizedMask] using hs
  | succ d ih =>
    have hf : (WState.mk 0 (if r = 0 then (squareFactor n q w false) else (squareFactor n q w true)).packed
        (if r = 0 then (squareFactor n q w false) else (squareFactor n q w true)).up true).Rep
        ((localFactor r (ratTilt n q)).comp (X^w)) := by
      have hs' := squareFactor_rep n q w r hq
      by_cases hr : r = 0
      · simpa [hr] using hs'
      · simpa [hr] using hs'
    let t := s.apply (floorMask Wmax) (if r = 0 then squareFactor n q w false else squareFactor n q w true)
    let H := (localFactor r (ratTilt n q)).comp (X^w)
    by_cases he : m % 2 = 0
    · have ht : t.ok = true := by simpa [buildFactorList, maskPassL, he, t] using hc
      have hr : t.Rep (P * H) := WState.apply_rep Wmax s _ P H hs hf ht
      simpa [buildFactorList, maskPassL, normalizedMask, he, t, H, mul_comm] using hr
    · have hn : (maskPassL (floorMask Wmax) (buildFactorList (n * n) (q * q) (2 * w) d)
          (r - 1) (m / 2) t).ok = true := by
        simpa [buildFactorList, maskPassL, he, t] using hc
      have ht : t.ok = true := maskPassL_ok _ _ _ _ _ hn
      have htr : t.Rep (P * H) := WState.apply_rep Wmax s _ P H hs hf ht
      have hh := ih (r - 1) (m / 2) (n * n) (q * q) (2 * w) t (P * H) (Nat.mul_pos hq hq) htr hn
      rw [ratTilt_square] at hh
      rw [buildFactorList, maskPassL, ite_eq_right he, normalizedMask, ite_eq_right he,
        mul_comp, comp_sq_stride]
      change (maskPassL (floorMask Wmax) (buildFactorList (n * n) (q * q) (2 * w) d)
        (r - 1) (m / 2) t).Rep _
      convert hh using 1
      dsimp [H]
      ring

lemma jumpPassL_rep (Wmax d m n q w : ℕ) (s : WState) (P : ℝ[X])
    (hq : 0 < q) (hm : m + 1 < 2^d) (hs : s.Rep P)
    (hc : (jumpPassL (floorMask Wmax) (buildFactorList n q w d) m s).ok = true) :
    (jumpPassL (floorMask Wmax) (buildFactorList n q w d) m s).Rep
      ((normJump m (ratTilt n q)).comp (X^w) * P) := by
  induction d generalizing m n q w s P with
  | zero => norm_num at hm
  | succ d ih =>
    let t := s.apply (floorMask Wmax) (bernFactor (n * n) (q * q) (2 * w))
    let H := (bernPoly ((ratTilt n q)^2)).comp (X^(2 * w))
    have hf := bernFactor_rep (n * n) (q * q) (2 * w) (Nat.mul_pos hq hq)
    rw [ratTilt_square] at hf
    by_cases he : m % 2 = 0
    · have ht : t.ok = true := by simpa [buildFactorList, jumpPassL, he, t] using hc
      have hr : t.Rep (P * H) := WState.apply_rep Wmax s _ P H hs hf ht
      rw [buildFactorList, jumpPassL, ite_eq_left he, normJump_even m _ he, comp_sq_stride]
      simpa [t, H, mul_comm] using hr
    · have hhalf : m / 2 + 1 < 2^d := by rw [pow_succ] at hm; omega
      have hn : (jumpPassL (floorMask Wmax) (buildFactorList (n * n) (q * q) (2 * w) d)
          (m / 2) t).ok = true := by
        simpa [buildFactorList, jumpPassL, he, t] using hc
      have ht : t.ok = true := jumpPassL_ok _ _ _ _ hn
      have htr : t.Rep (P * H) := WState.apply_rep Wmax s _ P H hs hf ht
      have hh := ih (m / 2) (n * n) (q * q) (2 * w) t (P * H) (Nat.mul_pos hq hq) hhalf htr hn
      rw [ratTilt_square] at hh
      rw [buildFactorList, jumpPassL, ite_eq_right he,
        normJump_odd m _ (ratTilt_nonneg _ _) he, mul_comp, comp_sq_stride, comp_sq_stride]
      change (jumpPassL (floorMask Wmax) (buildFactorList (n * n) (q * q) (2 * w) d)
        (m / 2) t).Rep _
      convert hh using 1
      dsimp [H]
      ring

/-- Recursive block polynomial `B_r(z) = ∏_{i=0}^{r-2} H_i^(2^(r-1-i))`. -/
def blockPoly (z : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | r + 2 => (blockPoly z (r + 1))^2 * ((localFactor 1 (z^(2^r))).comp (X^(2^r)))^2

lemma blockPoly_step_comp (z : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    (localFactor 1 z)^(2^r) * (blockPoly (z^2) r).comp (X^2) = blockPoly z (r + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp [blockPoly, pow_one]
    | succ r =>
      have hrec := ih (by omega)
      simp only [blockPoly, mul_comp, pow_comp]
      have h1 : ((localFactor 1 ((z^2)^(2^r))).comp (X^(2^r))).comp (X^2) =
          (localFactor 1 (z^(2^(r + 1)))).comp (X^(2^(r + 1))) := by
        rw [comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, ← pow_mul,
          pow_succ' 2 r]
      rw [h1]
      have hpow : (localFactor 1 z)^(2^(r + 2)) = ((localFactor 1 z)^(2^(r + 1)))^2 := by
        rw [← pow_mul, ← pow_succ]
      rw [hpow, mul_pow, ← mul_assoc, ← mul_pow, hrec, blockPoly, mul_pow]

lemma blockPoly_of_buildBlock (Wmax n q w k : ℕ) (b : WState) (P : ℝ[X])
    (hq : 0 < q) (hb : b.ok = true → b.Rep P) :
    ∀ j ≤ k,
      let st := (buildBlockList (floorMask Wmax) (buildFactorList n q w k) b).getD j wInit
      st.ok = true →
      st.Rep (P^(2^j) * (blockPoly (ratTilt n q) (j + 1)).comp (X^w)) := by
  induction k generalizing n q w b P with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    dsimp only
    intro hc
    simpa [buildFactorList, buildBlockList, blockPoly] using hb hc
  | succ k ih =>
    intro j hj
    cases j with
    | zero =>
      dsimp only
      intro hc
      simpa [buildFactorList, buildBlockList, blockPoly] using hb hc
    | succ j =>
      let fK := squareFactor n q w true
      let b' := ((b.mul (floorMask Wmax) b).apply (floorMask Wmax) fK).apply (floorMask Wmax) fK
      have hfK : (WState.mk 0 fK.packed fK.up true).Rep ((localFactor 1 (ratTilt n q)).comp (X^w)) := by
        simpa [fK] using squareFactor_rep n q w 1 hq
      have hb' : b'.ok = true →
          b'.Rep (P^2 * ((localFactor 1 (ratTilt n q)).comp (X^w))^2) := by
        intro hc'
        have hc1 := WState.apply_ok _ _ _ hc'
        have hc0 := WState.apply_ok _ _ _ hc1
        have hbb := WState.mul_rep Wmax b b P P (hb (WState.mul_ok _ _ _ hc0).1)
          (hb (WState.mul_ok _ _ _ hc0).2) hc0
        have ha1 := WState.apply_rep Wmax _ fK _ _ hbb hfK hc1
        have ha2 := WState.apply_rep Wmax _ fK _ _ ha1 hfK hc'
        convert ha2 using 1
        ring
      have hh := ih (n * n) (q * q) (2 * w) b'
        (P^2 * ((localFactor 1 (ratTilt n q)).comp (X^w))^2) (Nat.mul_pos hq hq) hb' j (by omega)
      dsimp only at hh ⊢
      simp only [buildFactorList, buildBlockList, List.getD_cons_succ]
      intro hc
      have hr := hh hc
      rw [ratTilt_square] at hr
      convert hr using 1
      rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * 2^j = 2^(j + 1) by rw [pow_succ'],
        mul_assoc]
      congr 1
      have hsc : (blockPoly ((ratTilt n q)^2) (j + 1)).comp (X^(2 * w)) =
          ((blockPoly ((ratTilt n q)^2) (j + 1)).comp (X^2)).comp (X^w) :=
        (comp_sq_stride _ w).symm
      rw [hsc, ← Polynomial.pow_comp, ← mul_comp,
        blockPoly_step_comp (ratTilt n q) (j + 1) (by omega)]

lemma blockB_rep (Wmax n r : ℕ) (hr1 : 1 ≤ r) (hr9 : r ≤ 9) :
    let bs := buildBlockList (floorMask Wmax) ((buildFactorList n 4096 1 9).take 8) wInit
    let b := bs.getD (r - 1) wInit
    b.ok = true → b.Rep (blockPoly (ratTilt n 4096) r) := by
  dsimp only
  rw [buildFactorList_take n 4096 1 9 8 (by decide)]
  have h := blockPoly_of_buildBlock Wmax n 4096 1 8 wInit 1 (by decide)
    (fun _ => wInit_rep) (r - 1) (by omega)
  dsimp only at h
  intro hc
  have hr := h hc
  rw [one_pow, one_mul, pow_one, Polynomial.comp_X, Nat.sub_add_cancel hr1] at hr
  exact hr

private lemma prod_range_pairs {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∏ i ∈ Finset.range (2 * n), f i) =
      ∏ i ∈ Finset.range n, f (2 * i) * f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ]
    ac_rfl

/-- Key algebraic identity for sparse layer stepping: the product of `2^(r-1)` consecutive
normalized masks equals `blockPoly z r` times the shifted single tail mask `mask(1, c)`. -/
lemma block_mask_prod (d r c : ℕ) (z : ℝ) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    (∏ j ∈ Finset.range (2^(r - 1)), normalizedMask d r (c * 2^(r - 1) + j) z) =
      blockPoly z r * (normalizedMask (d - (r - 1)) 1 c (z^(2^(r - 1)))).comp (X^(2^(r - 1))) := by
  induction r generalizing d c z with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp [blockPoly]
    | succ r =>
      -- Prove for r + 2 (so 2^(r+1) = 2 * 2^r terms), with d ≥ r + 2!
      cases d with
      | zero => omega
      | succ d =>
        have hsplit :
            (∏ j ∈ Finset.range (2^(r + 1)), normalizedMask (d + 1) (r + 2) (c * 2^(r + 1) + j) z) =
            (∏ k ∈ Finset.range (2^r),
              normalizedMask (d + 1) (r + 2) (c * 2^(r + 1) + 2 * k) z *
              normalizedMask (d + 1) (r + 2) (c * 2^(r + 1) + (2 * k + 1)) z) := by
          rw [show 2^(r + 1) = 2 * 2^r by rw [pow_succ']]
          exact prod_range_pairs
            (fun j => normalizedMask (d + 1) (r + 2) (c * (2 * 2^r) + j) z) (2^r)
        simp only [Nat.add_sub_cancel]
        rw [hsplit, Finset.prod_mul_distrib]
        have heven : ∀ k ∈ Finset.range (2^r),
            normalizedMask (d + 1) (r + 2) (c * 2^(r + 1) + 2 * k) z = localFactor 1 z := by
          intro k _
          have hidx : c * 2^(r + 1) + 2 * k = 2 * (c * 2^r + k) := by
            rw [pow_succ']
            ring
          have hmod : (c * 2^(r + 1) + 2 * k) % 2 = 0 := by rw [hidx]; omega
          simp [normalizedMask, hmod, localFactor]
        have hodd : ∀ k ∈ Finset.range (2^r),
            normalizedMask (d + 1) (r + 2) (c * 2^(r + 1) + (2 * k + 1)) z =
            localFactor 1 z * (normalizedMask d (r + 1) (c * 2^r + k) (z^2)).comp (X^2) := by
          intro k _
          have hidx : c * 2^(r + 1) + (2 * k + 1) = 2 * (c * 2^r + k) + 1 := by
            rw [pow_succ']
            ring
          have hmod : (c * 2^(r + 1) + (2 * k + 1)) % 2 ≠ 0 := by rw [hidx]; omega
          have hdiv : (c * 2^(r + 1) + (2 * k + 1)) / 2 = c * 2^r + k := by
            rw [hidx]; omega
          simp [normalizedMask, hmod, hdiv, localFactor]
        rw [Finset.prod_congr rfl heven, Finset.prod_congr rfl hodd,
          Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_range]
        have hcomp_prod :
            (∏ k ∈ Finset.range (2^r), (normalizedMask d (r + 1) (c * 2^r + k) (z^2)).comp (X^2)) =
            (∏ k ∈ Finset.range (2^r), normalizedMask d (r + 1) (c * 2^r + k) (z^2)).comp (X^2) := by
          exact (Polynomial.prod_comp (Finset.range (2^r)) _ (X^2)).symm
        have hrec := ih d c (z^2) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hrec
        rw [hcomp_prod, hrec, mul_comp]
        have hpow_combine : (localFactor 1 z)^(2^r) * (localFactor 1 z)^(2^r) =
            (localFactor 1 z)^(2^(r + 1)) := by
          rw [← pow_add, pow_succ, Nat.mul_two]
        have htail_comp :
            ((normalizedMask (d - r) 1 c ((z^2)^(2^r))).comp (X^(2^r))).comp (X^2) =
            (normalizedMask (d + 1 - (r + 1)) 1 c (z^(2^(r + 1)))).comp (X^(2^(r + 1))) := by
          rw [comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, ← pow_mul,
            pow_succ' 2 r, Nat.succ_sub_succ_eq_sub]
        rw [htail_comp, ← mul_assoc, mul_comm ((localFactor 1 z)^(2^r)), mul_assoc,
          ← mul_assoc ((localFactor 1 z)^(2^r)), hpow_combine, ← mul_assoc,
          blockPoly_step_comp z (r + 1) (by omega)]

/-- Unrolling `scaledLayer` across a block of `2^(r-1)` steps where no intermediate carry occurs. -/
lemma scaledLayer_block_step (d r c : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hr2 : 2 ≤ r) (hrd : r ≤ d) (hbound : (c + 1) * 2^(r - 1) < 2^d) :
    scaledLayer d r ((c + 1) * 2^(r - 1)) z =
      (blockPoly z r * (normalizedMask (d - (r - 1)) 1 c (z^(2^(r - 1)))).comp (X^(2^(r - 1)))) *
        scaledLayer d r (c * 2^(r - 1)) z +
      if c % 2 = 1 then scaledLayer d (r + 1) ((c + 1) * 2^(r - 1)) z else 0 := by
  let S_step := 2^(r - 1)
  have hSpos : 0 < S_step := by positivity
  -- First prove for t ≤ S_step - 1: no carry on [0 .. t - 1]
  have hprefix : ∀ t ≤ S_step - 1,
      scaledLayer d r (c * S_step + t) z =
        (∏ j ∈ Finset.range t, normalizedMask d r (c * S_step + j) z) *
          scaledLayer d r (c * S_step) z := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hlt : c * S_step + t + 1 < 2^d := by
        have : c * S_step + t + 1 ≤ (c + 1) * S_step := by
          rw [add_mul, one_mul]
          omega
        exact this.trans_lt hbound
      have hnc : carry r (c * S_step + t) = false := by
        by_contra htrue
        have hct : carry r (c * S_step + t) = true := by
          cases hc : carry r (c * S_step + t) <;> simp_all
        have hdvd := (carry_iff_dvd r (c * S_step + t)).mp hct
        have hdvdS : S_step ∣ c * S_step + t + 1 := by
          have hpow : S_step ∣ 2^r := by
            dsimp [S_step]
            rw [show 2^r = 2^(r - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
            exact dvd_mul_right _ _
          exact dvd_trans hpow hdvd
        have hrem : (c * S_step + t + 1) % S_step = t + 1 := by
          rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hzero : (c * S_step + t + 1) % S_step = 0 := Nat.mod_eq_zero_of_dvd hdvdS
        omega
      have hnct : ¬ carry r (c * S_step + t) = true := by simp [hnc]
      rw [← add_assoc, scaledLayer_step d r (c * S_step + t) z hz hlt,
        ite_eq_right hnct, add_zero, ih (by omega), Finset.prod_range_succ]
      ring
  have hlast_idx : c * S_step + (S_step - 1) + 1 = (c + 1) * S_step := by
    rw [add_mul, one_mul]; omega
  have hcarry_last : carry r (c * S_step + (S_step - 1)) = true ↔ c % 2 = 1 := by
    rw [carry_iff_dvd, hlast_idx,
      show 2^r = 2 * S_step by
        dsimp [S_step]; rw [← pow_succ', Nat.sub_add_cancel (by omega)],
      show (c + 1) * S_step = S_step * (c + 1) by ring,
      show 2 * S_step = S_step * 2 by ring,
      Nat.mul_dvd_mul_iff_left hSpos]
    omega
  rw [← hlast_idx, scaledLayer_step d r (c * S_step + (S_step - 1)) z hz (by rwa [hlast_idx]),
    hprefix (S_step - 1) le_rfl, hlast_idx]
  have hprod_eq :
      normalizedMask d r (c * S_step + (S_step - 1)) z *
        (∏ j ∈ Finset.range (S_step - 1), normalizedMask d r (c * S_step + j) z) =
      ∏ j ∈ Finset.range S_step, normalizedMask d r (c * S_step + j) z := by
    rw [← Finset.prod_range_succ_comm
      (fun j => normalizedMask d r (c * S_step + j) z) (S_step - 1),
      Nat.sub_add_cancel (by omega : 1 ≤ S_step)]
  rw [← mul_assoc, hprod_eq, block_mask_prod d r c z (by omega) hrd]
  by_cases hc : c % 2 = 1
  · rw [ite_eq_left hc, ite_eq_left (hcarry_last.mpr hc)]
  · have hcf : carry r (c * S_step + (S_step - 1)) = false := by
      cases h : carry r (c * S_step + (S_step - 1))
      · rfl
      · exact absurd (hcarry_last.mp h) hc
    rw [ite_eq_right hc, ite_eq_right (show ¬ carry r _ = true by simp [hcf])]

/-- Effective step index stored at layer `r` after `m` iterations:
exact `m` for `r ≤ 1`, and the latest multiple of `2^(r-1)` at most `m` for `r ≥ 2`. -/
def layerTime (r m : ℕ) : ℕ :=
  if r ≤ 1 then m else (m / 2^(r - 1)) * 2^(r - 1)

def SparseLayerRep (m : ℕ) (z : ℝ) : ℕ → List WState → Prop
  | _, [] => True
  | r, s :: ss =>
    (s.ok = true → s.Rep (scaledLayer 9 r (layerTime r m) z)) ∧
    SparseLayerRep m z (r + 1) ss

lemma sparseLayerRep_head (m : ℕ) (z : ℝ) (r : ℕ) (ss : List WState)
    (hne : ss ≠ []) (h : SparseLayerRep m z r ss) :
    (ss.headD wInit).ok = true →
      (ss.headD wInit).Rep (scaledLayer 9 r (layerTime r m) z) := by
  cases ss with
  | nil => exact absurd rfl hne
  | cons s ss => exact h.1

lemma sparseLayerRep_unchanged (m : ℕ) (z : ℝ) (r : ℕ) (ss : List WState)
    (hr2 : 2 ≤ r) (hndvd : (m + 1) % 2^(r - 1) ≠ 0)
    (h : SparseLayerRep m z r ss) :
    SparseLayerRep (m + 1) z r ss := by
  induction ss generalizing r with
  | nil => trivial
  | cons s ss ih =>
    constructor
    · intro hc
      have htime : layerTime r (m + 1) = layerTime r m := by
        unfold layerTime
        rw [ite_eq_right (by omega : ¬ r ≤ 1), ite_eq_right (by omega : ¬ r ≤ 1)]
        rw [Nat.succ_div_of_mod_ne_zero hndvd]
      rw [htime]
      exact h.1 hc
    · apply ih (r + 1) (by omega) _ h.2
      intro hdiv
      have hpow : 2^(r - 1) ∣ 2^r := by
        rw [show 2^r = 2^(r - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
        exact dvd_mul_right _ _
      have hdvd : 2^(r - 1) ∣ m + 1 :=
        dvd_trans hpow (Nat.dvd_of_mod_eq_zero (by simpa using hdiv))
      exact hndvd (Nat.mod_eq_zero_of_dvd hdvd)

theorem sparseUpdate_rep (Wmax n m r : ℕ) (ss : List WState)
    (hm : m + 1 < 512) (hcap : r + ss.length = 10)
    (h : SparseLayerRep m (ratTilt n 4096) r ss) :
    SparseLayerRep (m + 1) (ratTilt n 4096) r
      (sparseUpdate (floorMask Wmax) (buildFactorList n 4096 1 9)
        (buildBlockList (floorMask Wmax) ((buildFactorList n 4096 1 9).take 8) wInit) m r ss) := by
  let fmask := floorMask Wmax
  let fs := buildFactorList n 4096 1 9
  let bs := buildBlockList fmask (fs.take 8) wInit
  let z := ratTilt n 4096
  induction ss generalizing r with
  | nil => trivial
  | cons s ss ih =>
    have hss_cap : r + 1 + ss.length = 10 := by simp at hcap; omega
    by_cases hr0 : r = 0
    · subst r
      have htail := ih 1 hss_cap h.2
      have hlen : (sparseUpdate fmask fs bs m 1 ss).length = ss.length :=
        sparseUpdate_length fmask fs bs m 1 ss
      have hne : sparseUpdate fmask fs bs m 1 ss ≠ [] := by
        cases ss with
        | nil => simp at hcap
        | cons _ _ => intro hnil; rw [hnil] at hlen; simp at hlen
      change SparseLayerRep (m + 1) z 0
        ((maskPassL fmask fs 0 m s).add ((sparseUpdate fmask fs bs m 1 ss).headD wInit) ::
          sparseUpdate fmask fs bs m 1 ss)
      refine ⟨?_, htail⟩
      intro hc
      obtain ⟨hp_ok, ht_ok⟩ := WState.add_ok _ _ hc
      have hs_rep := h.1 (maskPassL_ok _ _ _ _ _ hp_ok)
      have hpre := maskPassL_rep Wmax 9 0 m n 4096 1 s _ (by decide) hs_rep hp_ok
      rw [pow_one, Polynomial.comp_X] at hpre
      have hchild := sparseLayerRep_head (m + 1) z 1 _ hne htail ht_ok
      have hadd := WState.add_rep _ _ _ _ hpre hchild hc
      have hstep := scaledLayer_step 9 0 m z (ratTilt_nonneg _ _) (by norm_num; omega)
      simp [layerTime, carry] at hadd hstep ⊢
      rw [hstep]
      exact hadd
    · by_cases hr1 : r = 1
      · subst r
        have htail := ih 2 hss_cap h.2
        change SparseLayerRep (m + 1) z 1
          ((if (m + 1) % 2 = 0 then (maskPassL fmask fs 1 m s).add
              ((sparseUpdate fmask fs bs m 2 ss).headD wInit)
            else maskPassL fmask fs 1 m s) :: sparseUpdate fmask fs bs m 2 ss)
        refine ⟨?_, htail⟩
        intro hc
        by_cases he : (m + 1) % 2 = 0
        · rw [ite_eq_left he] at hc ⊢
          obtain ⟨hp_ok, ht_ok⟩ := WState.add_ok _ _ hc
          have hs_rep := h.1 (maskPassL_ok _ _ _ _ _ hp_ok)
          have hpre := maskPassL_rep Wmax 9 1 m n 4096 1 s _ (by decide) hs_rep hp_ok
          rw [pow_one, Polynomial.comp_X] at hpre
          have hlen : (sparseUpdate fmask fs bs m 2 ss).length = ss.length :=
            sparseUpdate_length fmask fs bs m 2 ss
          have hne : sparseUpdate fmask fs bs m 2 ss ≠ [] := by
            cases ss with
            | nil => simp at hcap
            | cons _ _ => intro hnil; rw [hnil] at hlen; simp at hlen
          have hchild := sparseLayerRep_head (m + 1) z 2 _ hne htail ht_ok
          have htime2 : layerTime 2 (m + 1) = m + 1 := by
            unfold layerTime; simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, show 2 - 1 = 1 by rfl,
              pow_one]; omega
          rw [htime2] at hchild
          have hadd := WState.add_rep _ _ _ _ hpre hchild hc
          have hstep := scaledLayer_step 9 1 m z (ratTilt_nonneg _ _) (by norm_num; omega)
          have hcar : carry 1 m = true := (carry_iff_dvd 1 m).mpr (Nat.dvd_of_mod_eq_zero (by simpa using he))
          simp only [layerTime, le_refl, ↓reduceIte, hcar] at hadd hstep ⊢
          rw [hstep]
          exact hadd
        · rw [ite_eq_right he] at hc ⊢
          have hs_rep := h.1 (maskPassL_ok _ _ _ _ _ hc)
          have hpre := maskPassL_rep Wmax 9 1 m n 4096 1 s _ (by decide) hs_rep hc
          rw [pow_one, Polynomial.comp_X] at hpre
          have hstep := scaledLayer_step 9 1 m z (ratTilt_nonneg _ _) (by norm_num; omega)
          have hcar : carry 1 m = false := by
            cases h' : carry 1 m
            · rfl
            · exact absurd (Nat.mod_eq_zero_of_dvd (by simpa using (carry_iff_dvd 1 m).mp h')) he
          simp only [layerTime, le_refl, ↓reduceIte, hcar, Bool.false_eq_true, add_zero] at hpre hstep ⊢
          rw [hstep]
          exact hpre
      · have hr2 : 2 ≤ r := by omega
        have hr9 : r ≤ 9 := by simp at hcap; omega
        unfold sparseUpdate
        rw [ite_eq_right hr0, ite_eq_right hr1]
        dsimp only
        by_cases hndvd : (m + 1) % 2^(r - 1) ≠ 0
        · rw [ite_eq_left hndvd]
          exact sparseLayerRep_unchanged m z r (s :: ss) hr2 hndvd h
        · push Not at hndvd
          rw [ite_eq_right (not_not.mpr hndvd)]
          have htail := ih (r + 1) hss_cap h.2
          refine ⟨?_, htail⟩
          intro hc
          let step := 2^(r - 1)
          have hSpos : 0 < step := by positivity
          have hdvd : step ∣ m + 1 := Nat.dvd_of_mod_eq_zero hndvd
          have hqpos : 1 ≤ (m + 1) / step := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hSpos
          let c := (m + 1) / step - 1
          have hm1_eq : (c + 1) * step = m + 1 := by
            have hdiv := Nat.div_mul_cancel hdvd
            dsimp [c]; rw [Nat.sub_add_cancel hqpos]; exact hdiv
          have hm_time : layerTime r m = c * step := by
            unfold layerTime
            rw [ite_eq_right (by omega : ¬ r ≤ 1)]
            have hq : m / step = c := by
              have h1 : c * step ≤ m := by
                have : c * step + step = m + 1 := by rw [← hm1_eq, add_mul, one_mul]
                omega
              have h2 : m < (c + 1) * step := by omega
              exact Nat.div_eq_of_lt_le h1 h2
            rw [hq]
          have hm1_time : layerTime r (m + 1) = (c + 1) * step := by
            unfold layerTime
            rw [ite_eq_right (by omega : ¬ r ≤ 1)]
            have hq : (m + 1) / step = c + 1 := by omega
            rw [hq]
          have hdrop : fs.drop (r - 1) =
              buildFactorList (n^(2^(r - 1))) (4096^(2^(r - 1))) (2^(r - 1)) (9 - (r - 1)) := by
            have hd := buildFactorList_drop n 4096 1 9 (r - 1) (by omega)
            simpa [fs] using hd
          have hrat_pow : ratTilt (n^(2^(r - 1))) (4096^(2^(r - 1))) = z^(2^(r - 1)) := by
            unfold ratTilt z
            push_cast
            exact (div_pow _ _ _).symm
          have hblock_step := scaledLayer_block_step 9 r c z (ratTilt_nonneg _ _) hr2 hr9
            (by rw [hm1_eq]; norm_num; omega)
          rw [hm1_time, hblock_step]
          by_cases hcodd : c % 2 = 1
          · rw [ite_eq_left hcodd] at hc ⊢
            obtain ⟨hp_ok, ht_ok⟩ := WState.add_ok _ _ hc
            have hmul_ok := maskPassL_ok _ _ _ _ _ hp_ok
            obtain ⟨hs_ok, hb_ok⟩ := WState.mul_ok _ _ _ hmul_ok
            have hs_rep : s.Rep (scaledLayer 9 r (c * step) z) := by
              rw [← hm_time]; exact h.1 hs_ok
            have hb_rep : (bs.getD (r - 1) wInit).Rep (blockPoly z r) :=
              blockB_rep Wmax n r (by omega) hr9 hb_ok
            have hmul_rep := WState.mul_rep Wmax s (bs.getD (r - 1) wInit) _ _ hs_rep hb_rep hmul_ok
            have hpre := maskPassL_rep Wmax (9 - (r - 1)) 1 c
              (n^(2^(r - 1))) (4096^(2^(r - 1))) (2^(r - 1))
              (s.mul fmask (bs.getD (r - 1) wInit)) _ (by positivity) hmul_rep
              (by rw [← hdrop]; exact hp_ok)
            rw [hrat_pow] at hpre
            have hpre' : (maskPassL fmask (fs.drop (r - 1)) 1 c
                (s.mul fmask (bs.getD (r - 1) wInit))).Rep
                ((blockPoly z r * (normalizedMask (9 - (r - 1)) 1 c (z^(2^(r - 1)))).comp (X^(2^(r - 1)))) *
                  scaledLayer 9 r (c * step) z) := by
              rw [hdrop]
              convert hpre using 1
              ring
            have h2r : 2^r ≤ m + 1 := by
              have h2 : 2 ≤ c + 1 := by omega
              have hpow : 2^r = 2 * step := by
                dsimp [step]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              rw [hpow, ← hm1_eq]
              exact Nat.mul_le_mul_right step h2
            have hr8 : r ≤ 8 := by
              by_contra h9
              have : r = 9 := by omega
              subst r
              norm_num at h2r
              omega
            have hlen : (sparseUpdate fmask fs bs m (r + 1) ss).length = ss.length :=
              sparseUpdate_length fmask fs bs m (r + 1) ss
            have hne : sparseUpdate fmask fs bs m (r + 1) ss ≠ [] := by
              intro hnil; rw [hnil] at hlen; simp at hlen; omega
            have hchild := sparseLayerRep_head (m + 1) z (r + 1) _ hne htail ht_ok
            have hchild_time : layerTime (r + 1) (m + 1) = (c + 1) * step := by
              unfold layerTime
              rw [ite_eq_right (by omega : ¬ r + 1 ≤ 1), Nat.add_sub_cancel]
              have hdvd2 : 2^r ∣ m + 1 := by
                have hpow : 2^r = 2 * step := by
                  dsimp [step]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
                rw [hpow, ← hm1_eq]
                have h2c : 2 ∣ c + 1 := by omega
                rcases h2c with ⟨k, hk⟩
                exact ⟨k, by rw [hk]; ring⟩
              rw [Nat.div_mul_cancel hdvd2, hm1_eq]
            rw [hchild_time] at hchild
            simp only [ite_eq_left hcodd]
            exact WState.add_rep _ _ _ _ hpre' hchild hc
          · rw [ite_eq_right hcodd] at hc ⊢
            simp only [ite_eq_right hcodd, add_zero]
            have hmul_ok := maskPassL_ok _ _ _ _ _ hc
            obtain ⟨hs_ok, hb_ok⟩ := WState.mul_ok _ _ _ hmul_ok
            have hs_rep : s.Rep (scaledLayer 9 r (c * step) z) := by
              rw [← hm_time]; exact h.1 hs_ok
            have hb_rep : (bs.getD (r - 1) wInit).Rep (blockPoly z r) :=
              blockB_rep Wmax n r (by omega) hr9 hb_ok
            have hmul_rep := WState.mul_rep Wmax s (bs.getD (r - 1) wInit) _ _ hs_rep hb_rep hmul_ok
            have hpre := maskPassL_rep Wmax (9 - (r - 1)) 1 c
              (n^(2^(r - 1))) (4096^(2^(r - 1))) (2^(r - 1))
              (s.mul fmask (bs.getD (r - 1) wInit)) _ (by positivity) hmul_rep
              (by rw [← hdrop]; exact hc)
            rw [hrat_pow] at hpre
            rw [hdrop]
            convert hpre using 1
            ring

lemma initial_sparse_layers (z : ℝ) (r t : ℕ) :
    SparseLayerRep 0 z r (List.replicate t wInit) := by
  induction t generalizing r with
  | zero => trivial
  | succ t ih =>
    refine ⟨?_, ih (r + 1)⟩
    intro _
    have ht0 : layerTime r 0 = 0 := by unfold layerTime; split_ifs <;> simp
    rw [ht0, scaledLayer_zero]
    exact wInit_rep

private def sparseRowsState (Wmax n alo ahi : ℕ) : List WState × Array WState :=
  let fmask := floorMask Wmax
  let fs := buildFactorList n 4096 1 9
  let bs := buildBlockList fmask (fs.take 8) wInit
  let initArr : Array WState := if alo = 0 then #[wInit] else #[]
  (List.range ahi).foldl (fun (st : List WState × Array WState) m =>
    let next := sparseUpdate fmask fs bs m 0 st.1
    let m1 := m + 1
    let arr := if alo ≤ m1 then st.2.push (next.headD wInit) else st.2
    (next, arr))
    (List.replicate 10 wInit, initArr)

private lemma sparseRowsState_step (Wmax n alo ahi : ℕ) :
    sparseRowsState Wmax n alo (ahi + 1) =
      let st := sparseRowsState Wmax n alo ahi
      let fmask := floorMask Wmax
      let fs := buildFactorList n 4096 1 9
      let bs := buildBlockList fmask (fs.take 8) wInit
      let next := sparseUpdate fmask fs bs ahi 0 st.1
      let arr := if alo ≤ ahi + 1 then st.2.push (next.headD wInit) else st.2
      (next, arr) := by
  unfold sparseRowsState
  rw [List.range_succ, List.foldl_append]
  rfl

theorem sparseRowsState_rep (Wmax n alo ahi : ℕ) (hhi : ahi < 512) :
    let st := sparseRowsState Wmax n alo ahi
    st.1.length = 10 ∧ SparseLayerRep ahi (ratTilt n 4096) 0 st.1 ∧
    st.2.size = (if alo ≤ ahi then ahi + 1 - alo else 0) ∧
    (∀ i, alo + i ≤ ahi →
      let s := st.2[i]?.getD wInit
      s.ok = true → s.Rep (scaledLayer 9 0 (alo + i) (ratTilt n 4096))) := by
  induction ahi with
  | zero =>
    refine ⟨by simp [sparseRowsState], initial_sparse_layers _ 0 10, ?_, ?_⟩
    · by_cases h0 : alo = 0
      · subst h0; simp [sparseRowsState]
      · simp [sparseRowsState, h0, show ¬ alo ≤ 0 by omega]
    · intro i hi
      have halo : alo = 0 := by omega
      have hi0 : i = 0 := by omega
      subst halo; subst hi0
      dsimp only
      intro _
      simpa [sparseRowsState, scaledLayer_zero] using wInit_rep
  | succ ahi ih =>
    obtain ⟨hlen, hrep, hsize, hrows⟩ := ih (by omega)
    let st := sparseRowsState Wmax n alo ahi
    let fmask := floorMask Wmax
    let fs := buildFactorList n 4096 1 9
    let bs := buildBlockList fmask (fs.take 8) wInit
    let next := sparseUpdate fmask fs bs ahi 0 st.1
    have hlen' : next.length = 10 := (sparseUpdate_length _ _ _ _ _ _).trans hlen
    have hrep' := sparseUpdate_rep Wmax n ahi 0 st.1 hhi (by rw [hlen]) hrep
    have hne : next ≠ [] := by intro hnil; rw [hnil] at hlen'; simp at hlen'
    rw [sparseRowsState_step]
    refine ⟨hlen', hrep', ?_, ?_⟩
    · by_cases hle : alo ≤ ahi + 1
      · dsimp only
        rw [ite_eq_left hle, ite_eq_left hle]
        simp only [Array.size_push, hsize]
        split_ifs <;> omega
      · dsimp only
        rw [ite_eq_right hle, ite_eq_right hle]
        simp only [hsize, ite_eq_right (by omega : ¬ alo ≤ ahi)]
    · intro i hi
      have hle : alo ≤ ahi + 1 := by omega
      dsimp only
      rw [ite_eq_left hle]
      by_cases hlast : alo + i = ahi + 1
      · have hidx : i = st.2.size := by
          rw [hsize]
          split_ifs <;> omega
        rw [Array.getElem?_push, ite_eq_left hidx, Option.getD_some, hlast]
        intro hc
        have hh := sparseLayerRep_head (ahi + 1) (ratTilt n 4096) 0 next hne hrep' hc
        simpa [layerTime] using hh
      · have hprev : alo + i ≤ ahi := by omega
        have hidx : i ≠ st.2.size := by
          rw [hsize]
          split_ifs <;> omega
        rw [Array.getElem?_push, ite_eq_right hidx]
        exact hrows i hprev

theorem sparseRowsSlice_rep (Wmax n alo ahi i : ℕ)
    (hhi : ahi < 512) (hi : alo + i ≤ ahi)
    (hc : ((sparseRowsSlice Wmax n alo ahi)[i]?.getD wInit).ok = true) :
    ((sparseRowsSlice Wmax n alo ahi)[i]?.getD wInit).Rep
      (scaledLayer 9 0 (alo + i) (ratTilt n 4096)) :=
  (sparseRowsState_rep Wmax n alo ahi hhi).2.2.2 i hi hc

theorem checkTimeline_sound (Wmax n a : ℕ) (ws : Array Witness)
    (M0 rem : ℕ) (cur : WState)
    (haM0 : a ≤ M0) (hbound : M0 + rem ≤ 512)
    (hcur : cur.ok = true → cur.Rep (prefixScaled 9 M0 a (ratTilt n 4096)))
    (hc : checkTimeline (floorMask Wmax) (buildFactorList n 4096 1 9)
      (mkGuardTable Wmax) n a ws M0 rem cur = true) :
    ∀ M, M0 ≤ M → M < M0 + rem → 256 ≤ M →
      let w := ws[M - 256]?.getD defaultWitness
      referenceCheck a (M - a) w.n w.B w.R2 (w.modeAt (32 - (M - a))) = true := by
  induction rem generalizing M0 cur with
  | zero => intro M h1 h2; omega
  | succ rem ih =>
    intro M hM0 hMhi h256
    unfold checkTimeline at hc
    dsimp only at hc
    set okM :=
      if M0 < 256 then true
      else
        let w := ws[M0 - 256]?.getD defaultWitness
        let d := M0 - a
        decide (a ≤ M0 ∧ d ≤ 32 ∧ 32 ≤ M0 ∧ degree9 M0 = 2 * BinaryResearch.center (2 * M0) ∧
          w.n = n ∧ 0 < w.B ∧ w.modeAt (32 - d) ≤ degree9 M0) &&
        windowGuard (mkGuardTable Wmax) (w.modeAt (32 - d)) w.R2 w.B cur
    have hokM : okM = true := by
      cases h : okM
      · simp [h] at hc
      · rfl
    rw [hokM] at hc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    by_cases hEq : M = M0
    · subst hEq
      have hnot256 : ¬ M < 256 := by omega
      dsimp [okM] at hokM
      rw [ite_eq_right hnot256] at hokM
      obtain ⟨hmeta, hguard⟩ := Bool.and_eq_true_iff.mp hokM
      let w := ws[M - 256]?.getD defaultWitness
      let d := M - a
      obtain ⟨haM, hd32, h32M, hdeg9, hwn, hwB, hxiD⟩ :=
        (of_decide_eq_true hmeta :
          a ≤ M ∧ d ≤ 32 ∧ 32 ≤ M ∧ degree9 M = 2 * BinaryResearch.center (2 * M) ∧
          w.n = n ∧ 0 < w.B ∧ w.modeAt (32 - d) ≤ degree9 M)
      have hcur_ok : cur.ok = true := by
        unfold windowGuard at hguard
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hguard).1).1
      have hrep := hcur hcur_ok
      have hdeg_eq : PackedCentralSource.prefixDegree a d = degree9 M := by
        unfold PackedCentralSource.prefixDegree
        rw [show a + d = M by dsimp [d]; omega, hdeg9]
      apply reference_of_henv a d w.n w.B w.R2 (w.modeAt (32 - d)) hwB
        (by rw [hdeg_eq]; exact hxiD)
      intro j
      have hcurv := windowGuard_sound Wmax (w.modeAt (32 - d)) w.R2 w.B cur _ hrep hguard j
      have hh := prefixScaled_henv 9 M a haM (ratTilt n 4096) ((w.B : ℝ) / 2^60)
        (w.R2 : ℝ) (w.modeAt (32 - d) : ℕ) (ratTilt_nonneg _ _) j hcurv
      have hsum : a + d = M := by dsimp [d]; omega
      simpa [hsum, hwn, ratTilt] using hh
    · cases rem with
      | zero => omega
      | succ rem' =>
        dsimp only at hc
        have hstep_rep : (jumpPassL (floorMask Wmax) (buildFactorList n 4096 1 9) M0 cur).ok = true →
            (jumpPassL (floorMask Wmax) (buildFactorList n 4096 1 9) M0 cur).Rep
              (prefixScaled 9 (M0 + 1) a (ratTilt n 4096)) := by
          intro hjok
          have hcur_ok := jumpPassL_ok _ _ _ _ hjok
          have hr := jumpPassL_rep Wmax 9 M0 n 4096 1 cur _ (by decide)
            (by norm_num; omega) (hcur hcur_ok) hjok
          rw [pow_one, Polynomial.comp_X] at hr
          rw [prefixScaled_step 9 M0 a haM0 (ratTilt n 4096) (ratTilt_nonneg _ _)]
          exact hr
        exact ih (M0 + 1) (jumpPassL (floorMask Wmax) (buildFactorList n 4096 1 9) M0 cur)
          (by omega) (by omega) hstep_rep hc M (by omega) (by omega) h256

theorem checkTiltRange_sound (Wmax n top alo ahi : ℕ) (ws : Array Witness)
    (hc : checkTiltRange Wmax n top alo ahi ws = true) :
    ∀ M, 256 ≤ M → M ≤ top → ∀ i : Fin 33,
      let a := M - (32 - i.val)
      alo ≤ a → a ≤ ahi →
      let w := ws[M - 256]?.getD defaultWitness
      referenceCheck a (32 - i.val) w.n w.B w.R2 (w.modeAt i.val) = true := by
  unfold checkTiltRange at hc
  dsimp only at hc
  obtain ⟨hmeta, hall⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨htop, halo, hahi, _⟩ :=
    (of_decide_eq_true hmeta : top < 512 ∧ alo ≤ ahi ∧ ahi ≤ top ∧ ws.size = top - 255)
  intro M hMlo hMhi i a halo_a ha_ahi
  let idx := a - alo
  have hidx_mem : idx ∈ List.range (ahi + 1 - alo) := List.mem_range.mpr (by omega)
  have ht := List.all_eq_true.mp hall idx hidx_mem
  have ha_eq : alo + idx = a := by dsimp [idx]; omega
  rw [ha_eq] at ht
  have hrow_rep : ((sparseRowsSlice Wmax n alo ahi)[idx]?.getD wInit).ok = true →
      ((sparseRowsSlice Wmax n alo ahi)[idx]?.getD wInit).Rep
        (prefixScaled 9 a a (ratTilt n 4096)) := by
    intro hrok
    rw [prefixScaled_start]
    have hr := sparseRowsSlice_rep Wmax n alo ahi idx (by omega) (by omega) hrok
    rwa [ha_eq] at hr
  have hM_le_stop : M ≤ min top (a + 32) := by
    apply le_min hMhi
    dsimp [a]
    omega
  have ha_le_M : a ≤ M := by dsimp [a]; omega
  have hbound : a + (min top (a + 32) + 1 - a) ≤ 512 := by omega
  have hres := checkTimeline_sound Wmax n a ws a (min top (a + 32) + 1 - a)
    ((sparseRowsSlice Wmax n alo ahi)[idx]?.getD wInit) le_rfl hbound hrow_rep ht
    M ha_le_M (by omega) hMlo
  have hd : M - a = 32 - i.val := by dsimp [a]; omega
  have hi_eq : 32 - (32 - i.val) = i.val := by omega
  rw [hd, hi_eq] at hres
  exact hres

end

#print axioms blockB_rep
#print axioms sparseUpdate_rep
#print axioms sparseRowsSlice_rep
#print axioms checkTimeline_sound
#print axioms checkTiltRange_sound

end Swarm.BBFM7.CentralSparseRows
