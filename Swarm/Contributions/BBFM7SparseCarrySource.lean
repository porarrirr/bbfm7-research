import Swarm.Contributions.BBFM7SparseCarryFactors
import Swarm.Contributions.BBFM7SparseCarryGuard

/-!
Literal source induction of the sparse replay. The arithmetic checks
propagate only along dependencies of the accepted state. No arbitrary
lower coefficient array or error-budget premise enters the final
prefix inequality.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.CommonScaleCarry
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss

namespace Swarm.BBFM7.SparseCarry

lemma State.apply_ok (D : ℕ) (s : State) (f : Factor)
    (h : (s.apply D f).ok = true) : s.ok = true :=
  (Bool.and_eq_true_iff.mp h).1

lemma State.add_ok (s t : State) (h : (s.add t).ok = true) :
    s.ok = true ∧ t.ok = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

theorem maskPass_ok (D d r m n q w : ℕ) (s : State)
    (hc : (maskPass D d r m n q w s).ok=true) : s.ok=true := by
  induction d generalizing r m n q w s with
  | zero => exact hc
  | succ d ih =>
    by_cases he : m%2=0
    · rw [maskPass, ite_eq_left he] at hc
      exact State.apply_ok _ _ _ hc
    · rw [maskPass, ite_eq_right he] at hc
      exact State.apply_ok _ _ _ (ih _ _ _ _ _ _ hc)

theorem jumpPass_ok (D d m n q w : ℕ) (s : State)
    (hc : (jumpPass D d m n q w s).ok=true) : s.ok=true := by
  induction d generalizing m n q w s with
  | zero => exact hc
  | succ d ih =>
    by_cases he : m%2=0
    · rw [jumpPass, ite_eq_left he] at hc
      exact State.apply_ok _ _ _ hc
    · rw [jumpPass, ite_eq_right he] at hc
      exact State.apply_ok _ _ _ (ih _ _ _ _ _ hc)

noncomputable section

lemma comp_sq_stride (P : ℝ[X]) (w : ℕ) :
    (P.comp (X^2)).comp (X^w) = P.comp (X^(2*w)) := by
  rw [comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Nat.mul_comm w 2]

theorem maskPass_rep (D d r m n q w : ℕ) (s : State) (P : ℝ[X])
    (hq : 0 < q) (hs : s.Rep P) (hc : (maskPass D d r m n q w s).ok=true) :
    (maskPass D d r m n q w s).Rep
      ((normalizedMask d r m (ratTilt n q)).comp (X^w)*P) := by
  induction d generalizing r m n q w s P with
  | zero => simpa [maskPass,normalizedMask] using hs
  | succ d ih =>
    let t := s.apply D (squareFactor n q w (decide (r≠0)))
    let H := (localFactor r (ratTilt n q)).comp (X^w)
    by_cases he : m%2=0
    · have ht : t.ok=true := by simpa [maskPass,he,t] using hc
      have hr : t.Rep (P*H) := State.apply_rep D s _ P H hs
        (squareFactor_rep n q w r hq) ht
      simpa [maskPass,normalizedMask,he,t,H,mul_comm] using hr
    · have hn : (maskPass D d (r-1) (m/2) (n*n) (q*q) (2*w) t).ok=true := by
        simpa [maskPass,he,t] using hc
      have ht := maskPass_ok D d (r-1) (m/2) (n*n) (q*q) (2*w) t hn
      have htr : t.Rep (P*H) := State.apply_rep D s _ P H hs
        (squareFactor_rep n q w r hq) ht
      have hh := ih (r-1) (m/2) (n*n) (q*q) (2*w) t (P*H) (Nat.mul_pos hq hq) htr hn
      rw [ratTilt_square] at hh
      rw [maskPass, ite_eq_right he, normalizedMask, ite_eq_right he, mul_comp, comp_sq_stride]
      change (maskPass D d (r-1) (m/2) (n*n) (q*q) (2*w) t).Rep _
      convert hh using 1
      dsimp [H]
      ring

theorem jumpPass_rep (D d m n q w : ℕ) (s : State) (P : ℝ[X])
    (hq : 0 < q) (hm : m+1 < 2^d) (hs : s.Rep P)
    (hc : (jumpPass D d m n q w s).ok=true) :
    (jumpPass D d m n q w s).Rep ((normJump m (ratTilt n q)).comp (X^w)*P) := by
  induction d generalizing m n q w s P with
  | zero => norm_num at hm
  | succ d ih =>
    let t := s.apply D (bernFactor (n*n) (q*q) (2*w))
    let H := (bernPoly ((ratTilt n q)^2)).comp (X^(2*w))
    have hf := bernFactor_rep (n*n) (q*q) (2*w) (Nat.mul_pos hq hq)
    rw [ratTilt_square] at hf
    by_cases he : m%2=0
    · have ht : t.ok=true := by simpa [jumpPass,he,t] using hc
      have hr : t.Rep (P*H) := State.apply_rep D s _ P H hs hf ht
      rw [jumpPass, ite_eq_left he, normJump_even m _ he, comp_sq_stride]
      simpa [t,H,mul_comm] using hr
    · have hhalf : m/2+1 < 2^d := by rw [pow_succ] at hm; omega
      have hn : (jumpPass D d (m/2) (n*n) (q*q) (2*w) t).ok=true := by
        simpa [jumpPass,he,t] using hc
      have ht := jumpPass_ok D d (m/2) (n*n) (q*q) (2*w) t hn
      have htr : t.Rep (P*H) := State.apply_rep D s _ P H hs hf ht
      have hh := ih (m/2) (n*n) (q*q) (2*w) t (P*H) (Nat.mul_pos hq hq) hhalf htr hn
      rw [ratTilt_square] at hh
      rw [jumpPass, ite_eq_right he, normJump_odd m _ (ratTilt_nonneg _ _) he,
        mul_comp, comp_sq_stride, comp_sq_stride]
      change (jumpPass D d (m/2) (n*n) (q*q) (2*w) t).Rep _
      convert hh using 1
      dsimp [H]
      ring

/-- Conditional only on the executable flag of each state, so a failed
unused higher layer cannot be silently substituted into the root. -/
def LayerRep (d m : ℕ) (z : ℝ) : ℕ → List State → Prop
  | _, [] => True
  | r, s::ss => (s.ok=true → s.Rep (scaledLayer d r m z)) ∧ LayerRep d m z (r+1) ss

theorem layers_length (D d m n q r : ℕ) (ss : List State) :
    (nextLayers D d m n q r ss).length=ss.length := by
  induction ss generalizing r with
  | nil => rfl
  | cons s ss ih => simp [nextLayers,ih]

theorem layer_head (d m : ℕ) (z : ℝ) (r : ℕ) (ss : List State)
    (hne : ss≠[]) (h : LayerRep d m z r ss) :
    (ss.headD initial).ok=true → (ss.headD initial).Rep (scaledLayer d r m z) := by
  cases ss with
  | nil => contradiction
  | cons s ss => exact h.1

theorem nextLayers_rep (D d m n q r : ℕ) (ss : List State)
    (hq : 0 < q) (hm : m+1 < 2^d)
    (hdepth : d ≤ r+ss.length-1)
    (h : LayerRep d m (ratTilt n q) r ss) :
    LayerRep d (m+1) (ratTilt n q) r (nextLayers D d m n q r ss) := by
  induction ss generalizing r with
  | nil => trivial
  | cons s ss ih =>
    let pre := maskPass D d r m n q 1 s
    have hp : pre.ok=true → pre.Rep
        (normalizedMask d r m (ratTilt n q)*scaledLayer d r m (ratTilt n q)) := by
      intro hc
      have h0 := maskPass_ok D d r m n q 1 s hc
      have hh := maskPass_rep D d r m n q 1 s _ hq (h.1 h0) hc
      simpa [pre] using hh
    have hstep := scaledLayer_step d r m (ratTilt n q) (ratTilt_nonneg _ _) hm
    cases ss with
    | nil =>
      have hrd : d ≤ r := by simpa using hdepth
      have hlt : m+1 < 2^r := hm.trans_le (Nat.pow_le_pow_right (by decide) hrd)
      have hfalse := carry_false_of_small r m hlt
      simp [hfalse] at hstep
      refine ⟨?_,trivial⟩
      intro hc
      rw [hstep]
      simp only [hfalse]
      exact hp (by simpa [nextLayers,hfalse,pre] using hc)
    | cons t ts =>
      have hd : d ≤ (r+1)+(t::ts).length-1 := by
        simp only [List.length_cons] at hdepth ⊢
        omega
      let tail := nextLayers D d m n q (r+1) (t::ts)
      have htail : LayerRep d (m+1) (ratTilt n q) (r+1) tail := ih (r+1) hd h.2
      have hne : tail≠[] := by
        intro hh
        have hlen := layers_length D d m n q (r+1) (t::ts)
        change tail.length=(t::ts).length at hlen
        rw [hh] at hlen
        simp at hlen
      have ht := layer_head d (m+1) (ratTilt n q) (r+1) tail hne htail
      by_cases hc : ShiftStream.carry r m = true
      · simp [hc] at hstep
        refine ⟨?_,htail⟩
        intro hflag
        have hflag' : (pre.add (tail.headD initial)).ok=true := by
          simpa [nextLayers,hc,pre,tail] using hflag
        obtain ⟨hf1,hf2⟩ := State.add_ok _ _ hflag'
        have hr := State.add_rep pre (tail.headD initial) _ _ (hp hf1) (ht hf2) hflag'
        rw [hstep]
        simpa [nextLayers,hc,pre,tail] using hr
      · have hc' : ShiftStream.carry r m = false := by
          cases he : ShiftStream.carry r m <;> simp_all
        simp [hc'] at hstep
        refine ⟨?_,htail⟩
        intro hflag
        have hflag' : pre.ok=true := by simpa [nextLayers,hc',pre,tail] using hflag
        rw [hstep]
        simpa [nextLayers,hc',pre,tail] using hp hflag'

theorem initial_layers (d r n q t : ℕ) :
    LayerRep d 0 (ratTilt n q) r (List.replicate t initial) := by
  induction t generalizing r with
  | zero => trivial
  | succ t ih =>
    refine ⟨?_,ih (r+1)⟩
    intro _
    rw [scaledLayer_zero]
    exact initial_rep

def tableState (D d M n q : ℕ) : List State × Array State :=
  (List.range M).foldl (fun (st : List State × Array State) m =>
    let next := nextLayers D d m n q 0 st.1
    (next,st.2.push (next.headD initial)))
    (List.replicate (d+1) initial, #[initial])

theorem tableState_step (D d M n q : ℕ) :
    tableState D d (M+1) n q =
      let st := tableState D d M n q
      let next := nextLayers D d M n q 0 st.1
      (next,st.2.push (next.headD initial)) := by
  unfold tableState
  rw [List.range_succ,List.foldl_append]
  rfl

lemma array_push_getD_self {α : Type} (xs : Array α) (x fallback : α) (i : ℕ)
    (hi : xs.size=i) : ((xs.push x)[i]?.getD fallback)=x := by
  rw [Array.getElem?_push]
  simp [hi]

lemma tableState_row_last (D d M n q : ℕ)
    (hsize : (tableState D d M n q).2.size=M+1) :
    ((tableState D d (M+1) n q).2[M+1]?.getD initial) =
      ((nextLayers D d M n q 0 (tableState D d M n q).1).headD initial) := by
  rw [tableState_step]
  exact array_push_getD_self _ _ _ _ hsize

theorem table_rep (D d M n q : ℕ) (hq : 0 < q) (hm : M < 2^d) :
    let st := tableState D d M n q
    st.1.length=d+1 ∧ LayerRep d M (ratTilt n q) 0 st.1 ∧ st.2.size=M+1 ∧
      ∀ a ≤ M,
        (st.2[a]?.getD initial).ok=true →
        (st.2[a]?.getD initial).Rep (scaledLayer d 0 a (ratTilt n q)) := by
  induction M with
  | zero =>
    refine ⟨by simp [tableState], initial_layers d 0 n q (d+1), by simp [tableState], ?_⟩
    intro a ha
    have ha0 : a=0 := by omega
    subst a
    intro _
    simpa [tableState,scaledLayer_zero] using initial_rep
  | succ M ih =>
    obtain ⟨hlen,hrep,hsize,hrows⟩ := ih (by omega)
    let st := tableState D d M n q
    let next := nextLayers D d M n q 0 st.1
    have hlen' : next.length=d+1 := (layers_length D d M n q 0 st.1).trans hlen
    have hrep' := nextLayers_rep D d M n q 0 st.1 hq hm (by rw [hlen]; omega) hrep
    have hne : next≠[] := by
      intro he
      rw [he] at hlen'
      simp at hlen'
    refine ⟨by simpa [tableState_step] using hlen', by simpa [tableState_step] using hrep',?_,?_⟩
    · simp [tableState_step,hsize]
    · intro a ha
      by_cases he : a=M+1
      · subst a
        have hhead := layer_head d (M+1) (ratTilt n q) 0 next hne hrep'
        rw [tableState_row_last D d M n q hsize]
        exact hhead
      · have hh := hrows a (by omega)
        simpa [tableState_step,Array.getElem?_push,hsize,he] using hh

theorem row_rep (D d M n q a : ℕ) (hq : 0 < q) (hm : M < 2^d) (ha : a≤M)
    (hc : ((rows D d M n q)[a]?.getD initial).ok=true) :
    ((rows D d M n q)[a]?.getD initial).Rep (scaledLayer d 0 a (ratTilt n q)) := by
  exact (table_rep D d M n q hq hm).2.2.2 a ha hc

theorem prefixFold_rep (D d a t n q : ℕ) (s : State) (hq : 0 < q)
    (hm : a+t < 2^d) (hs : s.ok=true → s.Rep (scaledLayer d 0 a (ratTilt n q))) :
    ((List.range t).foldl (fun st i => jumpPass D d (a+i) n q 1 st) s).ok=true →
    ((List.range t).foldl (fun st i => jumpPass D d (a+i) n q 1 st) s).Rep
      (prefixScaled d (a+t) a (ratTilt n q)) := by
  induction t with
  | zero =>
    intro hc
    simpa [prefixScaled_start] using hs hc
  | succ t ih =>
    rw [List.range_succ,List.foldl_append]
    let p := (List.range t).foldl (fun st i => jumpPass D d (a+i) n q 1 st) s
    intro hc
    have hflag : (jumpPass D d (a+t) n q 1 p).ok=true := hc
    have hp := ih (by omega) (jumpPass_ok D d (a+t) n q 1 p hflag)
    have hh := jumpPass_rep D d (a+t) n q 1 p _ hq (by omega) hp hflag
    rw [show a+(t+1)=a+t+1 by omega,
      prefixScaled_step d (a+t) a (by omega) _ (ratTilt_nonneg _ _)]
    simpa using hh

theorem prefixPass_rep (D d M a n q : ℕ) (s : State) (hq : 0 < q)
    (hm : M < 2^d) (ha : a≤M)
    (hs : s.ok=true → s.Rep (scaledLayer d 0 a (ratTilt n q)))
    (hc : (prefixPass D d M a n q s).ok=true) :
    (prefixPass D d M a n q s).Rep (prefixScaled d M a (ratTilt n q)) := by
  have hh := prefixFold_rep D d a (M-a) n q s hq (by omega) hs hc
  simpa [prefixPass,Nat.add_sub_of_le ha] using hh

lemma prefixScaled_support (d M a k : ℕ) (ha : a≤M)
    (z : ℝ) (hk : 2*center (2*M) < k) : (prefixScaled d M a z).coeff k=0 := by
  have hle : (prefixNumerator M a).coeff k ≤ (numB (2*M)).coeff k := by
    rw [prefixNumerator_eq_blocks M a ha,numB_unrolled M,
      Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i _ _ => sourceBlock_nonneg M i k)
  have h0 : (prefixNumerator M a).coeff k=0 :=
    le_antisymm (hle.trans (le_of_eq (numB_support (2*M) k hk)))
      (prefixNumerator_nonnegative M a k)
  have h0R : ((prefixNumerator M a).coeff k:ℝ)=0 := by exact_mod_cast h0
  rw [prefixScaled, coeff_C_mul, tiltedPoly_coeff, h0R]
  simp

/-- Exact henv contract for the actual witness, every prefix and every
signed index. The only numerical premise is the executable sparse
acceptance (geometry supplies the already checked degree equality). -/
theorem actual_prefix_henv_of_sparse (M n R B : ℕ) (modes : List ℕ)
    (hm : 32 ≤ M) (hm' : M < 512) (hD : degree9 M = 2*center (2*M))
    (hc : prefixChecks M n R B modes=true) (i : ℕ) (hi : i<33) (j : ℤ) :
    let A := tiltedPoly (prefixNumerator M (M-i)) (ratTilt n 4096)
    polyMass A*((B:ℝ)/2^60)*((R:ℝ)-((j:ℝ)-(modes.getD (32-i) 0:ℕ))^2) ≤
      second (coeffZ A) j := by
  let D := degree9 M
  let a := M-i
  let s := (rows D 9 M n 4096)[a]?.getD initial
  let p := prefixPass D 9 M a n 4096 s
  have hcheck : boundedGuard D (modes.getD (32-i) 0) R B p=true :=
    List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  have hflag : p.ok=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcheck).1).1
  have hr : p.Rep (prefixScaled 9 M a (ratTilt n 4096)) :=
    prefixPass_rep D 9 M a n 4096 s (by decide) (by norm_num; omega) (by omega)
      (fun h => row_rep D 9 M n 4096 a (by decide) (by norm_num; omega) (by omega) h) hflag
  have hs := boundedGuard_sound D (modes.getD (32-i) 0) R B p _ hr
    (fun k hk => prefixScaled_support 9 M a k (by omega) _ (by simpa [D,hD] using hk)) hcheck j
  exact prefixScaled_henv 9 M a (by omega) (ratTilt n 4096) ((B:ℝ)/2^60)
    (R:ℝ) (modes.getD (32-i) 0:ℕ) (ratTilt_nonneg _ _) j hs

end

#print axioms maskPass_rep
#print axioms jumpPass_rep
#print axioms table_rep
#print axioms actual_prefix_henv_of_sparse

end Swarm.BBFM7.SparseCarry
