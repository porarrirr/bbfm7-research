import Swarm.Contributions.BBFM7HalfPackedSource

open Polynomial BinaryResearch
namespace Swarm.BBFM7.HalfPacked

set_option exponentiation.threshold 10000
open Swarm.BBFM7.ShiftStream

def applyMask (p : ℕ) (op : MaskOp) (s : State) : State :=
  match op with
  | .pair w => if 2*(w/2)=w then s.mask p (w/2) 0 else State.bad
  | .square w => s.mask p w 2

theorem applyMask_rep (p : ℕ) (op : MaskOp) (s : State) (P : ℤ[X])
    (h : s.Rep (2^p) P) : (applyMask p op s).Rep (2^p) (op.poly*P) := by
  cases op with
  | pair w =>
    by_cases hw : 2*(w/2)=w
    · have he : polyMask (w/2) 0=(1+X^w : ℤ[X]) := by simp [polyMask,hw]
      simpa only [applyMask,ite_eq_left hw,MaskOp.poly,he] using s.mask_rep p P h (w/2) 0
    · intro hg
      simp [applyMask,hw,State.bad] at hg
  | square w =>
    have he : polyMask w 2=(1+X^w : ℤ[X])^2 := by
      unfold polyMask
      rw [Nat.mul_comm 2 w,pow_mul]
      norm_num
      ring
    simpa only [applyMask,MaskOp.poly,he] using s.mask_rep p P h w 2

def applyMasks (p : ℕ) : List MaskOp → State → State
  | [],s => s
  | op::ops,s => applyMasks p ops (applyMask p op s)

theorem applyMasks_rep (p : ℕ) (ops : List MaskOp) (s : State) (P : ℤ[X])
    (h : s.Rep (2^p) P) : (applyMasks p ops s).Rep (2^p) (opsPoly ops*P) := by
  induction ops generalizing s P with
  | nil => simpa [applyMasks,opsPoly] using h
  | cons op ops ih =>
    have hh := ih (applyMask p op s) (op.poly*P) (applyMask_rep p op s P h)
    change (applyMasks p ops (applyMask p op s)).Rep (2^p) ((op.poly*opsPoly ops)*P)
    rw [show (op.poly*opsPoly ops)*P=opsPoly ops*(op.poly*P) by ring]
    exact hh

def maskPass (p : ℕ) (s : State) (r m : ℕ) : State :=
  applyMasks p (maskOps r m 1) s

theorem maskPass_rep (p : ℕ) (s : State) (r m : ℕ) (h : s.Rep (2^p) (row r m)) :
    (maskPass p s r m).Rep (2^p) (mask r m*row r m) := by
  have hh := applyMasks_rep p (maskOps r m 1) s (row r m) h
  rw [maskOps_poly,pow_one,comp_X] at hh
  exact hh

/-- The literal #296 recurrence, with exactly reflected words rather
than coefficient arrays or entire packed polynomial words. -/
def nextLayers (p m : ℕ) : ℕ → List State → List State
  | _,[] => []
  | r,s::ss =>
    let tail := nextLayers p m (r+1) ss
    let pre := maskPass p s r m
    (if carry r m then pre.sum p (tail.headD State.init) else pre)::tail

def LayerRep (p m : ℕ) : ℕ → List State → Prop
  | _,[] => True
  | r,s::ss => s.Rep (2^p) (row r m) ∧ LayerRep p m (r+1) ss

theorem nextLayers_length (p m r : ℕ) (ss : List State) :
    (nextLayers p m r ss).length=ss.length := by
  induction ss generalizing r with
  | nil => rfl
  | cons s ss ih => simp [nextLayers,ih]

theorem head_rep (p m r : ℕ) (ss : List State) (hne : ss ≠ [])
    (h : LayerRep p m r ss) : (ss.headD State.init).Rep (2^p) (row r m) := by
  cases ss with
  | nil => contradiction
  | cons s ss => exact h.1

theorem nextLayers_rep (p m r : ℕ) (ss : List State)
    (h : LayerRep p m r ss) (hcap : m+1<2^(r+ss.length-1)) :
    LayerRep p (m+1) r (nextLayers p m r ss) := by
  induction ss generalizing r with
  | nil => trivial
  | cons s ss ih =>
    have hs : s.Rep (2^p) (row r m) := h.1
    have ht : LayerRep p m (r+1) ss := h.2
    have hpre := maskPass_rep p s r m hs
    have hrec := row_step r m
    cases ss with
    | nil =>
      have htop : m+1<2^r := by simpa using hcap
      have hc := carry_false_of_lt r m htop
      simp [hc] at hrec
      rw [← hrec] at hpre
      exact ⟨by simpa [nextLayers,hc] using hpre,trivial⟩
    | cons t ts =>
      have hcap' : m+1<2^((r+1)+(t::ts).length-1) := by
        convert hcap using 1
        simp
        omega
      have htnew := ih (r+1) ht hcap'
      have hne : nextLayers p m (r+1) (t::ts) ≠ [] := by
        intro hz
        have hh := nextLayers_length p m (r+1) (t::ts)
        rw [hz] at hh
        simp at hh
      have hnext := head_rep p (m+1) (r+1) _ hne htnew
      by_cases hc : carry r m=true
      · simp [hc] at hrec
        have hsum := (maskPass p s r m).sum_rep p _ _ _ hpre hnext
        rw [← hrec] at hsum
        exact ⟨by simpa [nextLayers,hc] using hsum,htnew⟩
      · have hc' : carry r m=false := by cases hh : carry r m <;> simp_all
        simp [hc'] at hrec
        rw [← hrec] at hpre
        exact ⟨by simpa [nextLayers,hc'] using hpre,htnew⟩

/-- One triple, starting at digit zero. -/
def checkSmall (b n x : ℕ) : Bool :=
  if n=0 then true else if n=1 then
    decide (digit b x 0*digit b x 2 ≤ (digit b x 1)^2) else false

theorem checkSmall_sound (b n x j : ℕ) (h : checkSmall b n x=true) (hj : j<n) :
    digit b x j*digit b x (j+2) ≤ (digit b x (j+1))^2 := by
  have hn : n ≠ 0 := by omega
  by_cases h1 : n=1
  · have hj0 : j=0 := by omega
    subst j
    simpa [checkSmall,hn,h1] using h
  · simp [checkSmall,hn,h1] at h

/-- Balanced digit range check. Only the two boundary digits overlap.
The left branch discards all high digits beyond its last triple. -/
def checkRange (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,n,x => checkSmall b n x
  | f+1,n,x => if n≤1 then checkSmall b n x else
    let h := n/2
    checkRange b f h (x%b^(h+2)) &&
      checkRange b f (n-h) (x/b^h)

theorem checkRange_sound (b f n x j : ℕ) (hb : 0<b)
    (h : checkRange b f n x=true) (hj : j<n) :
    digit b x j*digit b x (j+2) ≤ (digit b x (j+1))^2 := by
  induction f generalizing n x j with
  | zero => exact checkSmall_sound b n x j h hj
  | succ f ih =>
    by_cases hn : n≤1
    · exact checkSmall_sound b n x j (by simpa [checkRange,hn] using h) hj
    · let u := n/2
      have hh : (checkRange b f u (x%b^(u+2)) &&
        checkRange b f (n-u) (x/b^u))=true := by
        simpa only [checkRange,ite_eq_right hn,u] using h
      have hp := Bool.and_eq_true_iff.mp hh
      by_cases hju : j<u
      · have ht := ih u (x%b^(u+2)) j hp.1 hju
        rw [digit_mod b x (u+2) j hb (by omega),
          digit_mod b x (u+2) (j+2) hb (by omega),
          digit_mod b x (u+2) (j+1) hb (by omega)] at ht
        exact ht
      · have ht := ih (n-u) (x/b^u) (j-u) hp.2 (by omega)
        simp only [digit_div,
          show u+(j-u)=j by omega,
          show u+(j-u+1)=j+1 by omega,
          show u+(j-u+2)=j+2 by omega] at ht
        exact ht

/-- Interior lower-half triples are sufficient: the exact center follows
from protected unimodality, and symmetry handles the other half. -/
def State.check (p m : ℕ) (s : State) : Bool :=
  (s.ok && decide (s.radius=center (2*m))) &&
    checkRange (2^p) (Nat.log2 (s.radius+1)+1) (s.radius-1) s.word

theorem State.check_sound (p m : ℕ) (s : State) (hm : 3≤m)
    (hrep : s.Rep (2^p) (numB (2*m))) (h : s.check p m=true)
    (k : ℕ) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  change ((s.ok && decide (s.radius=center (2*m))) &&
    checkRange (2^p) (Nat.log2 (s.radius+1)+1) (s.radius-1) s.word)=true at h
  have hp := Bool.and_eq_true_iff.mp h
  have hq := Bool.and_eq_true_iff.mp hp.1
  have hc : s.radius=center (2*m) := of_decide_eq_true hq.2
  obtain ⟨hs,hmass,he,v,hv,hw⟩ := hrep hq.1
  have hb : 0 < (2:ℕ)^p := by positivity
  have hshape := numB_shape (2*m) (by omega)
  refine Swarm.BBFM7Structural.coefficientLC_of_lower_half _ _ hshape ?_ k hk
  intro j hj hjhi
  by_cases hcenter : j=center (2*m)
  · rw [hcenter]
    exact Swarm.BBFM7Structural.coefficientLC_center_of_shape _ _ (by omega) hshape
  · unfold Swarm.BBFM7Structural.CoefficientLC
    have ht := checkRange_sound (2^p) (Nat.log2 (s.radius+1)+1) (s.radius-1)
      s.word (j-1) hb hp.2 (by omega)
    rw [show j-1+1=j by omega,show j-1+2=j+1 by omega,hw,
      digit_mod (2^p) v (s.radius+1) (j-1) hb (by omega),
      digit_mod (2^p) v (s.radius+1) (j+1) hb (by omega),
      digit_mod (2^p) v (s.radius+1) j hb (by omega)] at ht
    rw [coeff_digit hs hmass he hv (j-1),coeff_digit hs hmass he hv (j+1),
      coeff_digit hs hmass he hv j]
    exact_mod_cast ht

theorem replicate_rep (p n r : ℕ) (hb : 1<(2:ℕ)^p) :
    LayerRep p 0 r (List.replicate n State.init) := by
  induction n generalizing r with
  | zero => trivial
  | succ n ih =>
    have hp : State.init.Rep (2^p) (row r 0) := by
      rw [row_zero_index]
      exact State.init_rep _ hb
    exact ⟨hp,ih _⟩

def runCheck (p : ℕ) : ℕ → List State → ℕ → Bool
  | 0,_,_ => true
  | n+1,state,m =>
    let next := nextLayers p m 0 state
    (if 3≤m+1 then (next.headD State.init).check p (m+1) else true) &&
      runCheck p n next (m+1)

theorem runCheck_sound (p n m : ℕ) (state : List State)
    (hrep : LayerRep p m 0 state) (hcap : m+n<2^(state.length-1))
    (h : runCheck p n state m=true)
    (j k : ℕ) (hj : 3≤j) (hlo : m<j) (hhi : j≤m+n) (hk : 1≤k) :
    (numB (2*j)).coeff (k-1)*(numB (2*j)).coeff (k+1)≤
      ((numB (2*j)).coeff k)^2 := by
  induction n generalizing m state with
  | zero => omega
  | succ n ih =>
    let next := nextLayers p m 0 state
    have hlen : next.length=state.length := nextLayers_length p m 0 state
    have hc : m+1<2^(0+state.length-1) := by simpa using (show m+1<2^(state.length-1) by omega)
    have hrep' : LayerRep p (m+1) 0 next := nextLayers_rep p m 0 state hrep hc
    have hcap' : m+1+n<2^(next.length-1) := by rw [hlen]; omega
    change ((if 3≤m+1 then (next.headD State.init).check p (m+1) else true) &&
      runCheck p n next (m+1))=true at h
    have hp := Bool.and_eq_true_iff.mp h
    by_cases hje : j=m+1
    · have h3 : 3≤m+1 := by omega
      have hr := hp.1
      rw [ite_eq_left h3] at hr
      have hne : next ≠ [] := by
        intro he
        rw [he] at hcap'
        simp at hcap'
      have hs := head_rep p (m+1) 0 next hne hrep'
      rw [hje]
      exact (next.headD State.init).check_sound p (m+1) h3 hs hr k hk
    · exact ih (m+1) next hrep' hcap' hp.2 (by omega) (by omega)

def certificate (M p d : ℕ) : Bool := runCheck p M (List.replicate d State.init) 0

theorem certificate_sound (M p d : ℕ) (hb : 1<(2:ℕ)^p) (hcap : M<2^(d-1))
    (h : certificate M p d=true) (m k : ℕ) (hm : 3≤m) (hhi : m≤M) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  exact runCheck_sound p M 0 (List.replicate d State.init) (replicate_rep p d 0 hb)
    (by simpa using hcap) h m k hm (by omega) (by omega) hk

/-- The proposed analytic cutoff needs this exact finite range; the
literal executable acceptance remains a separate kernel obligation. -/
theorem finite_through2047 (h : certificate 2047 8192 12=true)
    (m k : ℕ) (hm : 3≤m) (hhi : m≤2047) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 :=
  certificate_sound 2047 8192 12 (Nat.one_lt_pow (by omega) (by omega)) (by decide) h m k hm hhi hk

end Swarm.BBFM7.HalfPacked

#print axioms Swarm.BBFM7.HalfPacked.nextLayers_rep
#print axioms Swarm.BBFM7.HalfPacked.checkRange_sound
#print axioms Swarm.BBFM7.HalfPacked.certificate_sound
