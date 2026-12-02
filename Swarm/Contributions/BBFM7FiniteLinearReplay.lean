import Swarm.Contributions.BBFM7FiniteLinearGuard

open Polynomial BinaryResearch BinaryCertificate

namespace Swarm.BBFM7.FiniteLinearGuard
open Swarm.BBFM7.ModularFiniteStream

/-- Structural recursion on the binary length, not a sum over n terms. -/
def centerFast : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,n => n/2+2*centerFast d (n/2)

theorem centerFast_eq (d n : ℕ) (h : n<2^d) :
    centerFast d n=center n := by
  induction d generalizing n with
  | zero =>
    have hn : n=0 := by simp at h; omega
    subst n
    simp [centerFast,center]
  | succ d ih =>
    have hh : n/2<2^d := by rw [pow_succ] at h; omega
    rw [centerFast,ih _ hh]
    by_cases he : n%2=0
    · conv_rhs => rw [show n=2*(n/2) by omega,center_double]
    · conv_rhs => rw [show n=2*(n/2)+1 by omega,center_odd,center_double]

theorem digit_eq (p x i : ℕ) :
    RadixInterval.digit p i x=WholewordFinite.digit (2^p) x i := by
  simp [RadixInterval.digit,WholewordFinite.digit,pow_mul]

theorem source_digit (m p i : ℕ) (hm : packedEven m 1<2^p) :
    (RadixInterval.digit p i (packedEven m (2^p)):ℤ) =
      (numB (2*m)).coeff i := by
  rw [digit_eq,WholewordFinite.source_digit _ _ _ hm]

theorem coeff_le_mass (m i : ℕ) :
    (numB (2*m)).coeff i≤(packedEven m 1:ℤ) := by
  rw [←numB_eval_packed m 1,Polynomial.eval_eq_sum,Polynomial.sum_def]
  simp only [Nat.cast_one,one_pow,mul_one]
  by_cases h : i∈(numB (2*m)).support
  · exact Finset.single_le_sum (fun j _ => numB_nonneg (2*m) j) h
  · rw [Polynomial.notMem_support_iff.mp h]
    exact Finset.sum_nonneg (fun j _ => numB_nonneg (2*m) j)

theorem digit_le_mass (m p i : ℕ) (h : packedEven m 1<2^p) :
    RadixInterval.digit p i (packedEven m (2^p))≤packedEven m 1 := by
  have hh := coeff_le_mass m i
  rw [←source_digit m p i h] at hh
  exact_mod_cast hh

def rowCheck (m p mass x : ℕ) : Bool :=
  let c := centerFast 14 (2*m)
  let t := c.log2+1
  decide (2*m<2^14 ∧ mass<2^p ∧ c≤2^t) &&
    checkTree p mass t c (slice p 0 (c+2) x)

theorem rowCheck_mod (m p N mass x : ℕ)
    (h : centerFast 14 (2*m)+2≤N) :
    rowCheck m p mass (x%(2^p)^N)=rowCheck m p mass x := by
  unfold rowCheck
  have hd : (2^p)^(centerFast 14 (2*m)+2) ∣ (2^p)^N :=
    ⟨(2^p)^(N-(centerFast 14 (2*m)+2)),by rw [←pow_add,Nat.add_sub_of_le h]⟩
  simp only [slice,RadixInterval.slicePacked,Nat.mul_zero,Nat.shiftRight_zero,
    Nat.shiftLeft_zero,←pow_mul]
  have hd' : 2^(p*(centerFast 14 (2*m)+2)) ∣ 2^(p*N) := by
    simpa only [pow_mul] using hd
  rw [Nat.mod_mod_of_dvd _ hd']

theorem rowCheck_sound (m p : ℕ) (hm : 3≤m)
    (h : rowCheck m p (packedEven m 1) (packedEven m (2^p))=true)
    (k : ℕ) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  let c := centerFast 14 (2*m)
  let t := c.log2+1
  let M := packedEven m 1
  let x := packedEven m (2^p)
  change (decide (2*m<2^14 ∧ M<2^p ∧ c≤2^t) &&
    checkTree p M t c (slice p 0 (c+2) x))=true at h
  have hh := Bool.and_eq_true_iff.mp h
  obtain ⟨hmcap,hM,hcap⟩ := (of_decide_eq_true hh.1 : 2*m<2^14 ∧ M<2^p ∧ c≤2^t)
  have hc : c=center (2*m) := centerFast_eq _ _ hmcap
  apply Swarm.BBFM7Structural.coefficientLC_of_lower_half _ (center (2*m))
    (numB_shape (2*m) (by omega)) _ k hk
  intro j hj hjc
  unfold Swarm.BBFM7Structural.CoefficientLC
  have hj' : j≤c := by rwa [hc]
  have hb (i : ℕ) : RadixInterval.digit p i x≤M :=
    digit_le_mass m p i hM
  have ht := checkTree_sound p M t c (slice p 0 (c+2) x) hcap
    (slice_bound _ _ _ _ _ hb) hh.2 (j-1) (by omega)
  rw [show j-1+1=j by omega,show j-1+2=j+1 by omega] at ht
  simp only [slice_digit,ite_eq_left (by omega : j-1<c+2),
    ite_eq_left (by omega : j+1<c+2),ite_eq_left (by omega : j<c+2),Nat.zero_add] at ht
  have hz : (RadixInterval.digit p (j-1) x:ℤ)*(RadixInterval.digit p (j+1) x:ℤ)≤
      (RadixInterval.digit p j x:ℤ)^2 := by exact_mod_cast ht
  rw [source_digit m p (j-1) hM,source_digit m p (j+1) hM,
    source_digit m p j hM] at hz
  exact hz

/-- Fixed digit budget N throughout. Parallel p=0,c=0 stream computes
the exact mass, so the source-digit guard is independently certified. -/
def replay (p N : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0,_,_,_ => true
  | n+1,m,ms,vs =>
    let c := (2^p)^N
    let ms' := nextWords 0 0 m 0 ms
    let vs' := nextWords p c m 0 vs
    (if 3≤m+1 then
      decide (centerFast 14 (2*(m+1))+2≤N) &&
      rowCheck (m+1) p (ms'.headD 1) (vs'.headD (1%c))
      else true) &&
    replay p N n (m+1) ms' vs'

theorem replay_sound (p N n m : ℕ) (ms vs : List ℕ)
    (hm : Rep m 0 0 0 ms) (hv : Rep m p ((2^p)^N) 0 vs)
    (hml : 1≤ms.length) (hvl : 1≤vs.length)
    (hmc : m+n<2^(ms.length-1)) (hvc : m+n<2^(vs.length-1))
    (h : replay p N n m ms vs=true)
    (j k : ℕ) (hj : 3≤j) (hlo : m<j) (hhi : j≤m+n) (hk : 1≤k) :
    (numB (2*j)).coeff (k-1)*(numB (2*j)).coeff (k+1)≤
      ((numB (2*j)).coeff k)^2 := by
  induction n generalizing m ms vs with
  | zero => omega
  | succ n ih =>
    let c := (2^p)^N
    let ms' := nextWords 0 0 m 0 ms
    let vs' := nextWords p c m 0 vs
    have hm' : Rep (m+1) 0 0 0 ms' := next_rep m 0 0 0 ms hm (by simp; omega)
    have hv' : Rep (m+1) p c 0 vs' := next_rep m p c 0 vs hv (by simp; omega)
    have hml' : ms'.length=ms.length := next_length 0 0 m 0 ms
    have hvl' : vs'.length=vs.length := next_length p c m 0 vs
    have hmc' : m+1+n<2^(ms'.length-1) := by rw [hml']; omega
    have hvc' : m+1+n<2^(vs'.length-1) := by rw [hvl']; omega
    change ((if 3≤m+1 then decide (centerFast 14 (2*(m+1))+2≤N) &&
      rowCheck (m+1) p (ms'.headD 1) (vs'.headD (1%c))
      else true) && replay p N n (m+1) ms' vs')=true at h
    have hp := Bool.and_eq_true_iff.mp h
    by_cases he : j=m+1
    · have h3 : 3≤m+1 := by omega
      have hmn : ms'≠[] := by intro hz; rw [hz] at hml'; simp at hml'; omega
      have hvn : vs'≠[] := by intro hz; rw [hz] at hvl'; simp at hvl'; omega
      have hmhead : ms'.headD 1=packedEven (m+1) 1 := by
        simpa [value] using head_rep (m+1) 0 0 0 ms' hmn hm'
      have hvhead : vs'.headD (1%c)=packedEven (m+1) (2^p)%c := by
        simpa [value] using head_rep (m+1) p c 0 vs' hvn hv'
      have hr := hp.1
      rw [ite_eq_left h3,hmhead,hvhead] at hr
      have hq := Bool.and_eq_true_iff.mp hr
      have hcN : centerFast 14 (2*(m+1))+2≤N := of_decide_eq_true hq.1
      have hs := hq.2
      change rowCheck (m+1) p (packedEven (m+1) 1)
        (packedEven (m+1) (2^p)%(2^p)^N)=true at hs
      rw [rowCheck_mod _ _ _ _ _ hcN] at hs
      rw [he]
      exact rowCheck_sound (m+1) p h3 hs k hk
    · exact ih (m+1) ms' vs' hm' hv'
        (by rw [hml']; exact hml) (by rw [hvl']; exact hvl)
        hmc' hvc' hp.2 (by omega) (by omega)

def certificate (M p N d : ℕ) : Bool :=
  replay p N M 0 (init d 0) (init d ((2^p)^N))

theorem certificate_sound (M p N d : ℕ) (hd : 1≤d) (hcap : M<2^(d-1))
    (h : certificate M p N d=true)
    (m k : ℕ) (hm : 3≤m) (hhi : m≤M) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  exact replay_sound p N M 0 (init d 0) (init d ((2^p)^N))
    (init_rep d 0 0 0) (init_rep d p ((2^p)^N) 0)
    (by simpa [init] using hd) (by simpa [init] using hd)
    (by simpa [init] using hcap) (by simpa [init] using hcap)
    h m k hm (by omega) (by omega) hk

theorem finite_through4095
    (h : certificate 2047 8320 20483 12=true)
    (n k : ℕ) (hn : 6≤n) (hhi : n≤4095) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [numB_reduce_half n]
  exact certificate_sound 2047 8320 20483 12 (by decide) (by decide)
    h (n/2) k (by omega) (by omega) hk

end Swarm.BBFM7.FiniteLinearGuard

#print axioms Swarm.BBFM7.FiniteLinearGuard.centerFast_eq
#print axioms Swarm.BBFM7.FiniteLinearGuard.rowCheck_sound
#print axioms Swarm.BBFM7.FiniteLinearGuard.certificate_sound
#print axioms Swarm.BBFM7.FiniteLinearGuard.finite_through4095
