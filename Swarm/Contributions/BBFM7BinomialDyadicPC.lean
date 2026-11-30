import Swarm.Contributions.BBFM7DyadicDefect
import Mathlib.Data.Nat.Choose.Basic

open Finset BinaryResearch
namespace Swarm.BBFM7.NonlocalPC

/-- Integer-indexed binomial coefficients, extended by zero. -/
def chooseZ (p : ℕ) (t : ℤ) : ℤ :=
  if 0 ≤ t then (p.choose t.toNat : ℤ) else 0

lemma chooseZ_nonneg (p : ℕ) (t : ℤ) : 0 ≤ chooseZ p t := by
  unfold chooseZ
  split_ifs <;> positivity

lemma chooseZ_neg (p : ℕ) {t : ℤ} (ht : t < 0) : chooseZ p t = 0 := by
  simp [chooseZ,not_le.mpr ht]

lemma chooseZ_large (p : ℕ) {t : ℤ} (ht : (p:ℤ) < t) : chooseZ p t = 0 := by
  have h0 : 0 ≤ t := by omega
  have h1 : p < t.toNat := by omega
  simp [chooseZ,h0,Nat.choose_eq_zero_of_lt h1]

lemma chooseZ_bounds (p : ℕ) (t : ℤ) (h : chooseZ p t ≠ 0) :
    0 ≤ t ∧ t ≤ (p:ℤ) := by
  constructor
  · by_contra! hn
    exact h (chooseZ_neg p hn)
  · by_contra! hn
    exact h (chooseZ_large p hn)

lemma chooseZ_adj (p : ℕ) (t : ℤ) :
    t*chooseZ p t = ((p:ℤ)-t+1)*chooseZ p (t-1) := by
  by_cases ht : t ≤ 0
  · rw [chooseZ_neg p (by omega : t-1<0),mul_zero]
    rcases eq_or_lt_of_le ht with he|hl
    · rw [he,zero_mul]
    · rw [chooseZ_neg p hl,mul_zero]
  by_cases hb : (p:ℤ)+1 < t
  · rw [chooseZ_large p (by omega : (p:ℤ)<t),
        chooseZ_large p (by omega : (p:ℤ)<t-1)]
    ring
  let k := (t-1).toNat
  have hk : k ≤ p := by dsimp [k]; omega
  have ht1 : t = (k:ℤ)+1 := by dsimp [k]; omega
  have htn : t.toNat = k+1 := by omega
  have htn' : (t-1).toNat = k := rfl
  have hn := Nat.choose_succ_right_eq p k
  have hz : (p.choose (k+1):ℤ)*((k:ℤ)+1) =
      (p.choose k:ℤ)*((p:ℤ)-(k:ℤ)) := by
    have hc := congrArg (fun z : ℕ => (z:ℤ)) hn
    push_cast [Nat.cast_sub hk] at hc
    exact hc
  rw [chooseZ,ite_eq_left (by omega),chooseZ,ite_eq_left (by omega),htn,htn',ht1]
  linear_combination hz

lemma chooseZ_pascal (p : ℕ) (t : ℤ) :
    chooseZ (p+1) t = chooseZ p t + chooseZ p (t-1) := by
  by_cases hn : t<0
  · rw [chooseZ_neg _ hn,chooseZ_neg _ hn,chooseZ_neg _ (by omega : t-1<0)]
    ring
  by_cases hz : t=0
  · subst t
    simp [chooseZ]
  let k := (t-1).toNat
  have htn : t.toNat = k+1 := by dsimp [k]; omega
  have ht' : 0≤t-1 := by omega
  rw [chooseZ,ite_eq_left (by omega),chooseZ,ite_eq_left (by omega),chooseZ,ite_eq_left ht',htn]
  change ((p+1).choose (k+1):ℤ) = (p.choose (k+1):ℤ)+(p.choose k:ℤ)
  rw [Nat.choose_succ_succ]
  push_cast
  ring

def maskU (p : ℕ) (h i : ℤ) : ℤ := chooseZ p (h-2*i)
def maskV (p : ℕ) (h i : ℤ) : ℤ := chooseZ p (h-2*i-1)

/-- Consecutive binomial columns have the required ordered minor signs. -/
lemma mask_wedge_nonneg (p : ℕ) (h i j : ℤ) (hij : i≤j) :
    0≤wedge (maskU p h) (maskV p h) i j := by
  unfold wedge maskU maskV
  let x := h-2*i
  let y := h-2*j
  change 0≤chooseZ p (x-1)*chooseZ p y-chooseZ p x*chooseZ p (y-1)
  have hxy : y≤x := by dsimp [x,y]; omega
  by_cases hx : chooseZ p x=0
  · rw [hx,zero_mul,sub_zero]
    exact mul_nonneg (chooseZ_nonneg _ _) (chooseZ_nonneg _ _)
  by_cases hy : chooseZ p (y-1)=0
  · rw [hy,mul_zero,sub_zero]
    exact mul_nonneg (chooseZ_nonneg _ _) (chooseZ_nonneg _ _)
  have hxb := chooseZ_bounds p x hx
  have hyb := chooseZ_bounds p (y-1) hy
  have hx' : 0<(p:ℤ)-x+1 := by omega
  have hy' : 0<(p:ℤ)-y+1 := by omega
  have he := chooseZ_adj p x
  have hf := chooseZ_adj p y
  have hid : ((p:ℤ)-x+1)*((p:ℤ)-y+1)*
      (chooseZ p (x-1)*chooseZ p y-chooseZ p x*chooseZ p (y-1)) =
      ((p:ℤ)+1)*(x-y)*chooseZ p x*chooseZ p y := by
    linear_combination -((p:ℤ)-y+1)*chooseZ p y*he+((p:ℤ)-x+1)*chooseZ p x*hf
  have hpos := mul_nonneg (mul_nonneg (mul_nonneg (show 0≤(p:ℤ)+1 by omega)
      (sub_nonneg.mpr hxy)) (chooseZ_nonneg p x)) (chooseZ_nonneg p y)
  rw [←hid] at hpos
  exact nonneg_of_mul_nonneg_left hpos (mul_pos hx' hy')

def rawMoment (s : Finset ℤ) (u f : ℤ → ℤ) : ℤ :=
  weighted s u (fun i => i*f i)

lemma moment_eq_raw (s : Finset ℤ) (u f : ℤ → ℤ) :
    moment s u f=rawMoment s u (next f)-rawMoment s u f := by
  unfold moment rawMoment weighted diff next
  simp only [mul_sub,sum_sub_distrib]

/-- Zero-extended reindexing: both a nonzero mask entry and its shift
must lie in the summation domain. -/
lemma shift_weighted (s : Finset ℤ) (v f : ℤ → ℤ)
    (hs : ∀ i, v i≠0 → i∈s ∧ i+1∈s) :
    weighted s (fun i => v (i-1)) f = weighted s v (next f) := by
  classical
  let t := s.image (fun i : ℤ => i+1)
  have h₁ : (∑ i ∈ s, v (i-1)*f i) =
      ∑ i ∈ s∪t, v (i-1)*f i := by
    apply sum_subset (subset_union_left)
    intro i hi hn
    have hz : v (i-1)=0 := by
      by_contra hh
      have hm := (hs (i-1) hh).2
      have he : i-1+1=i := by ring
      rw [he] at hm
      exact hn hm
    rw [hz,zero_mul]
  have h₂ : (∑ i ∈ t, v (i-1)*f i) =
      ∑ i ∈ s∪t, v (i-1)*f i := by
    apply sum_subset (subset_union_right)
    intro i hi hn
    have hz : v (i-1)=0 := by
      by_contra hh
      apply hn
      exact mem_image.mpr ⟨i-1,(hs (i-1) hh).1,by ring⟩
    rw [hz,zero_mul]
  unfold weighted next
  rw [h₁,←h₂]
  dsimp [t]
  rw [Finset.sum_image (by intro a ha b hb hab; omega)]
  apply sum_congr rfl
  intro i hi
  rw [show i+1-1=i by ring]

lemma rawMoment_shift (s : Finset ℤ) (v f : ℤ → ℤ)
    (hs : ∀ i, v i≠0 → i∈s ∧ i+1∈s) :
    rawMoment s (fun i => v (i-1)) f =
      rawMoment s v (next f)+weighted s v (next f) := by
  unfold rawMoment
  rw [shift_weighted s v (fun i => i*f i) hs]
  unfold weighted next
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

lemma raw_relation (s : Finset ℤ) (u v f : ℤ → ℤ) (a b : ℤ)
    (hw : ∀ i, 2*i*(u i+v i)=a*u i+b*v i) :
    2*(rawMoment s u f+rawMoment s v f)=
      a*weighted s u f+b*weighted s v f := by
  unfold rawMoment weighted
  simp only [mul_add,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hh := congrArg (fun z : ℤ => z*f i) (hw i)
  dsimp at hh
  linear_combination hh

/-- The two first-moment identities used in the exact quadratic defect
decomposition. They are consequences of the adjacent binomial identity. -/
theorem binomial_moments (s : Finset ℤ) (p : ℕ) (h : ℤ) (f : ℤ → ℤ)
    (hv : ∀ i, maskV p h i≠0 → i∈s ∧ i+1∈s) :
    let u := maskU p h
    let v := maskV p h
    (2*moment s u f =
      h*weighted s u (next f)+((p:ℤ)-h)*weighted s u f-(p:ℤ)*weighted s v (next f)) ∧
    (2*moment s v f =
      (h-1)*weighted s v (next f)-(p:ℤ)*weighted s u f+((p:ℤ)-h+1)*weighted s v f) := by
  dsimp only
  let u := maskU p h
  let v := maskV p h
  have ha : ∀ i, 2*i*(u i+v i)=h*u i-((p:ℤ)-h+1)*v i := by
    intro i
    dsimp [u,v,maskU,maskV]
    have he := chooseZ_adj p (h-2*i)
    linear_combination -he
  have hb : ∀ i, 2*i*(u i+v (i-1))=(h+1)*v (i-1)-((p:ℤ)-h)*u i := by
    intro i
    dsimp [u,v,maskU,maskV]
    rw [show h-2*(i-1)-1=h-2*i+1 by ring]
    have he := chooseZ_adj p (h-2*i+1)
    rw [show h-2*i+1-1=h-2*i by ring] at he
    linear_combination -he
  have h1 := raw_relation s u v f h (-((p:ℤ)-h+1)) (by
    intro i; rw [ha]; ring)
  have h2 := raw_relation s u v (next f) h (-((p:ℤ)-h+1)) (by
    intro i; rw [ha]; ring)
  have h3 := raw_relation s u (fun i=>v (i-1)) f (-((p:ℤ)-h)) (h+1) (by
    intro i; rw [hb]; ring)
  rw [rawMoment_shift s v f hv,shift_weighted s v f hv] at h3
  change (2*moment s u f = _) ∧ (2*moment s v f = _)
  rw [moment_eq_raw,moment_eq_raw]
  constructor
  · linear_combination h2-h3
  · linear_combination h3-h1

/-- Binomial refinement preserves PC at the same parameter, with no
symmetry hypothesis. This statement uses the exact split kernel. -/
theorem binomial_dyadic_pc (s : Finset ℤ) (p : ℕ) (h : ℤ) (f : ℤ → ℤ)
    (hv : ∀ i, maskV p h i≠0 → i∈s ∧ i+1∈s)
    (hn : ∀ z, 0≤f z) (hc : Cross f)
    (hpc : ∀ z, PowerConcaveAt (p:ℤ) (f (z-1)) (f z) (f (z+1))) :
    let u := maskU p h
    let v := maskV p h
    PowerConcaveAt (p:ℤ) (weighted s u f+weighted s v f)
      (weighted s u f+weighted s v (next f))
      (weighted s u (next f)+weighted s v (next f)) := by
  dsimp only
  obtain ⟨hU,hV⟩ := binomial_moments s p h f hv
  apply dyadic_pc_from_moments s (p:ℤ) h _ _ f hU hV
  · intro i hi j hj hij
    exact mask_wedge_nonneg p h i j hij
  · intro i hi j hj hij
    exact nonlocal_nonneg (p:ℤ) f (by omega) hn hc hpc i j hij

/-- Actual integer-indexed dyadic convolution coefficient, on a finite
summation domain containing the relevant mask supports. -/
def binomialRefinedAt (s : Finset ℤ) (p : ℕ) (f : ℤ → ℤ) (k : ℤ) : ℤ :=
  ∑ i ∈ s, chooseZ (p+1) (k-2*i)*f i

lemma weighted_add (s : Finset ℤ) (u v f : ℤ → ℤ) :
    weighted s (fun i => u i+v i) f =
      weighted s u f+weighted s v f := by
  unfold weighted
  simp only [add_mul,sum_add_distrib]

theorem binomial_refined_split (s : Finset ℤ) (p : ℕ) (h : ℤ) (f : ℤ → ℤ)
    (hu : ∀ i, maskU p h i≠0 → i∈s ∧ i+1∈s)
    (hv : ∀ i, maskV p h i≠0 → i∈s ∧ i+1∈s) :
    let u := maskU p h
    let v := maskV p h
    (binomialRefinedAt s p f h=weighted s u f+weighted s v f) ∧
    (binomialRefinedAt s p f (h+1)=weighted s u f+weighted s v (next f)) ∧
    (binomialRefinedAt s p f (h+2)=weighted s u (next f)+weighted s v (next f)) := by
  dsimp only
  have ha : ∀ i, chooseZ (p+1) (h-2*i)=maskU p h i+maskV p h i := by
    intro i; exact chooseZ_pascal p (h-2*i)
  have hb : ∀ i, chooseZ (p+1) (h+1-2*i)=maskU p h i+maskV p h (i-1) := by
    intro i
    rw [chooseZ_pascal]
    unfold maskU maskV
    rw [show h+1-2*i-1=h-2*i by ring,show h-2*(i-1)-1=h+1-2*i by ring]
    ring
  have hc : ∀ i, chooseZ (p+1) (h+2-2*i)=maskU p h (i-1)+maskV p h (i-1) := by
    intro i
    rw [chooseZ_pascal]
    unfold maskU maskV
    rw [show h-2*(i-1)=h+2-2*i by ring]
  constructor
  · unfold binomialRefinedAt
    simp_rw [ha,add_mul,sum_add_distrib]
    rfl
  constructor
  · unfold binomialRefinedAt
    simp_rw [hb,add_mul,sum_add_distrib]
    change weighted s (maskU p h) f+weighted s (fun i=>maskV p h (i-1)) f=_
    rw [shift_weighted s (maskV p h) f hv]
  · unfold binomialRefinedAt
    simp_rw [hc,add_mul,sum_add_distrib]
    change weighted s (fun i=>maskU p h (i-1)) f+
      weighted s (fun i=>maskV p h (i-1)) f=_
    rw [shift_weighted s (maskU p h) f hu,shift_weighted s (maskV p h) f hv]

/-- Minimal unsigned dyadic refinement, proved by summing nonlocal PC
defects against nonnegative binomial minors. -/
theorem binomial_refined_pc (s : Finset ℤ) (p : ℕ) (h : ℤ) (f : ℤ → ℤ)
    (hu : ∀ i, maskU p h i≠0 → i∈s ∧ i+1∈s)
    (hv : ∀ i, maskV p h i≠0 → i∈s ∧ i+1∈s)
    (hn : ∀ z, 0≤f z) (hc : Cross f)
    (hpc : ∀ z, PowerConcaveAt (p:ℤ) (f (z-1)) (f z) (f (z+1))) :
    PowerConcaveAt (p:ℤ) (binomialRefinedAt s p f h)
      (binomialRefinedAt s p f (h+1)) (binomialRefinedAt s p f (h+2)) := by
  obtain ⟨ha,hb,hc'⟩ := binomial_refined_split s p h f hu hv
  rw [ha,hb,hc']
  exact binomial_dyadic_pc s p h f hv hn hc hpc

end Swarm.BBFM7.NonlocalPC
