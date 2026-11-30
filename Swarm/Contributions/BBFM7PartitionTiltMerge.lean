import BBFM.Binary.Results
import Mathlib.Tactic

/-!
A source-specific injection for the distribution of binary multiplicities
under positive exponential tilting. The analytic Fourier/variation argument
using this injection is in the accompanying note.
-/
open Finset BinaryResearch

namespace Swarm.BBFM7.PartitionTiltMerge

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section

private lemma mem_of_count_two (s : Multiset ℕ) (d : ℕ)
    (h : 2 ≤ s.count d) : d ∈ s := by
  by_contra hn
  have hz := Multiset.count_eq_zero.mpr hn
  omega

private lemma split_two (s : Multiset ℕ) (d : ℕ)
    (h : 2 ≤ s.count d) :
    d ::ₘ d ::ₘ ((s.erase d).erase d) = s := by
  have h1 := mem_of_count_two s d h
  have he := Multiset.cons_erase h1
  have h2 : d ∈ s.erase d := by
    rw [← Multiset.count_pos, Multiset.count_erase_self]
    omega
  rw [Multiset.cons_erase h2, he]

/-- Merge two copies of a dyadic part into a single copy of its double.
The total partition weight and the binary-part predicate are preserved. -/
def mergeOnce {n : ℕ} (p : Part n) (d : ℕ)
    (hd : ∃ j : ℕ, d = 2^j) (h : 2 ≤ p.val.parts.count d) : Part n := by
  have hdpos : 0 < d := by obtain ⟨j, rfl⟩ := hd; positivity
  refine ⟨{ parts := (2*d) ::ₘ ((p.val.parts.erase d).erase d),
            parts_pos := ?_, parts_sum := ?_ }, ?_⟩
  · intro i hi
    rcases Multiset.mem_cons.mp hi with hi | hi
    · subst i
      omega
    · exact p.val.parts_pos
        (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hi))
  · have he := congrArg Multiset.sum (split_two p.val.parts d h)
    simp only [Multiset.sum_cons, p.val.parts_sum] at he
    simp only [Multiset.sum_cons]
    omega
  · intro i hi
    rcases Multiset.mem_cons.mp hi with hi | hi
    · subst i
      obtain ⟨j, hj⟩ := hd
      exact ⟨j+1, by rw [hj, pow_succ']⟩
    · exact p.property i
        (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hi))

lemma mergeOnce_parts {n : ℕ} (p : Part n) (d : ℕ)
    (hd : ∃ j : ℕ, d = 2^j) (h : 2 ≤ p.val.parts.count d) :
    (mergeOnce p d hd h).val.parts =
      (2*d) ::ₘ ((p.val.parts.erase d).erase d) := rfl

theorem mergeOnce_injective {n : ℕ} (p q : Part n) (d : ℕ)
    (hd : ∃ j : ℕ, d = 2^j)
    (hp : 2 ≤ p.val.parts.count d) (hq : 2 ≤ q.val.parts.count d)
    (he : mergeOnce p d hd hp = mergeOnce q d hd hq) : p = q := by
  have hm := congrArg (fun r : Part n => r.val.parts) he
  rw [mergeOnce_parts, mergeOnce_parts] at hm
  have hr := congrArg (fun s : Multiset ℕ => s.erase (2*d)) hm
  simp only [Multiset.erase_cons_head] at hr
  apply Subtype.ext
  apply Nat.Partition.ext
  calc
    p.val.parts = d ::ₘ d ::ₘ ((p.val.parts.erase d).erase d) :=
      (split_two _ _ hp).symm
    _ = d ::ₘ d ::ₘ ((q.val.parts.erase d).erase d) := by rw [hr]
    _ = q.val.parts := split_two _ _ hq

/-- Count balance also records the unchanged coordinates. -/
theorem mergeOnce_count {n : ℕ} (p : Part n) (d x : ℕ)
    (hd : ∃ j : ℕ, d = 2^j) (h : 2 ≤ p.val.parts.count d) :
    (mergeOnce p d hd h).val.parts.count x + (if x=d then 2 else 0) =
      p.val.parts.count x + (if x=2*d then 1 else 0) := by
  have hdpos : 0 < d := by obtain ⟨j, rfl⟩ := hd; positivity
  have hm : (mergeOnce p d hd h).val.parts.count x =
      (((p.val.parts.erase d).erase d).count x) + (if x=2*d then 1 else 0) := by
    rw [mergeOnce_parts, Multiset.count_cons]
  have he := congrArg (Multiset.count x) (split_two p.val.parts d h)
  rw [Multiset.count_cons, Multiset.count_cons] at he
  rw [hm]
  by_cases h1 : x=d
  · subst x
    by_cases h2 : d=2*d
    · omega
    · simp [h2] at he ⊢
      omega
  · by_cases h2 : x=2*d
    · subst x
      have h1' : 2*d ≠ d := by omega
      simp [h1'] at he ⊢
    · simp [h1,h2] at he ⊢

def weight {n : ℕ} (w : ℕ → ℝ) (p : Part n) : ℝ :=
  (p.val.parts.map w).prod

private lemma map_prod_nonneg (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d)
    (s : Multiset ℕ) : 0 ≤ (s.map w).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    simpa only [Multiset.map_cons, Multiset.prod_cons] using mul_nonneg (hw d) ih

lemma weight_nonneg {n : ℕ} (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d)
    (p : Part n) : 0 ≤ weight w p :=
  map_prod_nonneg w hw p.val.parts

/-- Exact weight payment for merging, independently of n and all other counts. -/
theorem mergeOnce_weight {n : ℕ} (w : ℕ → ℝ) (p : Part n) (d : ℕ)
    (hd : ∃ j : ℕ, d = 2^j) (h : 2 ≤ p.val.parts.count d) :
    w (2*d) * weight w p = (w d)^2 * weight w (mergeOnce p d hd h) := by
  let s := (p.val.parts.erase d).erase d
  have hpre : weight w p = w d * (w d * (s.map w).prod) := by
    unfold weight
    change (p.val.parts.map w).prod = _
    rw [← split_two p.val.parts d h]
    simp only [Multiset.map_cons, Multiset.prod_cons, s]
  have hpost : weight w (mergeOnce p d hd h) = w (2*d) * (s.map w).prod := by
    unfold weight
    rw [mergeOnce_parts]
    simp only [Multiset.map_cons, Multiset.prod_cons, s]
  rw [hpre,hpost]
  ring

def mass {n : ℕ} (w : ℕ → ℝ) (S : Finset (Part n)) : ℝ :=
  ∑ p ∈ S, weight w p

/-- The weighted injection on actual binary partitions pays exactly the
single-merge factor, including when the domain is a constrained class. -/
theorem mass_merge_le {n : ℕ} (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (d : ℕ) (hd : ∃ j : ℕ, d = 2^j) (hwd : 0 < w (2*d))
    (S T : Finset (Part n))
    (hdom : ∀ p ∈ S, 2 ≤ p.val.parts.count d)
    (hmap : ∀ p (hp : p ∈ S), mergeOnce p d hd (hdom p hp) ∈ T) :
    mass w S ≤ (w d)^2 / w (2*d) * mass w T := by
  classical
  let f : {p // p ∈ S} → Part n := fun p => mergeOnce p.val d hd (hdom p.val p.property)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact mergeOnce_injective a.val b.val d hd
      (hdom a.val a.property) (hdom b.val b.property) hab
  have hsub : S.attach.image f ⊆ T := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact hmap a.val a.property
  have him : mass w (S.attach.image f) = ∑ a ∈ S.attach, weight w (f a) := by
    unfold mass
    exact Finset.sum_image (fun a _ b _ hab => hf hab)
  have hterm (a : {p // p ∈ S}) :
      weight w a.val = (w d)^2 / w (2*d) * weight w (f a) := by
    have he := mergeOnce_weight w a.val d hd (hdom a.val a.property)
    change w (2*d) * weight w a.val = (w d)^2 * weight w (f a) at he
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (ne_of_gt hwd)).mpr (by simpa only [mul_comm (weight w a.val) (w (2*d))] using he)
  calc
    mass w S = ∑ a ∈ S.attach, weight w a.val := by
      rw [mass]
      exact (Finset.sum_attach S (fun p => weight w p)).symm
    _ = ∑ a ∈ S.attach, (w d)^2 / w (2*d) * weight w (f a) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hterm a
    _ = (w d)^2 / w (2*d) * mass w (S.attach.image f) := by
      rw [him, Finset.mul_sum]
    _ ≤ (w d)^2 / w (2*d) * mass w T := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold mass
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => weight_nonneg w hw p)

def tailSet {n : ℕ} (C : Part n → Prop) (d b t : ℕ) : Finset (Part n) := by
  classical
  exact Finset.univ.filter (fun p => C p ∧ b+2*t ≤ p.val.parts.count d)

lemma mem_tailSet {n : ℕ} (C : Part n → Prop) (d b t : ℕ) (p : Part n) :
    p ∈ tailSet C d b t ↔ C p ∧ b+2*t ≤ p.val.parts.count d := by
  classical
  simp [tailSet]

/-- All-size geometric multiplicity tail. The class may impose a lower
bound b on the count (e.g. b=2 for the geometric summand at stride one). -/
theorem mass_tail_le {n : ℕ} (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (d b : ℕ) (hd : ∃ j : ℕ, d = 2^j) (hwd : 0 < w (2*d))
    (C : Part n → Prop)
    (hstable : ∀ p (h : 2 ≤ p.val.parts.count d), C p →
      b+2 ≤ p.val.parts.count d → C (mergeOnce p d hd h))
    (t : ℕ) :
    mass w (tailSet C d b t) ≤ ((w d)^2 / w (2*d))^t * mass w (tailSet C d b 0) := by
  have hdpos : 0 < d := by obtain ⟨j, rfl⟩ := hd; positivity
  have hdne : d ≠ 2*d := by omega
  induction t with
  | zero => simp
  | succ t ih =>
    have hdom (p : Part n) (hp : p ∈ tailSet C d b (t+1)) :
        2 ≤ p.val.parts.count d := by
      have hc := ((mem_tailSet C d b (t+1) p).mp hp).2
      omega
    have hmap (p : Part n) (hp : p ∈ tailSet C d b (t+1)) :
        mergeOnce p d hd (hdom p hp) ∈ tailSet C d b t := by
      have hc := (mem_tailSet C d b (t+1) p).mp hp
      apply (mem_tailSet C d b t _).mpr
      refine ⟨hstable p _ hc.1 (by omega), ?_⟩
      have he := mergeOnce_count p d d hd (hdom p hp)
      simp [hdne] at he
      omega
    calc
      mass w (tailSet C d b (t+1)) ≤
          (w d)^2 / w (2*d) * mass w (tailSet C d b t) :=
        mass_merge_le w hw d hd hwd _ _ hdom hmap
      _ ≤ (w d)^2 / w (2*d) *
          (((w d)^2 / w (2*d))^t * mass w (tailSet C d b 0)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

def tiltWeight (x : ℝ) (d : ℕ) : ℝ := 1/(1+x^d)

theorem tilt_ratio (x : ℝ) (hx : 0 < x) (d : ℕ) :
    (tiltWeight x d)^2 / tiltWeight x (2*d) =
      (1+x^(2*d))/(1+x^d)^2 := by
  have ha : 1+x^d ≠ 0 := by positivity
  have hb : 1+x^(2*d) ≠ 0 := by positivity
  unfold tiltWeight
  field_simp [ha,hb]

/-- The A class is unchanged by merging above the first stride, or
by merging at stride one while leaving at least two ones. -/
theorem geometric_class_stable {n : ℕ} (p : Part n) (d : ℕ)
    (hd : ∃ j : ℕ, d = 2^j) (h : 2 ≤ p.val.parts.count d)
    (ha : 2 ≤ p.val.parts.count 1)
    (hb : (if d=1 then 2 else 0)+2 ≤ p.val.parts.count d) :
    2 ≤ (mergeOnce p d hd h).val.parts.count 1 := by
  have hdpos : 0 < d := by obtain ⟨j, rfl⟩ := hd; positivity
  have he := mergeOnce_count p d 1 hd h
  by_cases h1 : d=1
  · subst d
    norm_num at he hb
    omega
  · have h2 : 1 ≠ 2*d := by omega
    simp [h1,Ne.symm h1,h2] at he
    omega

theorem smoothing_class_stable {n : ℕ} (p : Part n) (d : ℕ)
    (hd : ∃ j : ℕ, d = 2^j) (h : 2 ≤ p.val.parts.count d)
    (hb : p.val.parts.count 1 = 0) :
    (mergeOnce p d hd h).val.parts.count 1 = 0 := by
  have hdpos : 0 < d := by obtain ⟨j, rfl⟩ := hd; positivity
  have h1 : d ≠ 1 := by intro he; subst d; omega
  have h2 : 1 ≠ 2*d := by omega
  have he := mergeOnce_count p d 1 hd h
  simp [h1,Ne.symm h1,h2,hb] at he
  exact Multiset.count_eq_zero.mpr he

/-- Geometric multiplicity-tail estimate in the literal A family. -/
theorem tilted_geometric_tail {n : ℕ} (x : ℝ) (hx : 0 < x)
    (d : ℕ) (hd : ∃ j : ℕ, d=2^j) (t : ℕ) :
    mass (tiltWeight x) (tailSet (fun p : Part n => 2 ≤ p.val.parts.count 1)
      d (if d=1 then 2 else 0) t) ≤
      ((1+x^(2*d))/(1+x^d)^2)^t *
      mass (tiltWeight x) (tailSet (fun p : Part n => 2 ≤ p.val.parts.count 1)
      d (if d=1 then 2 else 0) 0) := by
  rw [← tilt_ratio x hx d]
  exact mass_tail_le (tiltWeight x) (fun j => by unfold tiltWeight; positivity)
    d _ hd (by unfold tiltWeight; positivity) _
    (fun p h ha hb => geometric_class_stable p d hd h ha hb) t

/-- Geometric multiplicity-tail estimate in the literal B family. -/
theorem tilted_smoothing_tail {n : ℕ} (x : ℝ) (hx : 0 < x)
    (d : ℕ) (hd : ∃ j : ℕ, d=2^j) (t : ℕ) :
    mass (tiltWeight x) (tailSet (fun p : Part n => p.val.parts.count 1 = 0) d 0 t) ≤
      ((1+x^(2*d))/(1+x^d)^2)^t *
      mass (tiltWeight x) (tailSet (fun p : Part n => p.val.parts.count 1 = 0) d 0 0) := by
  rw [← tilt_ratio x hx d]
  exact mass_tail_le (tiltWeight x) (fun j => by unfold tiltWeight; positivity)
    d 0 hd (by unfold tiltWeight; positivity) _
    (fun p h hb _ => smoothing_class_stable p d hd h hb) t

/-- Unrestricted partition class. -/
theorem tilted_full_tail {n : ℕ} (x : ℝ) (hx : 0 < x)
    (d : ℕ) (hd : ∃ j : ℕ, d=2^j) (t : ℕ) :
    mass (tiltWeight x) (tailSet (fun _ : Part n => True) d 0 t) ≤
      ((1+x^(2*d))/(1+x^d)^2)^t *
      mass (tiltWeight x) (tailSet (fun _ : Part n => True) d 0 0) := by
  rw [← tilt_ratio x hx d]
  exact mass_tail_le (tiltWeight x) (fun j => by unfold tiltWeight; positivity)
    d 0 hd (by unfold tiltWeight; positivity) _ (fun _ _ _ _ => trivial) t

end
end Swarm.BBFM7.PartitionTiltMerge

#print axioms Swarm.BBFM7.PartitionTiltMerge.tilted_geometric_tail
#print axioms Swarm.BBFM7.PartitionTiltMerge.tilted_smoothing_tail
#print axioms Swarm.BBFM7.PartitionTiltMerge.tilted_full_tail
