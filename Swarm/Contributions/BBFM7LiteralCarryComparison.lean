import Swarm.Contributions.BBFM7AggregateLoss
import Swarm.Contributions.BBFM7SourcePathMultiscale
import Swarm.Contributions.BBFM7ActualSignedArc128

/-!
Literal finite carry comparison, independent of the unverified #458 modules.
The source partition is retained as the base case of the LR induction.
Thus no coordinate-product representation, exhaustion depth, independence,
or assumed equality between a surrogate path distribution and jointExpect
is needed. The comparison box can be arbitrarily larger than the source row.
-/

open Finset Polynomial BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss
open scoped BigOperators

namespace Swarm.BBFM7.LiteralCarryComparison
noncomputable section

def gate (lo : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if lo ≤ j then u j else 0

def total (K : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (K+1), u j

def payment (K : ℕ) (u f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (K+1), u j*f j

def avg (K : ℕ) (u f : ℕ → ℝ) : ℝ :=
  payment K u f / total K u

def LR (K : ℕ) (u v : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → j ≤ K → u j*v i ≤ u i*v j

lemma gate_nn (lo : ℕ) (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j) (j : ℕ) :
    0 ≤ gate lo u j := by
  unfold gate
  split_ifs
  · exact hu j
  · exact le_rfl

lemma gate_lr (K lo hi : ℕ) (u v : ℕ → ℝ)
    (hlo : lo ≤ hi) (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (h : LR K u v) : LR K (gate lo u) (gate hi v) := by
  intro i j hij hj
  by_cases hhi : hi ≤ i
  · simp only [gate, ite_eq_left hhi, ite_eq_left (hlo.trans hhi),
      ite_eq_left (hhi.trans hij), ite_eq_left (hlo.trans (hhi.trans hij))]
    exact h i j hij hj
  · rw [show gate hi v i = 0 by simp [gate,hhi], mul_zero]
    exact mul_nonneg (gate_nn _ _ hu _) (gate_nn _ _ hv _)

lemma total_nn (K : ℕ) (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j) :
    0 ≤ total K u := Finset.sum_nonneg (fun j _ => hu j)

lemma total_pos (K : ℕ) (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j)
    (j : ℕ) (hj : j ≤ K) (hp : 0 < u j) : 0 < total K u := by
  apply hp.trans_le
  unfold total
  exact Finset.single_le_sum (fun i (_ : i ∈ range (K+1)) => hu i)
    (show j ∈ range (K+1) from mem_range.mpr (by omega))

private lemma separate (s : Finset ℕ) (u v : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, u i*v j) =
      (∑ i ∈ s, u i)*(∑ j ∈ s, v j) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- Cross-multiplied likelihood-ratio order, valid even with zero weights
and signed increasing payoffs. Both summation binders enclose all terms. -/
theorem ordered_cross (K : ℕ) (u v f : ℕ → ℝ)
    (h : LR K u v) (hf : ∀ i j, i ≤ j → j ≤ K → f i ≤ f j) :
    total K v * payment K u f ≤ total K u * payment K v f := by
  have hn : 0 ≤ ∑ i ∈ range (K+1), ∑ j ∈ range (K+1),
      (u i*v j-u j*v i)*(f j-f i) := by
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    have hi' : i ≤ K := by have := mem_range.mp hi; omega
    have hj' : j ≤ K := by have := mem_range.mp hj; omega
    rcases le_total i j with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (h i j hij hj'))
        (sub_nonneg.mpr (hf i j hij hj'))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h j i hji hi'))
        (sub_nonpos.mpr (hf j i hji hi'))
  have he : (∑ i ∈ range (K+1), ∑ j ∈ range (K+1),
      (u i*v j-u j*v i)*(f j-f i)) =
      ∑ i ∈ range (K+1), ∑ j ∈ range (K+1),
        (u i*(v j*f j)+(v i*f i)*u j-((u i*f i)*v j+v i*(u j*f j))) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [he] at hn
  simp only [sum_sub_distrib, sum_add_distrib, separate] at hn
  unfold total payment
  nlinarith only [hn]

lemma avg_lr (K : ℕ) (u v f : ℕ → ℝ) (h : LR K u v)
    (hf : ∀ i j, i ≤ j → j ≤ K → f i ≤ f j)
    (hu : 0 < total K u) (hv : 0 < total K v) :
    avg K u f ≤ avg K v f := by
  unfold avg
  apply (div_le_div_iff₀ hu hv).2
  have hh := ordered_cross K u v f h hf
  nlinarith only [hh]

lemma avg_weighted_mono (K : ℕ) (u f g : ℕ → ℝ)
    (hu : 0 ≤ total K u) (h : ∀ j ≤ K, u j*f j ≤ u j*g j) :
    avg K u f ≤ avg K u g := by
  unfold avg payment
  apply div_le_div_of_nonneg_right _ hu
  exact sum_le_sum (fun j hj => h j (by have := mem_range.mp hj; omega))

lemma tail_order (K lo hi : ℕ) (u v : ℕ → ℝ) (hlo : lo ≤ hi)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (h : LR K u v) :
    total K (gate hi u)*total K (gate lo v) ≤
      total K (gate lo u)*total K (gate hi v) := by
  let f : ℕ → ℝ := fun j => if hi ≤ j then 1 else 0
  have hf : ∀ i j : ℕ, i ≤ j → j ≤ K → f i ≤ f j := by
    intro i j hij _
    by_cases hh : hi ≤ i
    · simp [f,hh,hh.trans hij]
    · simp [f,hh]
      split <;> norm_num
  have hp (w : ℕ → ℝ) : payment K (gate lo w) f = total K (gate hi w) := by
    unfold payment total
    apply sum_congr rfl
    intro j _
    by_cases hh : hi ≤ j
    · simp [gate,f,hh,hlo.trans hh]
    · simp [gate,f,hh]
  have hh := ordered_cross K (gate lo u) (gate lo v) f
    (gate_lr K lo lo u v le_rfl hu hv h) hf
  rw [hp u,hp v] at hh
  nlinarith only [hh]

def shift (R : ℕ → ℝ) : ℕ → ℝ := fun i => R (i+1)

def carry (m l : ℕ) : ℕ := (l+1-m%2)/2

lemma carry_mono (m i j : ℕ) (h : i ≤ j) : carry m i ≤ carry m j := by
  unfold carry
  omega

lemma carry_le (m j K : ℕ) (h : j ≤ K) : carry m j ≤ K := by
  unfold carry
  omega

theorem carry_literal (m l : ℕ) (hl : l ≤ m) :
    carry m l = m/2-(m-l)/2 := by
  unfold carry
  omega

/-- Free finite box, with the exact carry parity of the actual source.
Every row uses the same finite bound K, not the source capacity. -/
def freeMass (K : ℕ) : ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, _, _ => 1
  | h+1, m, R, lo => total K (gate lo (fun j =>
      R 0^j * freeMass K h (m/2) (shift R) (carry m j)))

def freeWeight (K h m : ℕ) (R : ℕ → ℝ) (j : ℕ) : ℝ :=
  R 0^j * freeMass K h (m/2) (shift R) (carry m j)

lemma freeMass_nn (K h m : ℕ) (R : ℕ → ℝ) (lo : ℕ)
    (hR : ∀ i, 0 ≤ R i) : 0 ≤ freeMass K h m R lo := by
  induction h generalizing m R lo with
  | zero => norm_num [freeMass]
  | succ h ih =>
    rw [freeMass]
    apply total_nn
    apply gate_nn
    intro j
    exact mul_nonneg (pow_nonneg (hR 0) j)
      (ih (m/2) (shift R) (carry m j) (fun i => hR (i+1)))

lemma freeWeight_nn (K h m : ℕ) (R : ℕ → ℝ) (hR : ∀ i, 0 ≤ R i)
    (j : ℕ) : 0 ≤ freeWeight K h m R j :=
  mul_nonneg (pow_nonneg (hR 0) j)
    (freeMass_nn K h (m/2) (shift R) (carry m j) (fun i => hR (i+1)))

lemma freeMass_pos (K h m : ℕ) (R : ℕ → ℝ) (lo : ℕ)
    (hR : ∀ i, 0 < R i) (hlo : lo ≤ K) : 0 < freeMass K h m R lo := by
  induction h generalizing m R lo with
  | zero => norm_num [freeMass]
  | succ h ih =>
    change 0 < total K (gate lo (freeWeight K h m R))
    apply total_pos K _ (gate_nn _ _ (freeWeight_nn K h m R (fun i => (hR i).le))) lo hlo
    rw [gate, ite_eq_left le_rfl]
    unfold freeWeight
    exact mul_pos (pow_pos (hR 0) lo)
      (ih (m/2) (shift R) (carry m lo) (fun i => hR (i+1)) (carry_le m lo K hlo))

def freeExpect (K : ℕ) : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) →
    (ℝ → ℝ) → ℕ → ℝ → ℝ
  | 0, _, _, _, F, _, x => F x
  | h+1, m, R, B, F, lo, x =>
    avg K (gate lo (freeWeight K h m R)) (fun j =>
      freeExpect K h (m/2) (shift R) (shift B) F (carry m j)
        (x+B 0*(j:ℝ)))

/-- The free law is monotone jointly in the lower cutoff and accumulated
score. No association theorem for an infinite measure is required. -/
theorem free_mono (K h m : ℕ) (R B : ℕ → ℝ) (F : ℝ → ℝ)
    (lo hi : ℕ) (x y : ℝ) (hR : ∀ i, 0 < R i) (hB : ∀ i, 0 ≤ B i)
    (hF : Monotone F) (hlo : lo ≤ hi) (hhi : hi ≤ K) (hxy : x ≤ y) :
    freeExpect K h m R B F lo x ≤ freeExpect K h m R B F hi y := by
  induction h generalizing m R B lo hi x y with
  | zero => exact hF hxy
  | succ h ih =>
    let v := freeWeight K h m R
    let f : ℕ → ℝ := fun j => freeExpect K h (m/2) (shift R) (shift B)
      F (carry m j) (x+B 0*(j:ℝ))
    let g : ℕ → ℝ := fun j => freeExpect K h (m/2) (shift R) (shift B)
      F (carry m j) (y+B 0*(j:ℝ))
    have hv : ∀ j, 0 ≤ v j := freeWeight_nn K h m R (fun i => (hR i).le)
    have hL : 0 < total K (gate lo v) := freeMass_pos K (h+1) m R lo hR (hlo.trans hhi)
    have hH : 0 < total K (gate hi v) := freeMass_pos K (h+1) m R hi hR hhi
    have hfg (j : ℕ) (hj : j ≤ K) : f j ≤ g j := by
      exact ih (m/2) (shift R) (shift B) (carry m j) (carry m j) _ _
        (fun i => hR (i+1)) (fun i => hB (i+1)) le_rfl (carry_le m j K hj)
        (by linarith only [hxy])
    have hg (i j : ℕ) (hij : i ≤ j) (hj : j ≤ K) : g i ≤ g j := by
      apply ih (m/2) (shift R) (shift B) (carry m i) (carry m j) _ _
        (fun t => hR (t+1)) (fun t => hB (t+1)) (carry_mono m i j hij)
        (carry_le m j K hj)
      have hcast : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
      have hh := mul_le_mul_of_nonneg_left hcast (hB 0)
      linarith only [hh]
    have hself : LR K v v := by
      intro i j _ _
      rw [mul_comm (v j) (v i)]
    change avg K (gate lo v) f ≤ avg K (gate hi v) g
    exact (avg_weighted_mono K _ f g hL.le
      (fun j hj => mul_le_mul_of_nonneg_left (hfg j hj) (gate_nn lo v hv j))).trans
      (avg_lr K _ _ g (gate_lr K lo hi v v hlo hv hv hself) hg hL hH)

/-- Actual source mass with genuine zero extension in lag coordinates. -/
def sourceMass (m lo : ℕ) (z : ℝ) : ℝ :=
  if lo ≤ m then mass z (prefixNumerator m (m-lo)) else 0

def blockWeight (m : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  if j ≤ m then mass z (sourceBlock m (m-j)) else 0

lemma sourceMass_nn (m lo : ℕ) (z : ℝ) (hz : 0 ≤ z) : 0 ≤ sourceMass m lo z := by
  unfold sourceMass
  split_ifs
  · exact (mass_prefix_positive m (m-lo) (Nat.sub_le m lo) z hz).le
  · exact le_rfl

lemma sourceMass_pos (m lo : ℕ) (z : ℝ) (hz : 0 ≤ z) (hlo : lo ≤ m) :
    0 < sourceMass m lo z := by
  rw [sourceMass, ite_eq_left hlo]
  exact mass_prefix_positive m (m-lo) (by omega) z hz

lemma sourceMass_anti (m lo hi : ℕ) (z : ℝ) (hz : 0 ≤ z) (hlo : lo ≤ hi) :
    sourceMass m hi z ≤ sourceMass m lo z := by
  by_cases hhi : hi ≤ m
  · rw [sourceMass, ite_eq_left hhi, sourceMass, ite_eq_left (hlo.trans hhi)]
    exact mass_prefix_mono m (m-hi) (m-lo) (by omega) (by omega) z hz
  · rw [sourceMass, ite_eq_right hhi]
    exact sourceMass_nn m lo z hz

lemma blockWeight_nn (m : ℕ) (z : ℝ) (hz : 0 ≤ z) (j : ℕ) :
    0 ≤ blockWeight m z j := by
  unfold blockWeight
  split_ifs
  · exact mass_nonnegative z hz _ (sourceBlock_nonneg m (m-j))
  · exact le_rfl

/-- Reindex the literal excess sum in the verified conditional definition.
Both ends of the comparison box are padded by zero, not clamped to an
actual source index. This works for arbitrary payoffs, including signed ones. -/
theorem source_raw (K m lo : ℕ) (z : ℝ) (f : ℕ → ℝ)
    (hm : m ≤ K) (hlo : lo ≤ m) :
    payment K (gate lo (blockWeight m z)) f =
      weighted (excessWeight m (m-lo) 0 z) (fun e => f (m-(m-lo)+e)) (m-lo+1) := by
  unfold payment weighted
  let g : ℕ → ℝ := fun j => gate lo (blockWeight m z) j * f j
  change (∑ j ∈ range (K+1), g j) = _
  have htrim : (∑ j ∈ range (K+1), g j) = ∑ j ∈ range (m+1), g j := by
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hj' : ¬ j ≤ m := by
      intro hh
      exact hj (mem_range.mpr (by omega))
    simp [g,gate,blockWeight,hj']
  have hzero : (∑ j ∈ range lo, g j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hn : ¬ lo ≤ j := by have := mem_range.mp hj; omega
    simp [g,gate,hn]
  rw [htrim, show m+1=lo+(m-lo+1) by omega, sum_range_add, hzero, zero_add]
  apply sum_congr rfl
  intro e he
  have he' : e ≤ m-lo := by have := mem_range.mp he; omega
  have hle : lo+e ≤ m := by omega
  have hidx : m-(lo+e)=m-lo-e := by omega
  have hstart : m-(m-lo)=lo := by omega
  simp [g,gate,blockWeight,excessWeight,he',hle,hidx,hstart]

theorem source_total (K m lo : ℕ) (z : ℝ) (hm : m ≤ K) :
    sourceMass m lo z = total K (gate lo (blockWeight m z)) := by
  by_cases hlo : lo ≤ m
  · have h := source_raw K m lo z (fun _ => 1) hm hlo
    simp only [payment,weighted,mul_one] at h
    rw [excess_total_source m (m-lo) (by omega) z] at h
    simpa only [sourceMass,ite_eq_left hlo,total] using h.symm
  · rw [sourceMass,ite_eq_right hlo,total]
    symm
    apply sum_eq_zero
    intro j _
    by_cases hj : lo ≤ j
    · have hn : ¬ j ≤ m := by omega
      simp [gate,blockWeight,hj,hn]
    · simp [gate,hj]

theorem source_conditional (K m lo : ℕ) (z : ℝ) (f : ℕ → ℝ)
    (hm : m ≤ K) (hlo : lo ≤ m) :
    conditional m (m-lo) 0 z f = avg K (gate lo (blockWeight m z)) f := by
  unfold conditional avg
  simp only [Nat.sub_zero]
  rw [source_raw K m lo z f hm hlo]
  have h := source_raw K m lo z (fun _ => 1) hm hlo
  simpa only [payment,weighted,total,mul_one] using
    congrArg (fun x : ℝ =>
      weighted (excessWeight m (m-lo) 0 z) (fun e => f (m-(m-lo)+e)) (m-lo+1) / x) h.symm

/-- Cancellation at one literal source block. The only factor omitted by
the free law is the positive row constant; the child source mass remains
exact, including all suffix layers outside the chosen prefix. -/
theorem block_factor (m j : ℕ) (z : ℝ) (hz : 0 < z) (hj : j ≤ m) :
    blockWeight m z j = (1+z)^(2*m) * rho z^j *
      sourceMass (m/2) (carry m j) (z^2) := by
  have hc := carry_literal m j hj
  have hcle : carry m j ≤ m/2 := by rw [hc]; omega
  have hc' : m/2-carry m j=(m-j)/2 := by rw [hc]; omega
  have hfac := block_factor_shift m (m-j) j (by omega) z hz
  rw [show m-j+j=m by omega, Nat.sub_self, pow_zero, mul_one] at hfac
  rw [blockWeight,ite_eq_left hj,mass_block m (m-j) (by omega),sourceMass,
    ite_eq_left hcle,hc',hfac]
  ring

lemma power_lr (r R : ℝ) (hr : 0 ≤ r) (hR : r ≤ R) (i j : ℕ) (hij : i ≤ j) :
    r^j*R^i ≤ r^i*R^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add,pow_add]
  have hp := pow_le_pow_left₀ hr hR k
  have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg (pow_nonneg hr i)
    (pow_nonneg (hr.trans hR) i))
  nlinarith only [hh]

lemma block_lr (K h m : ℕ) (z : ℝ) (R : ℕ → ℝ) (hz : 0 < z)
    (hR : ∀ i, 0 < R i) (hr : rho z ≤ R 0)
    (hc : ∀ lo hi, lo ≤ hi → hi ≤ K →
      sourceMass (m/2) hi (z^2)*freeMass K h (m/2) (shift R) lo ≤
      sourceMass (m/2) lo (z^2)*freeMass K h (m/2) (shift R) hi) :
    LR K (blockWeight m z) (freeWeight K h m R) := by
  intro i j hij hjK
  by_cases hj : j ≤ m
  · have hi : i ≤ m := hij.trans hj
    have hchild := hc (carry m i) (carry m j) (carry_mono m i j hij)
      (carry_le m j K hjK)
    have hp := power_lr (rho z) (R 0) (rho_nonneg z) hr i j hij
    have hh := mul_le_mul hp hchild
      (mul_nonneg (sourceMass_nn (m/2) (carry m j) (z^2) (sq_nonneg z))
        (freeMass_nn K h (m/2) (shift R) (carry m i) (fun t => (hR (t+1)).le)))
      (mul_nonneg (pow_nonneg (rho_nonneg z) i) (pow_nonneg (hR 0).le j))
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (1+z)^(2*m) by positivity)
    rw [block_factor m i z hz hi, block_factor m j z hz hj]
    unfold freeWeight
    nlinarith only [hh']
  · rw [blockWeight,ite_eq_right hj,zero_mul]
    exact mul_nonneg (blockWeight_nn m z hz.le i)
      (freeWeight_nn K h m R (fun t => (hR t).le) j)

/-- Core source-level induction: the actual evaluated prefix mass and
the carry-constrained comparator mass are LR-ordered in their cutoffs.
At depth zero, this is the actual protected prefix monotonicity, NOT a
hypothesis that the actual suffix weight has been correctly transported. -/
theorem source_mass_order (K h m : ℕ) (z : ℝ) (R : ℕ → ℝ) (hm : m ≤ K)
    (hz : 0 < z) (hR : ∀ i, 0 < R i)
    (hr : ∀ i, rho (levelTilt i z) ≤ R i) :
    ∀ lo hi, lo ≤ hi → hi ≤ K →
      sourceMass m hi z*freeMass K h m R lo ≤
      sourceMass m lo z*freeMass K h m R hi := by
  induction h generalizing m z R with
  | zero =>
    intro lo hi hlo _
    simpa only [freeMass,mul_one] using sourceMass_anti m lo hi z hz.le hlo
  | succ h ih =>
    intro lo hi hlo _
    have hc := ih (m/2) (z^2) (shift R) (by omega) (sq_pos_of_pos hz)
      (fun i => hR (i+1)) (fun i => hr (i+1))
    have hlr := block_lr K h m z R hz hR (hr 0) hc
    rw [source_total K m hi z hm, source_total K m lo z hm]
    change total K (gate hi (blockWeight m z))*total K (gate lo (freeWeight K h m R)) ≤
      total K (gate lo (blockWeight m z))*total K (gate hi (freeWeight K h m R))
    exact tail_order K lo hi _ _ hlo (blockWeight_nn m z hz.le)
      (freeWeight_nn K h m R (fun i => (hR i).le)) hlr

def score : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → ℝ
  | 0, _, _ => 0
  | h+1, B, l => B 0*(l 0:ℝ)+score h (shift B) (fun i => l (i+1))

/-- The actual jointExpect on any prefix (and ANY additional source depth)
is bounded by the explicit finite carry comparator. No marginal moments,
independence, assumed law identity, or infinite series are inputs. -/
theorem actual_prefix_compare (K h t m lo : ℕ) (z : ℝ) (R B : ℕ → ℝ)
    (F : ℝ → ℝ) (x : ℝ) (hm : m ≤ K) (hlo : lo ≤ m) (hz : 0 < z)
    (hR : ∀ i, 0 < R i) (hr : ∀ i, rho (levelTilt i z) ≤ R i)
    (hB : ∀ i, 0 ≤ B i) (hF : Monotone F) :
    jointExpect (h+t) m (m-lo) 0 z (fun l => F (x+score h B l)) ≤
      freeExpect K h m R B F lo x := by
  induction h generalizing m lo z R B x with
  | zero =>
    simp only [Nat.zero_add, score, add_zero, freeExpect]
    rw [joint_const t m (m-lo) 0 (by omega) z hz.le]
  | succ h ih =>
    let u := blockWeight m z
    let v := freeWeight K h m R
    let f : ℕ → ℝ := fun j => jointExpect (h+t) (m/2) ((m-j)/2) 0 (z^2)
      (fun tail => F (x+score (h+1) B (consLag j tail)))
    let g : ℕ → ℝ := fun j => freeExpect K h (m/2) (shift R) (shift B) F
      (carry m j) (x+B 0*(j:ℝ))
    have hu : ∀ j, 0 ≤ u j := blockWeight_nn m z hz.le
    have hv : ∀ j, 0 ≤ v j := freeWeight_nn K h m R (fun i => (hR i).le)
    have hU : 0 < total K (gate lo u) := by
      rw [← source_total K m lo z hm]
      exact sourceMass_pos m lo z hz.le hlo
    have hV : 0 < total K (gate lo v) :=
      freeMass_pos K (h+1) m R lo hR (hlo.trans hm)
    have hc := source_mass_order K h (m/2) (z^2) (shift R) (by omega)
      (sq_pos_of_pos hz) (fun i => hR (i+1)) (fun i => hr (i+1))
    have huv : LR K u v := block_lr K h m z R hz hR (hr 0) hc
    have hg (i j : ℕ) (hij : i ≤ j) (hj : j ≤ K) : g i ≤ g j := by
      apply free_mono K h (m/2) (shift R) (shift B) F (carry m i) (carry m j)
        _ _ (fun a => hR (a+1)) (fun a => hB (a+1)) hF
        (carry_mono m i j hij) (carry_le m j K hj)
      have hh : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
      linarith only [mul_le_mul_of_nonneg_left hh (hB 0)]
    have hfg (j : ℕ) (_hj : j ≤ K) : gate lo u j*f j ≤ gate lo u j*g j := by
      by_cases hjm : j ≤ m
      · have hca := carry_literal m j hjm
        have hcl : carry m j ≤ m/2 := by rw [hca]; omega
        have hidx : m/2-carry m j=(m-j)/2 := by rw [hca]; omega
        have h := ih (m/2) (carry m j) (z^2) (shift R) (shift B)
          (x+B 0*(j:ℝ)) (by omega) hcl (sq_pos_of_pos hz)
          (fun i => hR (i+1)) (fun i => hr (i+1)) (fun i => hB (i+1))
        rw [hidx] at h
        have hf' : f j ≤ g j := by
          simpa only [f,g,score,consLag,add_assoc] using h
        exact mul_le_mul_of_nonneg_left hf' (gate_nn lo u hu j)
      · have hzero : gate lo u j = 0 := by simp [gate,u,blockWeight,hjm]
        rw [hzero,zero_mul,zero_mul]
    rw [Nat.succ_add, jointExpect]
    change conditional m (m-lo) 0 z f ≤ avg K (gate lo v) g
    rw [source_conditional K m lo z f hm hlo]
    exact (avg_weighted_mono K _ f g hU.le hfg).trans
      (avg_lr K _ _ g (gate_lr K lo lo u v le_rfl hu hv huv) hg hU hV)

/-- The genuine adverse square is increasing on nonnegative scores. Use
a clipped score on all reals so the preceding theorem applies literally. -/
def adverseSquare (S x : ℝ) : ℝ := max 0 (max 0 x*(max 0 x-2*S))

lemma adverseSquare_mono (S : ℝ) (_hS : 0 ≤ S) : Monotone (adverseSquare S) := by
  intro x y hxy
  have h := max_le_max (le_refl (0:ℝ)) hxy
  have hx : 0 ≤ max 0 x := le_max_left _ _
  unfold adverseSquare
  by_cases hs : max 0 x ≤ 2*S
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hs))]
    exact le_max_left _ _
  · apply max_le_max le_rfl
    have hlt : 2*S < max 0 x := lt_of_not_ge hs
    have hplus : 0 ≤ max 0 y+max 0 x-2*S := by linarith only [h,hlt,hx]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hplus]

theorem literal_adverse_square (K h t m : ℕ) (z S : ℝ) (R B : ℕ → ℝ)
    (hm : m ≤ K) (hz : 0 < z) (hS : 0 ≤ S)
    (hR : ∀ i, 0 < R i) (hr : ∀ i, rho (levelTilt i z) ≤ R i)
    (hB : ∀ i, 0 ≤ B i) :
    jointExpect (h+t) m m 0 z (fun l => adverseSquare S (score h B l)) ≤
      freeExpect K h m R B (adverseSquare S) 0 0 := by
  simpa only [Nat.sub_zero,zero_add] using
    actual_prefix_compare K h t m 0 z R B (adverseSquare S) 0 hm (Nat.zero_le m)
      hz hR hr hB (adverseSquare_mono S hS)

/-- The normalized recursion is the exact finite unnormalized carry
path sum, with no new normalization or probability premise. -/
def freePay (K : ℕ) : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) →
    (ℝ → ℝ) → ℕ → ℝ → ℝ
  | 0, _, _, _, F, _, x => F x
  | h+1, m, R, B, F, lo, x =>
    ∑ j ∈ range (K+1), gate lo (fun j => R 0^j) j *
      freePay K h (m/2) (shift R) (shift B) F (carry m j)
        (x+B 0*(j:ℝ))

theorem freePay_eq (K h m : ℕ) (R B : ℕ → ℝ) (F : ℝ → ℝ)
    (lo : ℕ) (x : ℝ) (hR : ∀ i, 0 < R i) (hlo : lo ≤ K) :
    freePay K h m R B F lo x =
      freeMass K h m R lo * freeExpect K h m R B F lo x := by
  induction h generalizing m R B lo x with
  | zero => simp [freePay,freeMass,freeExpect]
  | succ h ih =>
    let v := freeWeight K h m R
    let f : ℕ → ℝ := fun j => freeExpect K h (m/2) (shift R) (shift B)
      F (carry m j) (x+B 0*(j:ℝ))
    have hp : 0 < total K (gate lo v) := freeMass_pos K (h+1) m R lo hR hlo
    change (∑ j ∈ range (K+1), gate lo (fun j => R 0^j) j *
      freePay K h (m/2) (shift R) (shift B) F (carry m j)
        (x+B 0*(j:ℝ))) = total K (gate lo v)*avg K (gate lo v) f
    calc
      _ = payment K (gate lo v) f := by
        unfold payment
        apply sum_congr rfl
        intro j hj
        have hj' : j ≤ K := by have := mem_range.mp hj; omega
        rw [ih (m/2) (shift R) (shift B) (carry m j) _
          (fun i => hR (i+1)) (carry_le m j K hj')]
        by_cases hh : lo ≤ j
        · simp [gate,hh,v,freeWeight,f]
          ring
        · simp [gate,hh,v,f]
      _ = _ := by unfold avg; field_simp [hp.ne']

theorem score_eq_sum (h : ℕ) (B : ℕ → ℝ) (l : ℕ → ℕ) :
    score h B l = ∑ i ∈ range h, B i*(l i:ℝ) := by
  induction h generalizing B l with
  | zero => simp [score]
  | succ h ih =>
    rw [score,ih,Finset.sum_range_succ']
    simp [shift,add_comm]

open Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits
open Swarm.BBFM7.RetainedFourier.GoodPath

def lossCoeff (z : ℝ) (i : ℕ) : ℝ :=
  2*(2:ℝ)^i*(probability (levelTilt i z)-probability ((levelTilt i z)^2))

lemma lossCoeff_nn (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (i : ℕ) :
    0 ≤ lossCoeff z i := by
  have h := levelTilt_range i z hz hz1
  have hs : (levelTilt i z)^2 ≤ levelTilt i z := by
    nlinarith only [mul_nonneg h.1.le (sub_nonneg.mpr h.2)]
  unfold lossCoeff
  exact mul_nonneg (by positivity) (sub_nonneg.mpr
    (Swarm.BBFM7.ActualSignedArc128.prob_mono' _ _ (sq_nonneg _) hs))

/-- Direct bridge for the mean-loss variable in the verified signed
Fourier product, without a supplied actual-to-comparator identity. -/
theorem actual_meanLoss_adverse (K h t m : ℕ) (z S : ℝ) (R : ℕ → ℝ)
    (hm : m ≤ K) (hz : 0 < z) (hz1 : z ≤ 1) (hS : 0 ≤ S)
    (hR : ∀ i, 0 < R i) (hr : ∀ i, rho (levelTilt i z) ≤ R i) :
    jointExpect (h+t) m m 0 z (fun l => adverseSquare S (meanLoss h z l)) ≤
      freeExpect K h m R (lossCoeff z) (adverseSquare S) 0 0 := by
  have h := literal_adverse_square K h t m z S R (lossCoeff z)
    hm hz hS hR hr (lossCoeff_nn z hz hz1)
  simpa only [score_eq_sum,lossCoeff,meanLoss] using h

end

#print axioms freePay_eq
#print axioms actual_meanLoss_adverse
#print axioms source_conditional
#print axioms source_mass_order
#print axioms actual_prefix_compare
#print axioms literal_adverse_square

end Swarm.BBFM7.LiteralCarryComparison
