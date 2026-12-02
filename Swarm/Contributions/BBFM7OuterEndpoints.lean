import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Outer saddle coverage

The finite dyadic reference mean is exactly the one in #158, #143,
#142 and #149. Prove the parameter coverage from the edge k=30 to
the shifted effective-count 384 endpoint for every m >= 8192.
This is a coverage theorem, not a curvature theorem.
-/

open scoped BigOperators
namespace Swarm.BBFM7.OuterEndpoints

noncomputable section

def p (z : ℝ) : ℝ := z / (1+z)

def term (m i : ℕ) (z : ℝ) : ℝ :=
  2 * ((m / 2^i : ℕ) : ℝ) * ((2^i : ℕ) : ℝ) * p (z^(2^i : ℕ))

def mean (m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.log 2 m+1), term m i z

def meanL (m : ℕ) (l : ℝ) : ℝ := mean m (Real.exp (-l))

def largeShift (m : ℕ) (z : ℝ) : ℝ := mean m z - 1
def moderateShift (m : ℕ) (z : ℝ) : ℝ := mean m z - 4/(1-z)
def smallShift (m : ℕ) (l : ℝ) : ℝ := meanL m l - 5/l

private lemma p_diff (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p y - p x = (y-x)/((1+x)*(1+y)) := by
  unfold p
  have hxp : 0 < 1+x := by nlinarith
  have hyp : 0 < 1+y := by nlinarith
  have hx' : 1+x ≠ 0 := ne_of_gt hxp
  have hy' : 1+y ≠ 0 := ne_of_gt hyp
  field_simp [hx',hy']
  ring

private lemma p_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    p x ≤ p y := by
  apply sub_nonneg.mp
  rw [p_diff x y hx (hx.trans hxy)]
  have hxp : 0 < 1+x := by nlinarith
  have hyp : 0 < 1+y := by nlinarith
  exact div_nonneg (sub_nonneg.mpr hxy) (mul_nonneg hxp.le hyp.le)

private lemma term_mono (m i : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    term m i x ≤ term m i y := by
  unfold term
  exact mul_le_mul_of_nonneg_left
    (p_mono (pow_nonneg hx _) (pow_le_pow_left₀ hx hxy _)) (by positivity)

theorem mean_mono (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    mean m x ≤ mean m y := by
  unfold mean
  exact Finset.sum_le_sum (fun i _ => term_mono m i hx hxy)

theorem meanL_antitone (m : ℕ) {a b : ℝ} (hab : a ≤ b) :
    meanL m b ≤ meanL m a := by
  unfold meanL
  exact mean_mono m (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (by linarith))

/-- The unit term alone gives this secant throughout [0,1]. No
differentiation of the actual finite sum is required. -/
theorem mean_gap (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (m:ℝ)*(y-x)/2 ≤ mean m y - mean m x := by
  have hy0 := hx.trans hxy
  have hden : (1+x)*(1+y) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)*2 := mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hgap : (y-x)/4 ≤ p y - p x := by
    rw [p_diff x y hx hy0]
    apply (le_div_iff₀ (by positivity : 0 < (1+x)*(1+y))).2
    have hh := mul_le_mul_of_nonneg_left hden (show 0 ≤ (y-x)/4 by linarith)
    nlinarith only [hh]
  have hsingle : (m:ℝ)*(y-x)/2 ≤ term m 0 y - term m 0 x := by
    simp only [term,pow_zero,Nat.div_one,Nat.cast_one,pow_one,mul_one]
    have hh := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2*(m:ℝ) by positivity)
    nlinarith only [hh]
  unfold mean
  rw [← Finset.sum_sub_distrib]
  exact hsingle.trans (Finset.single_le_sum
    (fun i _ => sub_nonneg.mpr (term_mono m i hx hxy))
    (Finset.mem_range.mpr (by omega)))

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num)
    (n := 3) (by decide)
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem exp_neg_one_lower : (1/3:ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div]
  apply (le_div_iff₀ (Real.exp_pos _)).2
  linarith only [exp_one_le_three]

/-- Squaring the elementary tangent bound at 1/16 gives a simple rational
upper bound, sufficiently strong for the moderate-to-small tilt join. -/
theorem exp_eighth_upper : Real.exp (-(1/8:ℝ)) ≤ 256/289 := by
  have h : (17/16:ℝ) ≤ Real.exp (1/16) := by
    linarith only [Real.add_one_le_exp (1/16:ℝ)]
  have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (17/16:ℝ)) h 2
  have he : Real.exp (1/8:ℝ) = (Real.exp (1/16:ℝ))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    norm_num
  rw [← he] at hs
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  nlinarith only [hs]

private lemma pow_le_one' (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (n : ℕ) :
    z^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      _ ≤ (1:ℝ)*1 := mul_le_mul ih hz1 hz (by norm_num)
      _ = _ := by norm_num

private lemma pow_index_lower (i : ℕ) : i+1 ≤ (2:ℕ)^i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ]
    omega

private lemma dyadic_pow_le (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (i : ℕ) :
    z^(2^i : ℕ) ≤ z^(i+1) := by
  have he : (2:ℕ)^i = (i+1)+(2^i-(i+1)) := by
    have := pow_index_lower i
    omega
  rw [he,pow_add]
  calc
    _ ≤ z^(i+1)*1 := mul_le_mul_of_nonneg_left
      (pow_le_one' z hz hz1 _) (pow_nonneg hz _)
    _ = _ := by ring

private lemma geom_identity (z : ℝ) (d : ℕ) :
    (1-z)*(∑ i ∈ Finset.range d, z^(i+1)) = z-z^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ z (d+1)]
    ring

theorem mean_upper (m : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    mean m z ≤ 2*(m:ℝ)*z/(1-z) := by
  have hgeom : (∑ i ∈ Finset.range (Nat.log 2 m+1), z^(i+1)) ≤ z/(1-z) := by
    apply (le_div_iff₀ (sub_pos.mpr hz1)).2
    rw [mul_comm,geom_identity]
    linarith only [pow_nonneg hz (Nat.log 2 m+1+1)]
  unfold mean
  calc
    _ ≤ ∑ i ∈ Finset.range (Nat.log 2 m+1), (2*(m:ℝ))*z^(i+1) := by
      apply Finset.sum_le_sum
      intro i _
      let w : ℕ := 2^i
      have hfloor : (m/w)*w ≤ m := by
        have hd : (m/w)*w+m%w=m := by
          simpa [Nat.mul_comm] using Nat.div_add_mod m w
        omega
      have hfloorR : ((m/w:ℕ):ℝ)*(w:ℝ) ≤ (m:ℝ) := by exact_mod_cast hfloor
      have hweight : 2*((m/w:ℕ):ℝ)*(w:ℝ) ≤ 2*(m:ℝ) := by linarith
      have hp0 : 0 ≤ p (z^w) := by unfold p; positivity
      have hp1 : p (z^w) ≤ z^w := by
        unfold p
        apply (div_le_iff₀ (by positivity : 0 < 1+z^w)).2
        nlinarith only [sq_nonneg (z^w)]
      change 2*((m/w:ℕ):ℝ)*(w:ℝ)*p (z^w) ≤ _
      exact mul_le_mul hweight (hp1.trans (dyadic_pow_le z hz hz1.le i)) hp0 (by positivity)
    _ = (2*(m:ℝ))*(∑ i ∈ Finset.range (Nat.log 2 m+1), z^(i+1)) := by
      rw [Finset.mul_sum]
    _ ≤ 2*(m:ℝ)*(z/(1-z)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

theorem edge_join (m : ℕ) (hm : 8192 ≤ m) :
    largeShift m (15/(m:ℝ)) ≤ 30 := by
  have hmR : (8192:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  let z : ℝ := 15/(m:ℝ)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1/100 := by
    dsimp [z]
    exact (div_le_iff₀ hm0).2 (by linarith)
  have hp : (m:ℝ)*z=15 := by
    dsimp [z]
    field_simp [ne_of_gt hm0]
  have hu := mean_upper m z hz (show z < 1 by linarith)
  have h : 2*(m:ℝ)*z/(1-z) ≤ 31 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-z)).2
    linarith only [hp,hz1]
  unfold largeShift
  change mean m z - 1 ≤ 30
  linarith

/-- The actual large-tilt switch uses two effective counts apart. -/
theorem large_switch (m : ℕ) (hm : 8192 ≤ m)
    (h : 65538/(m:ℝ) ≤ 1/3) :
    mean m (65536/(m:ℝ)) ≤ largeShift m (65538/(m:ℝ)) := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hg := mean_gap m (show 0 ≤ 65536/(m:ℝ) by positivity)
    (div_le_div_of_nonneg_right (by norm_num : (65536:ℝ) ≤ 65538) hm0.le)
    (show 65538/(m:ℝ) ≤ 1 by linarith)
  have he : (m:ℝ)*(65538/(m:ℝ)-65536/(m:ℝ))/2 = 1 := by
    field_simp [ne_of_gt hm0]
    ring
  unfold largeShift
  linarith only [hg,he]

/-- For m <= 65536 the shifted N=m/8 endpoint lies below the
moderate endpoint. No logarithmic comparison is necessary. -/
theorem moderate_shift_join (m : ℕ) :
    smallShift m (1/8) ≤ moderateShift m (8/9) := by
  have hz : Real.exp (-(1/8:ℝ)) ≤ 8/9 := exp_eighth_upper.trans (by norm_num)
  have hg := mean_mono m (Real.exp_pos _).le hz
  unfold smallShift moderateShift meanL
  norm_num
  linarith only [hg]

/-- For m >= 65536 the unshifted N=m/8 endpoint also lies below
the moderate endpoint: the explicit unit secant pays the whole shift 36. -/
theorem moderate_unshifted_join (m : ℕ) (hm : 65536 ≤ m) :
    meanL m (1/8) ≤ moderateShift m (8/9) := by
  have hmR : (65536:ℝ) ≤ m := by exact_mod_cast hm
  have hx := Real.exp_pos (-(1/8:ℝ))
  have hz := exp_eighth_upper
  have hxy : Real.exp (-(1/8:ℝ)) ≤ 8/9 := hz.trans (by norm_num)
  have hg := mean_gap m hx.le hxy (by norm_num : (8/9:ℝ) ≤ 1)
  have hh := mul_le_mul_of_nonneg_left
    (show (8/9:ℝ)-256/289 ≤ 8/9-Real.exp (-(1/8:ℝ)) by linarith)
    (show 0 ≤ (m:ℝ) by positivity)
  unfold meanL moderateShift
  norm_num
  nlinarith only [hg,hh,hmR]

private lemma continuousOn_mean (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (mean m) (Set.Icc a b) := by
  unfold mean term p
  apply continuousOn_finsetSum
  intro i _
  have hf : Continuous (fun z : ℝ => z^(2^i : ℕ)) := continuous_id.pow _
  apply continuousOn_const.mul
  apply hf.continuousOn.div (continuous_const.add hf).continuousOn
  intro z hz
  have hz0 := ha.trans hz.1
  have hp : 0 < 1+z^(2^i : ℕ) := by
    nlinarith [pow_nonneg hz0 (2^i : ℕ)]
  exact ne_of_gt hp

private lemma continuous_meanL (m : ℕ) : Continuous (meanL m) := by
  unfold meanL mean term p
  apply continuous_finsetSum
  intro i _
  have hf : Continuous (fun l : ℝ => (Real.exp (-l))^(2^i : ℕ)) :=
    (Real.continuous_exp.comp continuous_id.neg).pow _
  exact continuous_const.mul
    (hf.div (continuous_const.add hf) (fun l => by
      have hbase : 0 < (Real.exp (-l))^(2^i : ℕ) := pow_pos (Real.exp_pos _) _
      have hpos : 0 < (1:ℝ)+(Real.exp (-l))^(2^i : ℕ) := add_pos zero_lt_one hbase
      exact ne_of_gt hpos))

private lemma continuousOn_large (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (largeShift m) (Set.Icc a b) :=
  (continuousOn_mean m a b ha).sub continuousOn_const

private lemma continuousOn_moderate (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : b < 1) :
    ContinuousOn (moderateShift m) (Set.Icc a b) := by
  unfold moderateShift
  apply (continuousOn_mean m a b ha).sub
  exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
    (fun z hz => ne_of_gt (sub_pos.mpr (hz.2.trans_lt hb)))

private lemma continuousOn_small (m : ℕ) (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (smallShift m) (Set.Icc a b) := by
  unfold smallShift
  exact (continuous_meanL m).continuousOn.sub
    (continuousOn_const.div continuousOn_id (fun z hz => ne_of_gt (ha.trans_le hz.1)))

/-- Exact analytic parameter domains of the existing paper-level claims.
The constructors do not assert any of their curvature conclusions.
The aggregate large-z parametrization is equivalent to lambda >= 1
by lambda=-log z (at equality the aggregate effective count is m). -/
inductive Admissible (m : ℕ) : ℝ → Prop
  | shiftedLarge (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/3)
      (hn : 15 ≤ (m:ℝ)*z) (hn' : (m:ℝ)*z ≤ 65538) :
      Admissible m (largeShift m z)
  | aggregateLarge (z : ℝ) (hz : 0 < z) (hz1 : z ≤ Real.exp (-1))
      (hn : 65536 ≤ (m:ℝ)*z) : Admissible m (mean m z)
  | aggregateSmall (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1)
      (hn : 65536 ≤ (m:ℝ)*l) : Admissible m (meanL m l)
  | moderate (z : ℝ) (hm : m ≤ 1048576) (hz : 1/3 ≤ z) (hz1 : z ≤ 8/9) :
      Admissible m (moderateShift m z)
  | unshiftedSmall (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1/8)
      (hn : 4096 ≤ (m:ℝ)*l) (hn' : (m:ℝ)*l ≤ 2097152) :
      Admissible m (meanL m l)
  | shiftedSmall (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1/8)
      (hn : 384 ≤ (m:ℝ)*l) (hn' : (m:ℝ)*l ≤ 8192) :
      Admissible m (smallShift m l)

def Covers (m : ℕ) (u : ℝ) : Prop :=
  ∀ k : ℝ, 30 ≤ k → k ≤ u → Admissible m k

private lemma covers_le {m : ℕ} {u v : ℝ} (h : Covers m v) (huv : u ≤ v) :
    Covers m u := fun k hk hku => h k hk (hku.trans huv)

private lemma base_inc (m : ℕ) (f : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (ha : f a ≤ 30) (hf : ∀ t ∈ Set.Icc a b, Admissible m (f t)) :
    Covers m (f b) := by
  intro k hk hkb
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc ⟨ha.trans hk,hkb⟩
  rw [← he]
  exact hf t ht

private lemma extend_inc (m : ℕ) (f : ℝ → ℝ) (a b u : ℝ)
    (hab : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hu : Covers m u) (ha : f a ≤ u)
    (hf : ∀ t ∈ Set.Icc a b, Admissible m (f t)) : Covers m (f b) := by
  intro k hk hkb
  by_cases hku : k ≤ u
  · exact hu k hk hku
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc
      ⟨ha.trans (le_of_lt (lt_of_not_ge hku)),hkb⟩
    rw [← he]
    exact hf t ht

private lemma extend_dec (m : ℕ) (f : ℝ → ℝ) (a b u : ℝ)
    (hab : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hu : Covers m u) (hb : f b ≤ u)
    (hf : ∀ t ∈ Set.Icc a b, Admissible m (f t)) : Covers m (f a) := by
  intro k hk hka
  by_cases hku : k ≤ u
  · exact hu k hk hku
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hc
      ⟨hb.trans (le_of_lt (lt_of_not_ge hku)),hka⟩
    rw [← he]
    exact hf t ht

private lemma from_large (m : ℕ) (hm : 8192 ≤ m) (b : ℝ)
    (hab : 15/(m:ℝ) ≤ b) (hb : b ≤ 1/3) (hbN : (m:ℝ)*b ≤ 65538) :
    Covers m (largeShift m b) := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply base_inc m (largeShift m) (15/(m:ℝ)) b hab
    (continuousOn_large m _ _ (by positivity)) (edge_join m hm)
  intro t ht
  exact @Admissible.shiftedLarge m t ((by positivity : 0 < 15/(m:ℝ)).trans_le ht.1)
    (ht.2.trans hb)
    (by simpa only [mul_comm] using (div_le_iff₀ hm0).mp ht.1)
    ((mul_le_mul_of_nonneg_left ht.2 hm0.le).trans hbN)

private lemma large_cover (m : ℕ) (hm : 8192 ≤ m) :
    Covers m (largeShift m (1/3)) ∧
    (65538 < (m:ℝ)/3 → Covers m (mean m (1/3))) := by
  have hmR : (8192:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  by_cases h : (m:ℝ)/3 ≤ 65538
  · refine ⟨from_large m hm (1/3) ((div_le_iff₀ hm0).2 (by linarith))
      (by norm_num) (by linarith), ?_⟩
    intro hh
    exact (not_lt_of_ge h hh).elim
  · have hh := lt_of_not_ge h
    have hb : 65538/(m:ℝ) ≤ 1/3 := (div_le_iff₀ hm0).2 (by linarith)
    have hcov := from_large m hm (65538/(m:ℝ))
      (div_le_div_of_nonneg_right (by norm_num) hm0.le) hb
      (by rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt hm0)])
    have hcov' : Covers m (mean m (1/3)) := by
      apply extend_inc m (mean m) (65536/(m:ℝ)) (1/3) _
        ((div_le_div_of_nonneg_right (by norm_num : (65536:ℝ) ≤ 65538) hm0.le).trans hb)
        (continuousOn_mean m _ _ (by positivity)) hcov (large_switch m hm hb)
      intro t ht
      exact @Admissible.aggregateLarge m t ((by positivity : 0 < 65536/(m:ℝ)).trans_le ht.1)
        (ht.2.trans exp_neg_one_lower)
        (by simpa only [mul_comm] using (div_le_iff₀ hm0).mp ht.1)
    exact ⟨covers_le hcov' (by unfold largeShift; linarith),fun _ => hcov'⟩

private lemma moderate_cover (m : ℕ) (hm : 8192 ≤ m) (hm' : m ≤ 1048576) :
    Covers m (moderateShift m (8/9)) := by
  apply extend_inc m (moderateShift m) (1/3) (8/9) _
    (by norm_num) (continuousOn_moderate m _ _ (by norm_num) (by norm_num))
    (large_cover m hm).1
  · unfold moderateShift largeShift
    norm_num
    linarith
  · intro t ht
    exact @Admissible.moderate m t hm' ht.1 ht.2

private lemma high_rows_cover (m : ℕ) (hm : 8192 ≤ m) (hh : 1048576 < m) :
    Covers m (meanL m (1/8)) := by
  have hmR : (1048576:ℝ) < m := by exact_mod_cast hh
  have hcov := (large_cover m hm).2 (by linarith)
  have hmid : Covers m (meanL m 1) := by
    unfold meanL
    apply extend_inc m (mean m) (1/3) (Real.exp (-1)) _ exp_neg_one_lower
      (continuousOn_mean m _ _ (by norm_num)) hcov le_rfl
    intro t ht
    have hmt := mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ (m:ℝ) by positivity)
    exact @Admissible.aggregateLarge m t ((by norm_num : 0 < (1/3:ℝ)).trans_le ht.1)
      ht.2 (by linarith)
  apply extend_dec m (meanL m) (1/8) 1 _ (by norm_num)
    (continuous_meanL m).continuousOn hmid le_rfl
  intro t ht
  have hmt := mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ (m:ℝ) by positivity)
  exact @Admissible.aggregateSmall m t ((by norm_num : (0:ℝ)<1/8).trans_le ht.1)
    ht.2 (by linarith)

private lemma unshifted_extension (m : ℕ) (hm : 65536 ≤ m)
    (h : Covers m (meanL m (1/8))) : Covers m (meanL m (4096/(m:ℝ))) := by
  have hmR : (65536:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hl : 4096/(m:ℝ) ≤ 1/8 := (div_le_iff₀ hm0).2 (by linarith)
  by_cases hm' : m ≤ 524288
  · have hmR' : (m:ℝ) ≤ 524288 := by exact_mod_cast hm'
    apply extend_dec m (meanL m) (4096/(m:ℝ)) (1/8) _ hl
      (continuous_meanL m).continuousOn h le_rfl
    intro t ht
    have htN := mul_le_mul_of_nonneg_left ht.2 hm0.le
    exact @Admissible.unshiftedSmall m t ((by positivity : 0 < 4096/(m:ℝ)).trans_le ht.1)
      ht.2 (by simpa only [mul_comm] using (div_le_iff₀ hm0).mp ht.1) (by linarith)
  · have hmR' : (524288:ℝ) < m := by exact_mod_cast (lt_of_not_ge hm')
    have hb : 65536/(m:ℝ) ≤ 1/8 := (div_le_iff₀ hm0).2 (by linarith)
    have hmid : Covers m (meanL m (65536/(m:ℝ))) := by
      apply extend_dec m (meanL m) (65536/(m:ℝ)) (1/8) _ hb
        (continuous_meanL m).continuousOn h le_rfl
      intro t ht
      exact @Admissible.aggregateSmall m t ((by positivity : 0 < 65536/(m:ℝ)).trans_le ht.1)
        (ht.2.trans (by norm_num)) (by simpa only [mul_comm] using (div_le_iff₀ hm0).mp ht.1)
    apply extend_dec m (meanL m) (4096/(m:ℝ)) (65536/(m:ℝ)) _
      (div_le_div_of_nonneg_right (by norm_num) hm0.le)
      (continuous_meanL m).continuousOn hmid le_rfl
    intro t ht
    have htN : t*(m:ℝ) ≤ 65536 := (le_div_iff₀ hm0).mp ht.2
    exact @Admissible.unshiftedSmall m t ((by positivity : 0 < 4096/(m:ℝ)).trans_le ht.1)
      (ht.2.trans hb) (by simpa only [mul_comm] using (div_le_iff₀ hm0).mp ht.1) (by nlinarith)

private lemma shifted_extension (m : ℕ) (hm : 8192 ≤ m) (b u : ℝ)
    (hab : 384/(m:ℝ) ≤ b) (hb : b ≤ 1/8) (hbN : (m:ℝ)*b ≤ 8192)
    (h : Covers m u) (hjoin : smallShift m b ≤ u) :
    Covers m (smallShift m (384/(m:ℝ))) := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply extend_dec m (smallShift m) (384/(m:ℝ)) b u hab
    (continuousOn_small m _ _ (by positivity)) h hjoin
  intro t ht
  exact @Admissible.shiftedSmall m t ((by positivity : 0 < 384/(m:ℝ)).trans_le ht.1)
    (ht.2.trans hb) (by simpa only [mul_comm] using (div_le_iff₀ hm0).mp ht.1)
    ((mul_le_mul_of_nonneg_left ht.2 hm0.le).trans hbN)

/-- Full paper-route outer parameter coverage, including the small m
case, the switch near m=196608, and arbitrarily large m. This theorem
does not assume LC, PC, curvature, or a numerical interpolation bound. -/
theorem outer_coverage (m : ℕ) (hm : 8192 ≤ m) :
    Covers m (smallShift m (384/(m:ℝ))) := by
  have hmR : (8192:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  by_cases hlow : m ≤ 65536
  · have hmR' : (m:ℝ) ≤ 65536 := by exact_mod_cast hlow
    exact shifted_extension m hm (1/8) _ ((div_le_iff₀ hm0).2 (by linarith))
      le_rfl (by linarith) (moderate_cover m hm (by omega)) (moderate_shift_join m)
  · have hm' : 65536 ≤ m := by omega
    have hmR' : (65536:ℝ) ≤ m := by exact_mod_cast hm'
    have hmid : Covers m (meanL m (1/8)) := by
      by_cases hh : m ≤ 1048576
      · exact covers_le (moderate_cover m hm hh) (moderate_unshifted_join m hm')
      · exact high_rows_cover m hm (by omega)
    have hc := unshifted_extension m hm' hmid
    have hjoin : smallShift m (8192/(m:ℝ)) ≤ meanL m (4096/(m:ℝ)) := by
      have hg := meanL_antitone m
        (div_le_div_of_nonneg_right (by norm_num : (4096:ℝ) ≤ 8192) hm0.le)
      unfold smallShift
      have hp : 0 ≤ 5/(8192/(m:ℝ)) := by positivity
      linarith
    exact shifted_extension m hm (8192/(m:ℝ)) _
      (div_le_div_of_nonneg_right (by norm_num) hm0.le)
      ((div_le_iff₀ hm0).2 (by linarith))
      (by rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt hm0)]) hc hjoin

/-- In particular every integer index in this interval has a parameter
in an actual analytic claim, without assuming a monotone shifted saddle. -/
theorem outer_integer_coverage (m : ℕ) (hm : 8192 ≤ m) (k : ℕ)
    (hk : 30 ≤ k) (hhi : (k:ℝ) ≤ smallShift m (384/(m:ℝ))) :
    Admissible m (k:ℝ) := outer_coverage m hm (k:ℝ) (by exact_mod_cast hk) hhi

end

#print axioms edge_join
#print axioms large_switch
#print axioms moderate_unshifted_join
#print axioms outer_coverage
#print axioms outer_integer_coverage

end Swarm.BBFM7.OuterEndpoints
