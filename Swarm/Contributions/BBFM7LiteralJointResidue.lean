import Swarm.Contributions.BBFM7LiteralPrefixSupport
import Swarm.Contributions.BBFM7TerminalLiteralResidue

/-!
Exact finite bijection between the actual joint source prefixes and the
terminal-weighted carry residue coordinates. Unused coordinates are zeroed,
so the bijection is on actual finite sets, not just equivalence classes.
-/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.LiteralJointPrefix
open SourcePathKernel.JointMoments.AggregateLoss
open PositiveCarryResidue ReverseCarryCut TerminalResidueMixture

noncomputable section

local instance : DecidableEq (ℕ → ℕ) := Classical.decEq _

def parity (m i : ℕ) : ℕ := (m/2^i)%2

lemma parity_le (m i : ℕ) : parity m i ≤ 1 := by
  unfold parity
  omega

lemma cut_at (h : ℕ) (l : ℕ → ℕ) (i : ℕ) (hi : i ≤ h) :
    cutLag (h+1) l i=l i := by
  simp [cutLag,show i < h+1 by omega]

lemma cut_out (h : ℕ) (l : ℕ → ℕ) (i : ℕ) (hi : h < i) :
    cutLag (h+1) l i=0 := by
  simp [cutLag,show ¬i < h+1 by omega]

/-- Congruence on the represented initial segment suffices for every
triangular coordinate operation, including the previous-index carry. -/
lemma forced_congr_at (eps a b : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ≤ n, a i=b i) :
    forced eps a n=forced eps b n := by
  cases n with
  | zero => rfl
  | succ n => simp only [forced,h n (by omega),h (n+1) le_rfl]

lemma accum_congr_at (eps a b g q : ℕ → ℕ) (n : ℕ)
    (ha : ∀ i ≤ n, a i=b i) (hg : ∀ i ≤ n, g i=q i) :
    accum eps a g n=accum eps b q n := by
  unfold accum
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by have := mem_range.mp hi; omega
  rw [hg i hi',forced_congr_at eps a b i (fun j hj => ha j (hj.trans hi'))]

lemma encode_congr_at (h : ℕ) (eps a b g q : ℕ → ℕ) (n : ℕ)
    (ha : ∀ i ≤ n, a i=b i) (hg : ∀ i ≤ n, g i=q i) :
    encode h eps a g n=encode h eps b q n := by
  unfold encode
  rw [accum_congr_at eps a b g q n ha hg,ha n le_rfl]

lemma increments_congr_at (h : ℕ) (eps l k : ℕ → ℕ) (n : ℕ)
    (hl : ∀ i ≤ n, l i=k i) :
    increments h eps l n=increments h eps k n := by
  cases n with
  | zero => simp [increments,quotient,hl 0 le_rfl]
  | succ n =>
    simp only [increments,quotient,forced,residue,hl n (by omega),hl (n+1) le_rfl]

lemma increment_le_accum (eps a g : ℕ → ℕ) (h i : ℕ) (hi : i ≤ h) :
    g i ≤ accum eps a g h := by
  unfold accum
  calc
    _  ≤  g i+forced eps a i := by omega
    _  ≤  _ := Finset.single_le_sum (fun j _ => Nat.zero_le (g j+forced eps a j))
      (mem_range.mpr (by omega))

/-- Rectangular digit and increment bounds with the one actual terminal
simplex cutoff. Every ordinary increment is bounded by the terminal row. -/
def codeSet (m h : ℕ) : Finset ((ℕ → ℕ) × (ℕ → ℕ)) := by
  classical
  exact ((box (h+1) (radix h)) ×ˢ
    (box (h+1) (fun _ => m/2^h+1))).filter
      (fun ag => accum (parity m) ag.1 ag.2 h ≤ m/2^h)

lemma mem_codes (m h : ℕ) (a g : ℕ → ℕ) :
    (a,g)∈codeSet m h ↔
      a∈box (h+1) (radix h) ∧
      g∈box (h+1) (fun _ => m/2^h+1) ∧
      accum (parity m) a g h ≤ m/2^h := by
  classical
  constructor
  · intro hh
    have hp := (mem_filter.mp hh).1
    have hf := (mem_filter.mp hh).2
    obtain ⟨haa,hgg⟩ := mem_product.mp hp
    exact ⟨haa,hgg,hf⟩
  · intro hh
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨hh.1,hh.2.1⟩,hh.2.2⟩

def encodeFinite (m h : ℕ) (ag : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ → ℕ :=
  cutLag (h+1) (encode h (parity m) ag.1 ag.2)

def decodeFinite (m h : ℕ) (l : ℕ → ℕ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  (cutLag (h+1) (residue h l),cutLag (h+1) (increments h (parity m) l))

lemma codes_digits (m h : ℕ) (ag : (ℕ → ℕ) × (ℕ → ℕ))
    (ha : ag∈codeSet m h) : DigitsOK h ag.1 := by
  have hmem := (mem_codes m h ag.1 ag.2).1 ha
  intro i hi
  exact ((mem_box_iff _ _ _).1 hmem.1).1 i (by omega)

theorem encode_mem (m h : ℕ) (ag : (ℕ → ℕ) × (ℕ → ℕ))
    (ha : ag∈codeSet m h) : encodeFinite m h ag∈lagSet (h+1) m m := by
  have hd := codes_digits m h ag ha
  have hmem := (mem_codes m h ag.1 ag.2).1 ha
  have hcap : ∀ i ≤ h, encode h (parity m) ag.1 ag.2 i ≤ m/2^i :=
    (encoded_capacity_iff m h ag.1 ag.2 hd).2 hmem.2.2
  have hc := encode_carry h (parity m) ag.1 ag.2 (fun i _ => parity_le m i) hd
  apply (lagSet_spec (h+1) m m le_rfl _).2
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    simpa only [encodeFinite,cut_at h _ i (by omega)] using hcap i (by omega)
  · intro i hi
    simpa only [encodeFinite,cut_at h _ i (by omega),
      cut_at h _ (i+1) (by omega),parity] using hc i (by omega)
  · intro _
    omega
  · intro i hi
    exact cut_out h _ i (Nat.lt_of_succ_le hi)

theorem decode_mem (m h : ℕ) (l : ℕ → ℕ) (hl : l∈lagSet (h+1) m m) :
    decodeFinite m h l∈codeSet m h := by
  have hs := (lagSet_spec (h+1) m m le_rfl l).1 hl
  have hc : CarryOK h (parity m) l := fun i hi => hs.2.1 i (by omega)
  let a := (decodeFinite m h l).1
  let g := (decodeFinite m h l).2
  have hd : DigitsOK h (residue h l) := fun i _ => residue_lt h l i
  have hraw : accum (parity m) (residue h l) (increments h (parity m) l) h=l h := by
    rw [← last_encoded h (parity m) (residue h l) (increments h (parity m) l) hd]
    exact encode_decode h (parity m) l (fun i _ => parity_le m i) hc h le_rfl
  have hacc : accum (parity m) a g h=l h := by
    rw [accum_congr_at (parity m) a (residue h l) g (increments h (parity m) l) h
      (fun i hi => cut_at h _ i hi) (fun i hi => cut_at h _ i hi),hraw]
  have hm : accum (parity m) a g h ≤ m/2^h := by
    rw [hacc]
    exact hs.1 h (by omega)
  apply (mem_codes m h a g).2
  refine ⟨?_,?_,hm⟩
  · apply (mem_box_iff _ _ _).2
    constructor
    · intro i hi
      change cutLag (h+1) (residue h l) i < radix h i
      rw [cut_at h _ i (by omega)]
      exact residue_lt h l i
    · intro i hi
      exact cut_out h _ i (Nat.lt_of_succ_le hi)
  · apply (mem_box_iff _ _ _).2
    constructor
    · intro i hi
      have hbound := (increment_le_accum (parity m) a g h i (by omega)).trans hm
      change cutLag (h+1) (increments h (parity m) l) i < m/2^h+1
      rw [cut_at h _ i (by omega)]
      have hbound' : increments h (parity m) l i ≤ m/2^h := by
        dsimp [g,decodeFinite] at hbound
        rw [cut_at h _ i (by omega)] at hbound
        exact hbound
      exact Nat.lt_succ_of_le hbound' 
    · intro i hi
      exact cut_out h _ i (Nat.lt_of_succ_le hi)

theorem encode_decode_finite (m h : ℕ) (l : ℕ → ℕ)
    (hl : l∈lagSet (h+1) m m) :
    encodeFinite m h (decodeFinite m h l)=l := by
  have hs := (lagSet_spec (h+1) m m le_rfl l).1 hl
  have hc : CarryOK h (parity m) l := fun i hi => hs.2.1 i (by omega)
  funext i
  by_cases hi : i ≤ h
  · unfold encodeFinite
    rw [cut_at h _ i hi]
    calc
      _ = encode h (parity m) (residue h l) (increments h (parity m) l) i := by
        apply encode_congr_at
        · intro j hj
          exact cut_at h _ j (hj.trans hi)
        · intro j hj
          exact cut_at h _ j (hj.trans hi)
      _ = _ := encode_decode h (parity m) l (fun j _ => parity_le m j) hc i hi
  · rw [encodeFinite,cut_out h _ i (lt_of_not_ge hi),hs.2.2.2 i (by omega)]

theorem decode_encode_finite (m h : ℕ) (ag : (ℕ → ℕ) × (ℕ → ℕ))
    (ha : ag∈codeSet m h) :
    decodeFinite m h (encodeFinite m h ag)=ag := by
  have hd := codes_digits m h ag ha
  have hs := (mem_codes m h ag.1 ag.2).1 ha
  have hzeroA := ((mem_box_iff _ _ _).1 hs.1).2
  have hzeroG := ((mem_box_iff _ _ _).1 hs.2.1).2
  have hh (i : ℕ) (hi : i ≤ h) :
      encodeFinite m h ag i=encode h (parity m) ag.1 ag.2 i :=
    cut_at h _ i hi
  apply Prod.ext
  · funext i
    change cutLag (h+1) (residue h (encodeFinite m h ag)) i=ag.1 i
    by_cases hi : i ≤ h
    · rw [cut_at h _ i hi]
      calc
        _ = residue h (encode h (parity m) ag.1 ag.2) i := by
          simp only [residue,hh i hi]
        _ = _ := (decode_encode h (parity m) ag.1 ag.2 hd i hi).2
    · rw [cut_out h _ i (Nat.lt_of_not_ge hi),hzeroA i (by omega)]
  · funext i
    change cutLag (h+1) (increments h (parity m) (encodeFinite m h ag)) i=ag.2 i
    by_cases hi : i ≤ h
    · rw [cut_at h _ i hi]
      calc
        _ = increments h (parity m) (encode h (parity m) ag.1 ag.2) i := by
          apply increments_congr_at
          intro j hj
          exact hh j (hj.trans hi)
        _ = _ := decode_increments h (parity m) ag.1 ag.2 hd i hi
    · rw [cut_out h _ i (Nat.lt_of_not_ge hi),hzeroG i (by omega)]

/-- Exact equality of the COMPLETE finite weighted sums, including the
arbitrary signed test function, not just pointwise density identities. -/
theorem prefixPay_residue_sum (z : ℝ) (m h t : ℕ) (B : ℕ → ℝ) (F : ℝ → ℝ) :
    let r := fun i => LiteralDyadicPaths.tiltRatio z (2^i)
    let eps := parity m
    let G := literalSuffix (LiteralDyadicPaths.tiltRatio z) t (m/2^h) (2^(h+1))
    prefixPay (LiteralDyadicPaths.tiltRatio z) t (h+1) m m 1
      (fun l => F (∑ i ∈ range (h+1), B i*(l i:ℝ))) =
      ∑ ag ∈ codeSet m h, residueWeight h r eps ag.1*incrementWeight h r ag.2*
        (G (accum eps ag.1 ag.2 h)*
          F (residueScore h B eps ag.1+incrementScore h B ag.2)) := by
  classical
  intro r eps G
  rw [prefixPay_sum _ _ _ _ _ _ le_rfl]
  symm
  refine Finset.sum_bij (fun ag _ => encodeFinite m h ag) ?_ ?_ ?_ ?_
  · intro ag ha
    exact encode_mem m h ag ha
  · intro ag ha bg hb he
    rw [← decode_encode_finite m h ag ha,← decode_encode_finite m h bg hb,he]
  · intro l hl
    exact ⟨decodeFinite m h l,decode_mem m h l hl,encode_decode_finite m h l hl⟩
  · intro ag ha
    have hd := codes_digits m h ag ha
    have hl := encode_mem m h ag ha
    have hp : (∏ i ∈ range (h+1), r i^encodeFinite m h ag i) =
        ∏ i ∈ range (h+1), r i^encode h eps ag.1 ag.2 i := by
      apply prod_congr rfl
      intro i hi
      rw [encodeFinite,cut_at h _ i (by have := mem_range.mp hi; omega)]
    have hs : (∑ i ∈ range (h+1), B i*(encodeFinite m h ag i:ℝ)) =
        residueScore h B eps ag.1+incrementScore h B ag.2 := by
      calc
        _ = ∑ i ∈ range (h+1), B i*(encode h eps ag.1 ag.2 i:ℝ) := by
          apply sum_congr rfl
          intro i hi
          rw [encodeFinite,cut_at h _ i (by have := mem_range.mp hi; omega)]
        _ = _ := encoded_score h B eps ag.1 ag.2
    have hw := encoded_literal_weight z m h t ag.1 ag.2 hd
    dsimp only at hw
    rw [prefixWeight_literal z t h m _ hl,hs]
    change _ = (G (encodeFinite m h ag h)*
      (∏ i ∈ range (h+1),r i^encodeFinite m h ag i))*
        F (residueScore h B eps ag.1+incrementScore h B ag.2)
    rw [hp,encodeFinite,cut_at h _ h le_rfl]
    change _ = (G (encode h eps ag.1 ag.2 h)*
      (∏ i ∈ range (h+1),r i^encode h eps ag.1 ag.2 i))*
        F (residueScore h B eps ag.1+incrementScore h B ag.2)
    rw [show G (encode h eps ag.1 ag.2 h)*
        (∏ i ∈ range (h+1),r i^encode h eps ag.1 ag.2 i)=
          G (accum eps ag.1 ag.2 h)*residueWeight h r eps ag.1*
            incrementWeight h r ag.2 from hw]
    ring

/-- Actual source jointExpect, with its exact positive raw normalizer,
equals the terminal-weighted residue measure for arbitrary signed F.
There is no remaining source-coordinate or normalization premise. -/
theorem actual_joint_residue_sum (z : ℝ) (hz : 0 ≤ z) (m h t : ℕ)
    (hm : m < 2^(h+1+t)) (B : ℕ → ℝ) (F : ℝ → ℝ) :
    let r := fun i => LiteralDyadicPaths.tiltRatio z (2^i)
    let eps := parity m
    let G := literalSuffix (LiteralDyadicPaths.tiltRatio z) t (m/2^h) (2^(h+1))
    LiteralDyadicPaths.mass (LiteralDyadicPaths.tiltRatio z) (h+1+t) m m 1 *
      jointExpect (h+1+t) m m 0 z
        (fun l => F (∑ i ∈ range (h+1), B i*(l i:ℝ))) =
      ∑ ag ∈ codeSet m h, residueWeight h r eps ag.1*incrementWeight h r ag.2*
        (G (accum eps ag.1 ag.2 h)*
          F (residueScore h B eps ag.1+incrementScore h B ag.2)) := by
  dsimp only
  have hc := joint_prefix_raw (h+1) t m m 1 hm le_rfl z hz
    (fun l => F (∑ i ∈ range (h+1), B i*(l i:ℝ)))
  simp only [pow_one] at hc
  have he : (fun l : ℕ → ℕ => F (∑ i ∈ range (h+1),B i*(cutLag (h+1) l i:ℝ))) =
      (fun l : ℕ → ℕ => F (∑ i ∈ range (h+1),B i*(l i:ℝ))) := by
    funext l
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [cut_at h _ i (by have := mem_range.mp hi; omega)]
  rw [he] at hc
  rw [hc]
  exact prefixPay_residue_sum z m h t B F

end

#print axioms encode_decode_finite
#print axioms decode_encode_finite
#print axioms actual_joint_residue_sum
end Swarm.BBFM7.LiteralJointPrefix
