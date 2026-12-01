import Swarm.Contributions.BBFM7LiteralJointResidue

/-! Connect the exact finite source reindexing to the existing finite
geometric terminal comparison. No assumed transport equality remains. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.LiteralJointPrefix
open SourcePathKernel.JointMoments.AggregateLoss
open PositiveCarryResidue ReverseCarryCut TerminalResidueMixture
open FiniteGeometricCompletion

noncomputable section

local instance : DecidableEq (ℕ → ℕ) := Classical.decEq _

theorem rawOne_sum (p b : ℝ) (K : ℕ) (F : ℕ → ℝ → ℝ) (c : ℕ) (x : ℝ) :
    rawOne p b K F c x =
      ∑ j ∈ range K, p^j*F (c+j) (x+b*(j:ℝ)) := by
  induction K generalizing c x with
  | zero => simp [rawOne]
  | succ K ih =>
    rw [rawOne,ih,Finset.mul_sum,
      Finset.sum_range_succ' (fun j => p^j*F (c+j) (x+b*(j:ℝ))) K]
    simp only [pow_zero,Nat.cast_zero,mul_zero,add_zero,one_mul]
    have hs : (∑ j ∈ range K, p*(p^j*F (c+1+j) (x+b+b*(j:ℝ)))) =
        ∑ j ∈ range K, p^(j+1)*F (c+(j+1)) (x+b*((j+1:ℕ):ℝ)) := by
      apply sum_congr rfl
      intro j _
      rw [pow_succ']
      have hc : c+1+j=c+(j+1) := by omega
      have hx : x+b+b*(j:ℝ)=x+b*((j+1:ℕ):ℝ) := by push_cast; ring
      rw [hc,hx]
      ring
    rw [hs]
    ring

/-- A total indexer on the finite list of pairs, used only in its actual
length. It avoids any assumption about the list order in the product. -/
def pairAt : List (ℝ×ℝ) → ℕ → ℝ×ℝ
  | [], _ => (0,0)
  | p::_, 0 => p
  | _::rs, i+1 => pairAt rs i

lemma pairAt_append_lt (rs ss : List (ℝ×ℝ)) (i : ℕ) (hi : i<rs.length) :
    pairAt (rs++ss) i=pairAt rs i := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons p rs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append,pairAt]
      exact ih i (by simpa using hi)

lemma pairAt_append_last (rs : List (ℝ×ℝ)) (p : ℝ×ℝ) :
    pairAt (rs++[p]) rs.length=p := by
  induction rs with
  | nil => rfl
  | cons q rs ih => simpa only [List.cons_append,List.length_cons,pairAt] using ih

lemma pairAt_range_map (f : ℕ → ℝ×ℝ) (n i : ℕ) (hi : i<n) :
    pairAt ((List.range n).map f) i=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append]
    by_cases h : i<n
    · rw [pairAt_append_lt _ _ i (by simpa using h)]
      exact ih h
    · have he : i=n := by omega
      subst i
      simpa only [List.length_map,List.length_range,List.map_cons,List.map_nil] using
        pairAt_append_last ((List.range n).map f) (f n)

/-- The literal finite geometric fold is a rectangular sum, with no tail
completion atoms in the raw expression. -/
theorem raw_box_sum (K : ℕ) (rs : List (ℝ×ℝ))
    (F : ℕ → ℝ → ℝ) (c : ℕ) (x : ℝ) :
    raw K rs F c x =
      ∑ g ∈ box rs.length (fun _ => K),
        (∏ i ∈ range rs.length,(pairAt rs i).1^g i) *
        F (c+∑ i ∈ range rs.length,g i)
          (x+∑ i ∈ range rs.length,(pairAt rs i).2*(g i:ℝ)) := by
  classical
  induction rs generalizing c x with
  | nil => simp [raw,box]
  | cons p rs ih =>
    simp only [raw,List.length_cons,box]
    rw [rawOne_sum]
    have ht : Set.InjOn (fun j : ℕ => j) (↑(range K) : Set ℕ) :=
      fun _ _ _ _ he => he
    rw [sum_cons_union _ _ _ _ ht]
    apply sum_congr rfl
    intro j _
    rw [ih (c+j) (x+p.2*(j:ℝ)),Finset.mul_sum]
    apply sum_congr rfl
    intro g _
    rw [Finset.prod_range_succ'
          (fun i => (pairAt (p::rs) i).1^consLag j g i) rs.length,
        Finset.sum_range_succ' (fun i => consLag j g i) rs.length,
        Finset.sum_range_succ'
          (fun i => (pairAt (p::rs) i).2*(consLag j g i:ℝ)) rs.length]
    simp only [pairAt,consLag]
    have hcount : c+j+(∑ i ∈ range rs.length,g i)=
        c+(j+∑ i ∈ range rs.length,g i) := by omega
    have hscore : x+p.2*(j:ℝ)+(∑ i ∈ range rs.length,(pairAt rs i).2*(g i:ℝ))=
        x+(p.2*(j:ℝ)+∑ i ∈ range rs.length,(pairAt rs i).2*(g i:ℝ)) := by ring
    rw [hcount,hscore]
    ring

theorem raw_literal_sum (z : ℝ) (h K : ℕ) (B : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ) (c : ℕ) (x : ℝ) :
    raw K (literalIncrements z h B) F c x =
      ∑ g ∈ box (h+1) (fun _ => K),
        incrementWeight h (actualRatio z) g *
          F (c+∑ i ∈ range (h+1),g i) (x+incrementScore h B g) := by
  rw [raw_box_sum,show (literalIncrements z h B).length=h+1 by
    simp [literalIncrements]]
  apply sum_congr rfl
  intro g _
  have hp : (∏ i ∈ range (h+1),(pairAt (literalIncrements z h B) i).1^g i)=
      incrementWeight h (actualRatio z) g := by
    unfold incrementWeight
    apply prod_congr rfl
    intro i hi
    unfold literalIncrements
    rw [pairAt_range_map _ _ _ (mem_range.mp hi)]
  have hs : (∑ i ∈ range (h+1),(pairAt (literalIncrements z h B) i).2*(g i:ℝ))=
      incrementScore h B g := by
    unfold incrementScore
    apply sum_congr rfl
    intro i hi
    unfold literalIncrements
    rw [pairAt_range_map _ _ _ (mem_range.mp hi)]
  rw [hp,hs]

lemma accum_count (h : ℕ) (eps a g : ℕ → ℕ) :
    accum eps a g h=forcedCount h eps a+∑ i ∈ range (h+1),g i := by
  unfold accum forcedCount
  rw [Finset.sum_add_distrib,Nat.add_comm]

/-- The finite carry simplex can be extended to the product box because
the actual continuation vanishes outside the simplex. This is exactly
the raw evaluator of the terminal comparison, not an independent model. -/
theorem residue_sum_raw (z : ℝ) (m h t : ℕ) (B : ℕ → ℝ) (F : ℝ → ℝ) :
    let r := actualRatio z
    let eps := parity m
    let G := literalSuffix (LiteralDyadicPaths.tiltRatio z) t (m/2^h) (2^(h+1))
    let K := m/2^h+1
    (∑ ag ∈ codeSet m h,residueWeight h r eps ag.1*incrementWeight h r ag.2*
      (G (accum eps ag.1 ag.2 h)*F (residueScore h B eps ag.1+incrementScore h B ag.2))) =
    ∑ a ∈ box (h+1) (radix h),residueWeight h r eps a*
      raw K (literalIncrements z h B) (fun i y => G i*F y)
        (forcedCount h eps a) (residueScore h B eps a) := by
  classical
  intro r eps G K
  let f : (ℕ→ℕ)×(ℕ→ℕ) → ℝ := fun ag =>
    residueWeight h r eps ag.1*incrementWeight h r ag.2*
      (G (accum eps ag.1 ag.2 h)*F (residueScore h B eps ag.1+incrementScore h B ag.2))
  change (∑ ag ∈ codeSet m h,f ag)=_
  rw [codeSet,Finset.sum_filter]
  have hf (ag : (ℕ→ℕ)×(ℕ→ℕ)) :
      (if accum (parity m) ag.1 ag.2 h≤m/2^h then f ag else 0)=f ag := by
    by_cases hc : accum (parity m) ag.1 ag.2 h≤m/2^h
    · rw [ite_eq_left hc]
    · have hz : G (accum eps ag.1 ag.2 h)=0 := by
        change literalSuffix (LiteralDyadicPaths.tiltRatio z) t (m/2^h)
          (2^(h+1)) (accum (parity m) ag.1 ag.2 h)=0
        rw [literalSuffix,ite_eq_right hc]
      simp only [hc,ite_false,f,hz,zero_mul,mul_zero]
  simp_rw [hf]
  rw [Finset.sum_product (box (h+1) (radix h)) (box (h+1) (fun _ => m/2^h+1)) f]
  apply sum_congr rfl
  intro a _
  rw [raw_literal_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro g _
  dsimp [f]
  rw [accum_count]
  ring

/-- Exact raw normalization and source payoff identity, in the same
recursive evaluator used by literal_terminal_payment. -/
theorem actual_joint_raw_payment (z : ℝ) (hz : 0≤z) (m h t : ℕ)
    (hm : m<2^(h+1+t)) (B : ℕ → ℝ) (F : ℝ → ℝ) :
    let r := actualRatio z
    let eps := parity m
    let G := literalSuffix (LiteralDyadicPaths.tiltRatio z) t (m/2^h) (2^(h+1))
    let K := m/2^h+1
    LiteralDyadicPaths.mass (LiteralDyadicPaths.tiltRatio z) (h+1+t) m m 1 *
      jointExpect (h+1+t) m m 0 z (fun l => F (∑ i ∈ range (h+1),B i*(l i:ℝ))) =
      ∑ a ∈ box (h+1) (radix h),residueWeight h r eps a*
        raw K (literalIncrements z h B) (fun i y => G i*F y)
          (forcedCount h eps a) (residueScore h B eps a) := by
  dsimp only
  rw [actual_joint_residue_sum z hz m h t hm B F]
  exact residue_sum_raw z m h t B F

/-- Direct transport of the cumulative residue-class payment to the
original normalized source law. The only comparison input is the
explicit finite residue-class bound. No premise about reindexing,
normalizers, independent lags or source moments occurs. -/
theorem actual_joint_terminal_payment (z : ℝ) (hz : 0<z) (m h t : ℕ)
    (hm : m<2^(h+1+t)) (B : ℕ → ℝ) (hB : ∀ i,0≤B i)
    (F : ℝ → ℝ) (hF : Monotone F) (A : ℝ) :
    let r := actualRatio z
    let eps := parity m
    let K := m/2^h+1
    (∀ j≤h+1,
      (∑ a ∈ (box (h+1) (radix h)).filter (fun a => forcedCount h eps a≤j),
        residueWeight h r eps a*
          (score K (literalIncrements z h B) F (residueScore h B eps a)-A))≤0) →
    jointExpect (h+1+t) m m 0 z
      (fun l => F (∑ i ∈ range (h+1),B i*(l i:ℝ)))≤A := by
  classical
  intro r eps K hpre
  let s := box (h+1) (radix h)
  let W := LiteralDyadicPaths.mass (LiteralDyadicPaths.tiltRatio z) (h+1+t) m m 1
  have hW : 0<W := raw_mass_positive (h+1+t) m m 1 hm le_rfl z hz.le
  have hpay := literal_terminal_payment s (fun a => a) m h t z hz B hB F hF A
  have hpayment := hpay hpre
  have hn := actual_joint_raw_payment z hz.le m h t hm B F
  have hd := actual_joint_raw_payment z hz.le m h t hm B (fun _ => 1)
  dsimp only at hn hd
  rw [joint_const (h+1+t) m m 0 le_rfl z hz.le 1] at hd
  simp only [mul_one] at hd
  change W*jointExpect (h+1+t) m m 0 z
    (fun l => F (∑ i ∈ range (h+1),B i*(l i:ℝ)))=_ at hn
  change W=_ at hd
  have hpayment' : W*jointExpect (h+1+t) m m 0 z
      (fun l => F (∑ i ∈ range (h+1),B i*(l i:ℝ))) ≤ A*W := by
    rw [hn,hd]
    have hparity : (fun i : ℕ => m/2^i%2)=parity m := rfl
    rw [hparity] at hpayment
    simpa [s] using hpayment
  apply (mul_le_mul_iff_of_pos_left hW).mp
  calc
    _ ≤ A*W := hpayment'
    _ = _ := by ring

end

#print axioms raw_box_sum
#print axioms actual_joint_raw_payment
#print axioms actual_joint_terminal_payment
end Swarm.BBFM7.LiteralJointPrefix
