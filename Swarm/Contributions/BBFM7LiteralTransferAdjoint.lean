import Swarm.Contributions.BBFM7FiniteTransferAdjoint
import Swarm.Contributions.BBFM7AggregateLoss
import Swarm.Contributions.BBFM7SourcePathMultiscale

/-!
Exact cancellation of the literal source-block normalizers followed by
finite transfer reversal. The final scalar is the protected continuation
partition, not a substituted free distribution. All intermediate caps
disappear in reverse coordinates by binary carry arithmetic.
-/

open Finset BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss
open Swarm.BBFM7.FiniteTransferAdjoint
open scoped BigOperators

namespace Swarm.BBFM7.LiteralTransferAdjoint

noncomputable section

/-- Use a single finite box, padding the actual lag support by zero. -/
theorem conditional_raw (K m a : ℕ) (ha : a ≤ m) (hK : m ≤ K)
    (z : ℝ) (hz : 0 ≤ z) (f : ℕ → ℝ) :
    mass z (prefixNumerator m a)*conditional m a 0 z f =
      ∑ j ∈ range (K+1), if m-a ≤ j ∧ j ≤ m then
        mass z (sourceBlock m (m-j))*f j else 0 := by
  have hn := mass_prefix_positive m a ha z hz
  have hc : mass z (prefixNumerator m a)*conditional m a 0 z f =
      ∑ e ∈ range (a+1), excessWeight m a 0 z e*f (m-a+e) := by
    unfold conditional weighted
    simp only [Nat.sub_zero,mul_one]
    rw [excess_total_source m a ha z]
    field_simp [hn.ne']
  rw [hc]
  symm
  let g : ℕ → ℝ := fun j => if m-a ≤ j ∧ j ≤ m then
    mass z (sourceBlock m (m-j))*f j else 0
  change (∑ j ∈ range (K+1), g j) = _
  have htrim : (∑ j ∈ range (K+1), g j) = ∑ j ∈ range (m+1), g j := by
    symm
    apply Finset.sum_subset (range_mono (by omega))
    intro j _ hj
    have hj' : ¬ j ≤ m := by
      intro h
      exact hj (mem_range.mpr (by omega))
    simp [g,hj']
  have hzero : (∑ j ∈ range (m-a), g j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hn' : ¬ m-a ≤ j := by have := mem_range.mp hj; omega
    dsimp [g]
    exact ite_eq_right (fun hc => hn' hc.1)
  rw [htrim, show m+1=(m-a)+(a+1) by omega, Finset.sum_range_add,
    hzero, zero_add]
  apply Finset.sum_congr rfl
  intro e he
  have he' : e ≤ a := by have := mem_range.mp he; omega
  have hle : m-a+e ≤ m := by omega
  have hidx : m-(m-a+e)=a-e := by omega
  dsimp [g,excessWeight]
  rw [ite_eq_left ⟨by omega,hle⟩,ite_eq_left he',hidx]

lemma row_end (i m : ℕ) : levelRow (i+1) m = levelRow i m/2 := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih => exact ih (m/2)

lemma row_le (i m : ℕ) : levelRow i m ≤ m := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [row_end]
    exact (Nat.div_le_self _ _).trans ih

lemma tilt_pos (i : ℕ) (z : ℝ) (hz : 0 < z) : 0 < levelTilt i z := by
  induction i with
  | zero => exact hz
  | succ i ih =>
    rw [levelTilt_step]
    exact sq_pos_of_pos ih

lemma carry_gate (m j k : ℕ) (hj : j ≤ m) :
    m/2-(m-j)/2 ≤ k ↔ j ≤ 2*k+m%2 := by omega

def ratio (z : ℝ) (i : ℕ) : ℝ := rho (levelTilt i z)

def rowConstant (m : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  (1+levelTilt i z)^(2*levelRow i m)

/-- The actual evaluated prefix below lag j at level i. -/
def suffixMass (m : ℕ) (z : ℝ) (i j : ℕ) : ℝ :=
  mass (levelTilt (i+1) z)
    (prefixNumerator (levelRow (i+1) m) ((levelRow i m-j)/2))

def ratioRoot (m : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  if j ≤ m then ratio z 0^j else 0

def ratioEdge (m : ℕ) (z : ℝ) (i j k : ℕ) : ℝ :=
  if k ≤ levelRow (i+1) m ∧ j ≤ 2*k+levelRow i m%2 then
    ratio z (i+1)^k else 0

def rawRoot (m : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  rowConstant m z 0*ratioRoot m z j

def rawEdge (m : ℕ) (z : ℝ) (i j k : ℕ) : ℝ :=
  rowConstant m z (i+1)*ratioEdge m z i j k

theorem literal_block_factor (m : ℕ) (z : ℝ) (hz : 0 < z) (i j : ℕ)
    (hj : j ≤ levelRow i m) :
    mass (levelTilt i z) (sourceBlock (levelRow i m) (levelRow i m-j)) =
      rowConstant m z i*ratio z i^j*suffixMass m z i j := by
  have h := mass_block (levelRow i m) (levelRow i m-j) (by omega)
    (levelTilt i z)
  rw [show levelRow i m-(levelRow i m-j)=j by omega] at h
  have hf := block_factor_shift (levelRow i m) (levelRow i m-j) j
    (by omega) (levelTilt i z) (tilt_pos i z hz)
  rw [show levelRow i m-j+j=levelRow i m by omega,
    Nat.sub_self,pow_zero,mul_one,
    show levelRow i m-(levelRow i m-j)=j by omega] at hf
  rw [h,hf]
  simp only [rowConstant,ratio,suffixMass,row_end i m,levelTilt_step i z]
  ring

/-- An additive score over any consecutive prefix, with arbitrary real
coefficients and arbitrary initial shift. -/
def addScore (B : ℕ → ℝ) : ℕ → ℕ → ℝ → (ℕ → ℕ) → ℝ
  | 0, _, x, _ => x
  | n+1, t, x, l => addScore B n (t+1) (x+B t*(l 0:ℝ)) (fun i => l (i+1))

theorem addScore_eq (B : ℕ → ℝ) (n t : ℕ) (x : ℝ) (l : ℕ → ℕ) :
    addScore B n t x l = x+∑ i ∈ range n, B (t+i)*(l i:ℝ) := by
  induction n generalizing t x l with
  | zero => simp [addScore]
  | succ n ih =>
    rw [addScore, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have he : (∑ i ∈ range n, B (t+1+i)*(l (i+1):ℝ)) =
        ∑ i ∈ range n, B (t+(i+1))*(l (i+1):ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show t+1+i=t+(i+1) by omega]
    rw [he]
    ring

/-- Cancel the source normalizer at each level; keep the exact protected
suffix at the final level. This holds before any payoff comparison. -/
theorem walk_source (K m : ℕ) (z : ℝ) (hz : 0 < z) (hK : m ≤ K)
    (B : ℕ → ℝ) (F : ℝ → ℝ) (n t j : ℕ) (x : ℝ)
    (hj : j ≤ levelRow t m) :
    walk K (rawEdge m z) B (fun k y => suffixMass m z (t+n) k*F y)
        n t j x =
      suffixMass m z t j *
        jointExpect n (levelRow (t+1) m) ((levelRow t m-j)/2) 0
          (levelTilt (t+1) z) (fun l => F (addScore B n (t+1) x l)) := by
  induction n generalizing t j x with
  | zero => simp [walk,jointExpect,addScore]
  | succ n ih =>
    let M := levelRow (t+1) m
    let a := (levelRow t m-j)/2
    let y := levelTilt (t+1) z
    let f : ℕ → ℝ := fun k => jointExpect n (M/2) ((M-k)/2) 0 (y^2)
      (fun l => F (addScore B n (t+2) (x+B (t+1)*(k:ℝ)) l))
    have ha : a ≤ M := by
      dsimp [a,M]
      rw [row_end]
      omega
    have hmK : M ≤ K := (row_le (t+1) m).trans hK
    have hy : 0 < y := tilt_pos (t+1) z hz
    change (∑ k ∈ range (K+1), rawEdge m z t j k *
        walk K (rawEdge m z) B (fun k' y' => suffixMass m z (t+(n+1)) k'*F y')
          n (t+1) k (x+B (t+1)*(k:ℝ))) =
      mass y (prefixNumerator M a)*conditional M a 0 y f
    rw [conditional_raw K M a ha hmK y hy.le f]
    apply Finset.sum_congr rfl
    intro k _
    have hgate : (M-a ≤ k ∧ k ≤ M) ↔
        (k ≤ levelRow (t+1) m ∧ j ≤ 2*k+levelRow t m%2) := by
      dsimp [M,a]
      rw [row_end t m, carry_gate _ j k hj]
      exact and_comm
    by_cases h : M-a ≤ k ∧ k ≤ M
    · have he := hgate.mp h
      have hrec := ih (t+1) k (x+B (t+1)*(k:ℝ)) he.1
      have hr : walk K (rawEdge m z) B
          (fun k' y' => suffixMass m z (t+(n+1)) k'*F y')
          n (t+1) k (x+B (t+1)*(k:ℝ)) =
          suffixMass m z (t+1) k*f k := by
        simpa only [f,M,y,row_end (t+1) m,levelTilt_step (t+1) z,
          show t+1+n=t+(n+1) by omega] using hrec
      have hb := literal_block_factor m z hz (t+1) k he.1
      change mass y (sourceBlock M (M-k)) =
        rowConstant m z (t+1)*ratio z (t+1)^k*suffixMass m z (t+1) k at hb
      simp only [rawEdge,ratioEdge,ite_eq_left he,ite_eq_left h,hr,hb]
      ring
    · have he : ¬ (k ≤ levelRow (t+1) m ∧ j ≤ 2*k+levelRow t m%2) :=
        fun h' => h (hgate.mpr h')
      rw [rawEdge,ratioEdge,ite_eq_right he,mul_zero,ite_eq_right h,zero_mul]

theorem root_source (K m : ℕ) (z : ℝ) (hz : 0 < z) (hK : m ≤ K)
    (B : ℕ → ℝ) (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    forwardTotal K (rawEdge m z) B (rawRoot m z) (suffixMass m z n) F n x =
      mass z (prefixNumerator m m) *
        jointExpect (n+1) m m 0 z (fun l => F (addScore B (n+1) 0 x l)) := by
  let f : ℕ → ℝ := fun j => jointExpect n (m/2) ((m-j)/2) 0 (z^2)
    (fun l => F (addScore B n 1 (x+B 0*(j:ℝ)) l))
  change (∑ j ∈ range (K+1), rawRoot m z j *
      walk K (rawEdge m z) B (fun k y => suffixMass m z n k*F y)
        n 0 j (x+B 0*(j:ℝ))) =
    mass z (prefixNumerator m m)*conditional m m 0 z f
  rw [conditional_raw K m m le_rfl hK z hz.le f]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ≤ m
  · have hj' : j ≤ levelRow 0 m := hj
    have hw := walk_source K m z hz hK B F n 0 j (x+B 0*(j:ℝ)) hj'
    have hrec : walk K (rawEdge m z) B (fun k y => suffixMass m z n k*F y)
        n 0 j (x+B 0*(j:ℝ)) = suffixMass m z 0 j*f j := by
      simpa only [Nat.zero_add,levelRow,levelTilt,f] using hw
    have hb := literal_block_factor m z hz 0 j hj'
    change mass z (sourceBlock m (m-j)) =
      rowConstant m z 0*ratio z 0^j*suffixMass m z 0 j at hb
    simp only [rawRoot,ratioRoot,ite_eq_left hj,Nat.sub_self,zero_le,true_and,
      hrec,hb]
    ring
  · simp [rawRoot,ratioRoot,hj]

/-- This is precisely the backward predecessor-cone payoff recurrence:
for a fixed coarser lag j, all finer lags are at most 2*j+parity. The
current level's own ratio and score are supplied by the caller. -/
def backPay (m : ℕ) (z : ℝ) (B : ℕ → ℝ) (F : ℝ → ℝ) :
    ℕ → ℕ → ℝ → ℝ
  | 0, _, x => F x
  | n+1, j, x => ∑ i ∈ range (2*j+levelRow n m%2+1),
      ratio z n^i * backPay m z B F n i (x+B n*(i:ℝ))

lemma reverse_invalid (K m : ℕ) (z : ℝ) (B : ℕ → ℝ) (F : ℝ → ℝ)
    (n j : ℕ) (x : ℝ) (hj : ¬ j ≤ levelRow n m) :
    reverse K (ratioEdge m z) B (ratioRoot m z) F n j x = 0 := by
  cases n with
  | zero =>
    change ¬ j ≤ m at hj
    simp [reverse,ratioRoot,hj]
  | succ n => simp [reverse,ratioEdge,hj]

/-- The intermediate source capacity constraints are redundant in the
reverse direction. The terminal lag is the only remaining capacity. -/
theorem reverse_cone (K m : ℕ) (z : ℝ) (hK : m ≤ K) (B : ℕ → ℝ)
    (F : ℝ → ℝ) (n j : ℕ) (x : ℝ) (hj : j ≤ levelRow n m) :
    reverse K (ratioEdge m z) B (ratioRoot m z) F n j x =
      ratio z n^j*backPay m z B F n j (x+B n*(j:ℝ)) := by
  induction n generalizing j x with
  | zero =>
    change j ≤ m at hj
    simp [reverse,ratioRoot,backPay,hj]
  | succ n ih =>
    let L := 2*j+levelRow n m%2
    have hL : L ≤ levelRow n m := by
      dsimp [L]
      rw [row_end n m] at hj
      omega
    have hLK : L ≤ K := hL.trans ((row_le n m).trans hK)
    let g : ℕ → ℝ := fun i => ratioEdge m z n i j *
      reverse K (ratioEdge m z) B (ratioRoot m z) F n i (x+B (n+1)*(j:ℝ))
    change (∑ i ∈ range (K+1), g i) =
      ratio z (n+1)^j*(∑ i ∈ range (L+1), ratio z n^i *
        backPay m z B F n i (x+B (n+1)*(j:ℝ)+B n*(i:ℝ)))
    have ht : (∑ i ∈ range (K+1), g i) = ∑ i ∈ range (L+1), g i := by
      symm
      apply Finset.sum_subset (range_mono (by omega))
      intro i _ hi
      have hi' : ¬ i ≤ L := by
        intro h
        exact hi (mem_range.mpr (by omega))
      have hn : ¬ i ≤ 2*j+levelRow n m%2 := by
        simpa only [L] using hi'
      simp [g,ratioEdge,hj,hn]
    rw [ht,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hiL : i ≤ L := by have := mem_range.mp hi; omega
    have hiM : i ≤ levelRow n m := hiL.trans hL
    have hg : j ≤ levelRow (n+1) m ∧ i ≤ 2*j+levelRow n m%2 :=
      ⟨hj,hiL⟩
    simp only [g,ratioEdge,ite_eq_left hg]
    rw [ih i (x+B (n+1)*(j:ℝ)) hiM]

/-- Exact normalized-source numerator in backward coordinates, with no
source-to-comparator inequality hypothesis. The final positive common
row factor cancels when the corresponding F=1 normalizer is used. -/
theorem actual_reverse_identity (K m : ℕ) (z : ℝ) (hz : 0 < z) (hK : m ≤ K)
    (B : ℕ → ℝ) (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    mass z (numB (2*m)) *
      jointExpect (n+1) m m 0 z (fun l => F (addScore B (n+1) 0 x l)) =
      rowProd (rowConstant m z) n *
        ∑ j ∈ range (levelRow n m+1), suffixMass m z n j * ratio z n^j *
          backPay m z B F n j (x+B n*(j:ℝ)) := by
  calc
    _ = forwardTotal K (rawEdge m z) B (rawRoot m z) (suffixMass m z n) F n x := by
      simpa only [prefixNumerator,tailFactor_self,one_mul] using
        (root_source K m z hz hK B F n x).symm
    _ = ∑ j ∈ range (K+1), suffixMass m z n j *
        reverse K (rawEdge m z) B (rawRoot m z) F n j x :=
      forward_reverse K (rawEdge m z) B (rawRoot m z) (suffixMass m z n) F n x
    _ = rowProd (rowConstant m z) n *
        ∑ j ∈ range (K+1), suffixMass m z n j *
          reverse K (ratioEdge m z) B (ratioRoot m z) F n j x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have h := reverse_scale K (ratioEdge m z) B (ratioRoot m z)
        (rowConstant m z) F n j x
      change reverse K (rawEdge m z) B (rawRoot m z) F n j x =
        rowProd (rowConstant m z) n *
          reverse K (ratioEdge m z) B (ratioRoot m z) F n j x at h
      rw [h]
      ring
    _ = _ := by
      have hrow : levelRow n m ≤ K := (row_le n m).trans hK
      have ht : (∑ j ∈ range (K+1), suffixMass m z n j *
          reverse K (ratioEdge m z) B (ratioRoot m z) F n j x) =
          ∑ j ∈ range (levelRow n m+1), suffixMass m z n j *
            reverse K (ratioEdge m z) B (ratioRoot m z) F n j x := by
        symm
        apply Finset.sum_subset (range_mono (by omega))
        intro j _ hj
        have hn : ¬ j ≤ levelRow n m := by
          intro h
          exact hj (mem_range.mpr (by omega))
        rw [reverse_invalid K m z B F n j x hn,mul_zero]
      rw [ht]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ levelRow n m := by have := mem_range.mp hj; omega
      rw [reverse_cone K m z hK B F n j x hj']
      ring

/-- The continuation weight is genuinely antitone, with zero extension
past the final source capacity. No bound on the unused suffix depth is
needed. -/
def terminalWeight (m : ℕ) (z : ℝ) (n j : ℕ) : ℝ :=
  if j ≤ levelRow n m then suffixMass m z n j else 0

theorem terminalWeight_nonneg (m : ℕ) (z : ℝ) (hz : 0 < z) (n j : ℕ) :
    0 ≤ terminalWeight m z n j := by
  by_cases hj : j ≤ levelRow n m
  · rw [terminalWeight,ite_eq_left hj]
    unfold suffixMass
    have ha : (levelRow n m-j)/2 ≤ levelRow (n+1) m := by
      rw [row_end n m]
      omega
    exact (mass_prefix_positive _ _ ha _ (tilt_pos (n+1) z hz).le).le
  · simp [terminalWeight,hj]

theorem terminalWeight_antitone (m : ℕ) (z : ℝ) (hz : 0 < z) (n : ℕ) :
    Antitone (terminalWeight m z n) := by
  intro i j hij
  by_cases hj : j ≤ levelRow n m
  · rw [terminalWeight,ite_eq_left hj,terminalWeight,ite_eq_left (hij.trans hj)]
    unfold suffixMass
    apply mass_prefix_mono _ _ _ _ _ _ (tilt_pos (n+1) z hz).le
    · omega
    · rw [row_end n m]
      omega
  · rw [terminalWeight,ite_eq_right hj]
    exact terminalWeight_nonneg m z hz n i

lemma rowProd_pos (m : ℕ) (z : ℝ) (hz : 0 < z) (n : ℕ) :
    0 < rowProd (rowConstant m z) n := by
  have hc (i : ℕ) : 0 < rowConstant m z i := by
    unfold rowConstant
    have ht := tilt_pos i z hz
    positivity
  induction n with
  | zero => exact hc 0
  | succ n ih => exact mul_pos ih (hc (n+1))

def reverseNumerator (m : ℕ) (z : ℝ) (B : ℕ → ℝ) (F : ℝ → ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (levelRow n m+1), suffixMass m z n j * ratio z n^j *
    backPay m z B F n j (x+B n*(j:ℝ))

/-- The normalized actual law equals the finite reverse law with literal
terminal continuation. This equality has no assumed comparator identity,
moment bound, or independence premise. -/
theorem actual_reverse_expectation (m : ℕ) (z : ℝ) (hz : 0 < z)
    (B : ℕ → ℝ) (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    jointExpect (n+1) m m 0 z (fun l => F (addScore B (n+1) 0 x l)) =
      reverseNumerator m z B F n x /
        reverseNumerator m z B (fun _ => 1) n x := by
  let P := mass z (numB (2*m))
  let C := rowProd (rowConstant m z) n
  let N := reverseNumerator m z B F n x
  let D := reverseNumerator m z B (fun _ => 1) n x
  let E := jointExpect (n+1) m m 0 z (fun l => F (addScore B (n+1) 0 x l))
  have hF : P*E=C*N := actual_reverse_identity m m z hz le_rfl B F n x
  have h1 := actual_reverse_identity m m z hz le_rfl B (fun _ => 1) n x
  rw [joint_const (n+1) m m 0 le_rfl z hz.le 1,mul_one] at h1
  have hD : P=C*D := h1
  have hP : 0 < P := by
    simpa only [P,prefixNumerator,tailFactor_self,one_mul] using
      mass_prefix_positive m m le_rfl z hz.le
  have hC : 0 < C := rowProd_pos m z hz n
  have hd : D ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at hD
    exact hP.ne' hD
  change E=N/D
  apply (eq_div_iff hd).2
  apply mul_left_cancel₀ hC.ne'
  calc
    C*(E*D)= (C*D)*E := by ring
    _ = P*E := by rw [← hD]
    _ = C*N := hF

end

#print axioms terminalWeight_antitone
#print axioms actual_reverse_expectation
#print axioms conditional_raw
#print axioms walk_source
#print axioms reverse_cone
#print axioms actual_reverse_identity

end Swarm.BBFM7.LiteralTransferAdjoint
