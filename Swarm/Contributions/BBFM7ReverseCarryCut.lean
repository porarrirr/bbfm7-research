import Swarm.Contributions.BBFM7PositiveCarryResidue
import Swarm.Contributions.BBFM7LiteralDyadicPaths

/-!
Reverse the direction of the carry constraint. All intermediate capacities
are redundant given the last capacity. Conditional on the last lag, the
earlier path uses nested upper cutoffs and an increasing normalized payoff.
Consequently one antitone scalar suffix weight suffices: no simultaneous
likelihood-ratio comparison between inflated and actual ratios is needed.
-/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ReverseCarryCut

open PositiveCarryResidue

theorem row_step (m i : ℕ) :
    m/2^i = 2*(m/2^(i+1))+(m/2^i)%2 := by
  have he : m/2^(i+1) = (m/2^i)/2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [he]
  omega

/-- The literal upper capacities on every earlier lag follow from the
last capacity and the exact carry inequalities. -/
theorem capacity_iff (m h : ℕ) (l : ℕ → ℕ)
    (hc : CarryOK h (fun i => (m/2^i)%2) l) :
    (∀ i ≤ h, l i ≤ m/2^i) ↔ l h ≤ m/2^h := by
  constructor
  · exact fun hh => hh h le_rfl
  · intro hh
    have aux : ∀ t ≤ h, l (h-t) ≤ m/2^(h-t) := by
      intro t
      induction t with
      | zero =>
        intro _
        simpa using hh
      | succ t ih =>
        intro ht
        have ht' : t ≤ h := by omega
        have hi : h-(t+1) < h := by omega
        have he : h-(t+1)+1 = h-t := by omega
        have hp : l ((h-(t+1))+1) ≤ m/2^((h-(t+1))+1) := by
          have hp0 := ih ht'
          rwa [← he] at hp0
        have hcarry := hc (h-(t+1)) hi
        calc l (h-(t+1)) ≤ 2*l ((h-(t+1))+1)+(m/2^(h-(t+1)))%2 := hcarry
          _ ≤ 2*(m/2^((h-(t+1))+1))+(m/2^(h-(t+1)))%2 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) _
          _ = m/2^(h-(t+1)) := (row_step m (h-(t+1))).symm
    intro i hi
    have hp := aux (h-i) (by omega)
    rwa [show h-(h-i)=i by omega] at hp

theorem last_encoded (h : ℕ) (eps a g : ℕ → ℕ) (ha : DigitsOK h a) :
    encode h eps a g h = accum eps a g h := by
  have hr : radix h h = 1 := by simp [radix]
  have h0 : a h = 0 := by
    have h := ha h le_rfl
    rw [hr] at h
    omega
  simp [encode, hr, h0]

/-- In the new coordinates the complete source capacity is one
simplex cutoff on the sum of ordinary and forced increments. -/
theorem encoded_capacity_iff (m h : ℕ) (a g : ℕ → ℕ)
    (ha : DigitsOK h a) :
    let eps : ℕ → ℕ := fun i => (m/2^i)%2
    (∀ i ≤ h, encode h eps a g i ≤ m/2^i) ↔
      accum eps a g h ≤ m/2^h := by
  intro eps
  have he : ∀ i < h, eps i ≤ 1 := by
    intro i _
    dsimp [eps]
    omega
  rw [capacity_iff m h _ (encode_carry h eps a g he ha),
    last_encoded h eps a g ha]

noncomputable section

/-- Antitone scalar reweighting decreases every monotone expectation.
The cross-multiplied form permits a zero reweighting on some indices. -/
theorem antitone_tilt (s : Finset ℕ) (w f g : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : Monotone f) (hg : Antitone g) :
    (∑ i ∈ s, w i)*(∑ i ∈ s, w i*g i*f i) ≤
      (∑ i ∈ s, w i*g i)*(∑ i ∈ s, w i*f i) := by
  have hn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      w i*w j*((f j-f i)*(g i-g j)) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    apply mul_nonneg (mul_nonneg (hw i) (hw j))
    rcases le_total i j with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
  have he (i j : ℕ) :
      w i*w j*((f j-f i)*(g i-g j)) =
        ((w i*g i)*(w j*f j)+(w i*f i)*(w j*g j)) -
          ((w i*g i*f i)*w j+w i*(w j*g j*f j)) := by ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hn
  rw [rect_mass s s (fun i => w i*g i) (fun j => w j*f j),
      rect_mass s s (fun i => w i*f i) (fun j => w j*g j),
      rect_mass s s (fun i => w i*g i*f i) w,
      rect_mass s s w (fun j => w j*g j*f j)] at hn
  nlinarith only [hn]

/-- Enlarging the upper cutoff increases the weighted expectation. -/
theorem cutoff_cross (n N : ℕ) (hn : n ≤ N) (w f : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : Monotone f) :
    (∑ i ∈ range N, w i)*(∑ i ∈ range n, w i*f i) ≤
      (∑ i ∈ range n, w i)*(∑ i ∈ range N, w i*f i) := by
  let g : ℕ → ℝ := fun i => if i<n then 1 else 0
  have hg : Antitone g := by
    intro i j hij
    by_cases hj : j<n
    · simp [g, hj, lt_of_le_of_lt hij hj]
    · by_cases hi : i<n <;> simp [g, hj, hi]
  have hs : (range N).filter (fun i => i<n) = range n := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hW : (∑ i ∈ range N, w i*g i) = ∑ i ∈ range n, w i := by
    rw [← hs, Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i<n <;> simp [g, hi]
  have hP : (∑ i ∈ range N, w i*g i*f i) =
      ∑ i ∈ range n, w i*f i := by
    rw [← hs, Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i<n <;> simp [g, hi]
  have h := antitone_tilt (range N) w f g hw hf hg
  rwa [hW, hP] at h

/-- Prefix partition given the immediately following (coarser) lag. -/
def revMass (r : ℕ → ℝ) (eps : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | d+1, k => ∑ j ∈ range (2*k+eps d+1), r d^j*revMass r eps d j

def revPay (r : ℕ → ℝ) (eps : ℕ → ℕ) (B : ℕ → ℝ) (F : ℝ → ℝ) :
    ℕ → ℕ → ℝ → ℝ
  | 0, _, x => F x
  | d+1, k, x => ∑ j ∈ range (2*k+eps d+1),
      r d^j*revPay r eps B F d j (x+B d*(j:ℝ))

theorem revMass_pos (r : ℕ → ℝ) (eps : ℕ → ℕ) (hr : ∀ i, 0 ≤ r i) :
    ∀ d k, 0 < revMass r eps d k := by
  intro d
  induction d with
  | zero => intro k; norm_num [revMass]
  | succ d ih =>
    intro k
    rw [revMass]
    have h : 0 < r d^0*revMass r eps d 0 := by simpa using ih 0
    exact h.trans_le (Finset.single_le_sum
      (fun j _ => mul_nonneg (pow_nonneg (hr d) j) (ih j).le)
      (show 0 ∈ range (2*k+eps d+1) by simp))

def revMean (r : ℕ → ℝ) (eps : ℕ → ℕ) (B : ℕ → ℝ) (F : ℝ → ℝ)
    (d k : ℕ) (x : ℝ) : ℝ :=
  revPay r eps B F d k x / revMass r eps d k

def rootWeight (r : ℕ → ℝ) (eps : ℕ → ℕ) (d j : ℕ) : ℝ :=
  r d^j*revMass r eps d j

theorem rootWeight_nonneg (r : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i) (d j : ℕ) :
    0 ≤ rootWeight r eps d j :=
  mul_nonneg (pow_nonneg (hr d) _) (revMass_pos r eps hr d j).le

lemma weighted_mean_cancel (r : ℕ → ℝ) (eps : ℕ → ℕ)
    (B : ℕ → ℝ) (F : ℝ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (d j : ℕ) (x : ℝ) :
    rootWeight r eps d j * revMean r eps B F d j x =
      r d^j*revPay r eps B F d j x := by
  unfold rootWeight revMean
  field_simp [(revMass_pos r eps hr d j).ne']

lemma revPay_as_sum (r : ℕ → ℝ) (eps : ℕ → ℕ)
    (B : ℕ → ℝ) (F : ℝ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (d k : ℕ) (x : ℝ) :
    revPay r eps B F (d+1) k x =
      ∑ j ∈ range (2*k+eps d+1),
        rootWeight r eps d j * revMean r eps B F d j (x+B d*(j:ℝ)) := by
  rw [revPay]
  apply sum_congr rfl
  intro j _
  rw [weighted_mean_cancel r eps B F hr]

/-- Backward conditional monotonicity in both the cutoff and the already
accumulated score. This uses only the very same ratios r throughout. -/
theorem revMean_mono (r : ℕ → ℝ) (eps : ℕ → ℕ)
    (B : ℕ → ℝ) (F : ℝ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hB : ∀ i, 0 ≤ B i) (hF : Monotone F) :
    ∀ d k l x y, k ≤ l → x ≤ y →
      revMean r eps B F d k x ≤ revMean r eps B F d l y := by
  intro d
  induction d with
  | zero =>
    intro k l x y _ hxy
    simpa [revMean, revMass, revPay] using hF hxy
  | succ d ih =>
    intro k l x y hkl hxy
    let w := rootWeight r eps d
    let fx : ℕ → ℝ := fun j => revMean r eps B F d j (x+B d*(j:ℝ))
    let fy : ℕ → ℝ := fun j => revMean r eps B F d j (y+B d*(j:ℝ))
    have hmono : Monotone fy := by
      intro i j hij
      apply ih i j _ _ hij
      have hijR : (i:ℝ)≤j := by exact_mod_cast hij
      exact add_le_add_right (mul_le_mul_of_nonneg_left hijR (hB d)) _
    have hf (j : ℕ) : fx j ≤ fy j :=
      ih j j _ _ le_rfl (add_le_add_left hxy _)
    let n := 2*k+eps d+1
    let N := 2*l+eps d+1
    have hn : n ≤ N := by dsimp [n, N]; omega
    have hW (j : ℕ) : 0 ≤ w j := rootWeight_nonneg r eps hr d j
    have hcut := cutoff_cross n N hn w fy hW hmono
    have hpay : (∑ j ∈ range n, w j*fx j) ≤ ∑ j ∈ range n, w j*fy j := by
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hf j) (hW j))
    have hmassN : 0 ≤ ∑ j ∈ range N, w j := sum_nonneg (fun j _ => hW j)
    have h := (mul_le_mul_of_nonneg_left hpay hmassN).trans hcut
    have hnk : (∑ j ∈ range n, w j) = revMass r eps (d+1) k := rfl
    have hNl : (∑ j ∈ range N, w j) = revMass r eps (d+1) l := rfl
    have hfx : (∑ j ∈ range n, w j*fx j) = revPay r eps B F (d+1) k x :=
      (revPay_as_sum r eps B F hr d k x).symm
    have hfy : (∑ j ∈ range N, w j*fy j) = revPay r eps B F (d+1) l y :=
      (revPay_as_sum r eps B F hr d l y).symm
    rw [hnk, hNl, hfx, hfy] at h
    unfold revMean
    apply (div_le_div_iff₀ (revMass_pos r eps hr (d+1) k)
      (revMass_pos r eps hr (d+1) l)).2
    simpa only [mul_comm] using h

/-- Remove a decreasing completion weight from the last lag of a finite
reverse-prefix law. The previous capacities are already redundant by
capacity_iff; this is not a product-law assumption about actual lags. -/
theorem remove_suffix (r : ℕ → ℝ) (eps : ℕ → ℕ)
    (B : ℕ → ℝ) (F : ℝ → ℝ) (g : ℕ → ℝ) (d K : ℕ)
    (hr : ∀ i, 0 ≤ r i) (hB : ∀ i, 0 ≤ B i)
    (hF : Monotone F) (hg : Antitone g) :
    (∑ j ∈ range (K+1), rootWeight r eps d j)*
      (∑ j ∈ range (K+1), g j*(r d^j*revPay r eps B F d j (B d*(j:ℝ)))) ≤
      (∑ j ∈ range (K+1), rootWeight r eps d j*g j)*
        (∑ j ∈ range (K+1), r d^j*revPay r eps B F d j (B d*(j:ℝ))) := by
  let f : ℕ → ℝ := fun j => revMean r eps B F d j (B d*(j:ℝ))
  have hf : Monotone f := by
    intro i j hij
    apply revMean_mono r eps B F hr hB hF d i j _ _ hij
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (hB d)
  have h1 (j : ℕ) : rootWeight r eps d j*g j*f j =
      g j*(r d^j*revPay r eps B F d j (B d*(j:ℝ))) := by
    rw [show rootWeight r eps d j*g j*f j = g j*(rootWeight r eps d j*f j) by ring]
    exact congrArg (fun x : ℝ => g j*x)
      (weighted_mean_cancel r eps B F hr d j (B d*(j:ℝ)))
  have h2 (j : ℕ) : rootWeight r eps d j*f j =
      r d^j*revPay r eps B F d j (B d*(j:ℝ)) :=
    weighted_mean_cancel r eps B F hr d j (B d*(j:ℝ))
  have h := antitone_tilt (range (K+1)) (rootWeight r eps d) f g
    (rootWeight_nonneg r eps hr d) hf hg
  simpa only [h1, h2] using h

/-- Actual continuation partition, including the literal final capacity.
The stride w is the next dyadic stride, not the last retained stride. -/
def literalSuffix (r : ℕ → ℝ) (tail M w j : ℕ) : ℝ :=
  if j ≤ M then LiteralDyadicPaths.mass r tail (M/2) ((M-j)/2) w else 0

theorem literalSuffix_nonneg (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (tail M w j : ℕ) : 0 ≤ literalSuffix r tail M w j := by
  unfold literalSuffix
  split
  · exact LiteralDyadicPaths.mass_nonneg r hr _ _ _ _
  · exact le_rfl

theorem literalSuffix_antitone (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (tail M w : ℕ) : Antitone (literalSuffix r tail M w) := by
  intro i j hij
  by_cases hj : j ≤ M
  · simp only [literalSuffix, ite_eq_left hj, ite_eq_left (hij.trans hj)]
    exact LiteralDyadicPaths.mass_mono r hr tail (M/2) w (by omega)
  · rw [literalSuffix, ite_eq_right hj]
    exact literalSuffix_nonneg r hr tail M w i

theorem literal_suffix_stable (r : ℕ → ℝ) (tail M w K : ℕ)
    (hK : M ≤ K) (f : ℕ → ℝ) :
    (∑ j ∈ range (K+1), literalSuffix r tail M w j*f j) =
      ∑ j ∈ range (M+1), literalSuffix r tail M w j*f j := by
  symm
  apply Finset.sum_subset (range_mono (by omega))
  intro j _ hj
  have h : ¬j ≤ M := by
    simp only [mem_range] at hj
    omega
  simp [literalSuffix, h]

/-- The scalar suffix-removal inequality is instantiated at the real
source tilt ratios, exact binary parities and actual completion factor.
It holds on every finite cap K, and does not inflate any geometric ratio. -/
theorem literal_suffix_removal (z : ℝ) (hz : 0 ≤ z)
    (m d tail K : ℕ) (B : ℕ → ℝ) (F : ℝ → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hF : Monotone F) :
    let r : ℕ → ℝ := fun i => LiteralDyadicPaths.tiltRatio z (2^i)
    let eps : ℕ → ℕ := fun i => (m/2^i)%2
    let g := literalSuffix (LiteralDyadicPaths.tiltRatio z) tail (m/2^d) (2^(d+1))
    (∑ j ∈ range (K+1), rootWeight r eps d j)*
      (∑ j ∈ range (K+1), g j*(r d^j*revPay r eps B F d j (B d*(j:ℝ)))) ≤
      (∑ j ∈ range (K+1), rootWeight r eps d j*g j)*
        (∑ j ∈ range (K+1), r d^j*revPay r eps B F d j (B d*(j:ℝ))) := by
  dsimp only
  exact remove_suffix _ _ B F _ d K
    (fun i => LiteralDyadicPaths.tiltRatio_nonneg z hz (2^i))
    hB hF (literalSuffix_antitone _ (LiteralDyadicPaths.tiltRatio_nonneg z hz) _ _ _)

/-- The source-specific weighted path product itself factors, with the
remaining finite cutoff and continuation depending only on the sum of
increments. This is a literal pointwise identity, not an independence
claim for the finite actual law. -/
theorem encoded_literal_weight (z : ℝ) (m h tail : ℕ) (a g : ℕ → ℕ)
    (ha : DigitsOK h a) :
    let r : ℕ → ℝ := fun i => LiteralDyadicPaths.tiltRatio z (2^i)
    let eps : ℕ → ℕ := fun i => (m/2^i)%2
    let G := literalSuffix (LiteralDyadicPaths.tiltRatio z) tail (m/2^h) (2^(h+1))
    G (encode h eps a g h) *
      (∏ i ∈ range (h+1), r i ^ encode h eps a g i) =
      G (accum eps a g h) * residueWeight h r eps a * incrementWeight h r g := by
  intro r eps G
  rw [last_encoded h eps a g ha, encoded_weight]
  ring

end

#print axioms encoded_literal_weight
#print axioms encoded_capacity_iff
#print axioms capacity_iff
#print axioms revMean_mono
#print axioms literal_suffix_removal

end Swarm.BBFM7.ReverseCarryCut
