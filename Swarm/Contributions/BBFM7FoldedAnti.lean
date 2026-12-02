import BBFM.Binary.LogConcavity.BinomialRefinementMLR

open Finset BinaryRefinementMLR

namespace Swarm.BBFM7.FoldedAnti

noncomputable section

/-- Adjacent likelihood-ratio comparison propagates through a positive
overlap, without dividing by a possibly zero boundary coefficient. -/
theorem mlr_of_adjacent (f g : ℤ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hadj : ∀ i, f (i+1)*g i ≤ f i*g (i+1))
    (hbridge : ∀ i j, i ≤ j → 0 < g i → 0 < f j → ∀ t, i ≤ t → t ≤ j → 0 < g t)
    (i j : ℤ) (hij : i ≤ j) : f j*g i ≤ f i*g j := by
  by_cases h : 0 < f j*g i
  · have hfj : 0 < f j := by
      by_contra! hn
      exact (not_le_of_gt h) (mul_nonpos_of_nonpos_of_nonneg hn (hg i))
    have hgi : 0 < g i := by
      by_contra! hn
      exact (not_le_of_gt h) (mul_nonpos_of_nonneg_of_nonpos (hf j) hn)
    let n := (j-i).toNat
    have hnj : i+(n:ℤ)=j := by dsimp [n]; omega
    have aux : ∀ t : ℕ, i+(t:ℤ) ≤ j → f (i+t)*g i ≤ f i*g (i+t) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hstep := hadj (i+(t:ℤ))
        have hgt := hbridge i j hij hgi hfj (i+(t:ℤ)) (by omega) (by omega)
        have h1 := mul_le_mul_of_nonneg_right hstep (hg i)
        have h2 := mul_le_mul_of_nonneg_right hprev (hg (i+t+1))
        have h3 : g (i+t)*(f (i+t+1)*g i) ≤ g (i+t)*(f i*g (i+t+1)) := by nlinarith only [h1,h2]
        have h4 := le_of_mul_le_mul_left h3 hgt
        simpa only [Nat.cast_succ,show i+((t:ℤ)+1)=i+t+1 by ring] using h4
    simpa only [hnj] using aux n (by omega)
  · exact le_trans (le_of_not_gt h) (mul_nonneg (hf i) (hg j))

/-- The anti-diagonal product comparison is exactly likelihood-ratio
ordering against a reflection about S/2. -/
theorem anti_mlr (f g : ℤ → ℝ) (N S : ℤ) (hNS : N ≤ S)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfs : ∀ i, 0 < f i ↔ 0 ≤ i ∧ i ≤ N)
    (hgs : ∀ i, 0 < g i ↔ 0 ≤ i ∧ i ≤ N)
    (ha : ∀ i j, 0 ≤ i → i ≤ N → 0 ≤ j → j ≤ N → i+j=S-1 → f (i+1)*g (j+1) ≤ f i*g j)
    (i j : ℤ) (hij : i ≤ j) :
    f j*g (S-i) ≤ f i*g (S-j) := by
  apply mlr_of_adjacent f (fun t => g (S-t)) hf (fun t => hg _)
  · intro t
    by_cases h : 0 < f (t+1)*g (S-t)
    · have h1 : 0 < f (t+1) := by
        by_contra! hn
        exact (not_le_of_gt h) (mul_nonpos_of_nonpos_of_nonneg hn (hg _))
      have h2 : 0 < g (S-t) := by
        by_contra! hn
        exact (not_le_of_gt h) (mul_nonpos_of_nonneg_of_nonpos (hf _) hn)
      obtain ⟨hlo,hhi⟩ := (hfs _).mp h1
      obtain ⟨glo,ghi⟩ := (hgs _).mp h2
      have hh := ha t (S-t-1) (by omega) (by omega) (by omega) (by omega) (by ring)
      simpa only [show S-t-1+1=S-t by ring,
        show S-(t+1)=S-t-1 by ring] using hh
    · exact le_trans (le_of_not_gt h) (mul_nonneg (hf _) (hg _))
  · intro a b hab hga hfb t hat htb
    obtain ⟨ha,ha'⟩ := (hgs _).mp hga
    obtain ⟨hb,hb'⟩ := (hfs _).mp hfb
    exact (hgs _).mpr ⟨by omega,by omega⟩
  · exact hij

lemma intBinomial_reflect (r : ℕ) (t : ℤ) :
    intBinomial r ((r:ℤ)-t)=intBinomial r t := by
  by_cases ht : t < 0
  · have hz : r < ((r:ℤ)-t).toNat := by omega
    have htneg : ¬ 0 ≤ t := by omega
    have hrt : 0 ≤ (r:ℤ)-t := by omega
    rw [intBinomial, intBinomial, ite_eq_right htneg, ite_eq_left hrt,
      Nat.choose_eq_zero_of_lt hz]
    norm_num
  by_cases hr : (r:ℤ) < t
  · have hz : r < t.toNat := by omega
    have htpos : 0 ≤ t := by omega
    have hrtneg : ¬ 0 ≤ (r:ℤ)-t := by omega
    rw [intBinomial, intBinomial, ite_eq_left htpos, ite_eq_right hrtneg,
      Nat.choose_eq_zero_of_lt hz]
    norm_num
  have htn : t.toNat ≤ r := by omega
  have he : ((r:ℤ)-t).toNat=r-t.toNat := by omega
  simp only [intBinomial,ite_eq_left (show 0 ≤ (r:ℤ)-t by omega),
    ite_eq_left (show 0 ≤ t by omega),he,Nat.choose_symm htn]

def mask (d : ℤ) (r : ℕ) (k i : ℤ) : ℝ :=
  intBinomial r (k-d*i)

lemma mask_minor (d : ℤ) (r : ℕ) (k i j : ℤ) (hd : 0 ≤ d) (hij : i ≤ j) :
    mask d r k j*mask d r (k+1) i ≤ mask d r k i*mask d r (k+1) j := by
  have hle : k-d*j ≤ k-d*i := by nlinarith only [mul_le_mul_of_nonneg_left hij hd]
  have hh := intBinomial_adjacent_minor r (k-d*j) (k-d*i) hle
  unfold mask
  rw [show k+1-d*i=k-d*i+1 by ring,show k+1-d*j=k-d*j+1 by ring]
  simpa only [mul_comm] using hh

def smooth (s : Finset ℤ) (d : ℤ) (r : ℕ) (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  ∑ i ∈ s, mask d r k i*f i

lemma smooth_extend (N S d : ℤ) (r : ℕ) (f : ℤ → ℝ) (k : ℤ)
    (hNS : N ≤ S) (hfs : ∀ i, N < i → f i=0) :
    smooth (Icc 0 N) d r f k=smooth (Icc 0 S) d r f k := by
  unfold smooth
  apply sum_subset
  · intro i hi
    simp only [mem_Icc] at hi ⊢
    exact ⟨hi.1,hi.2.trans hNS⟩
  · intro i hi hni
    have h : N < i := by
      simp only [mem_Icc] at hi hni
      omega
    rw [hfs i h,mul_zero]

lemma smooth_reflect (S d : ℤ) (r : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    smooth (Icc 0 S) d r (fun i => f (S-i)) k =
      smooth (Icc 0 S) d r f (d*S+(r:ℤ)-k) := by
  classical
  unfold smooth
  refine Finset.sum_bij (fun i _ => S-i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  · intro a ha b hb h
    omega
  · intro b hb
    refine ⟨S-b,?_ ,by ring⟩
    simp only [mem_Icc] at hb ⊢
    omega
  · intro i hi
    unfold mask
    rw [show d*S+(r:ℤ)-k-d*(S-i)=(r:ℤ)-(k-d*i) by ring,
      intBinomial_reflect]

/-- Both self and mixed anti-diagonal inequalities pass through a common
binomial refinement. The new reflection parameter is d*S+r. -/
theorem anti_smooth (f g : ℤ → ℝ) (N S d : ℤ) (r : ℕ)
    (hNS : N ≤ S) (hd : 0 ≤ d)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfs : ∀ i, 0 < f i ↔ 0 ≤ i ∧ i ≤ N)
    (hgs : ∀ i, 0 < g i ↔ 0 ≤ i ∧ i ≤ N)
    (ha : ∀ i j, 0 ≤ i → i ≤ N → 0 ≤ j → j ≤ N → i+j=S-1 → f (i+1)*g (j+1) ≤ f i*g j)
    (k : ℤ) :
    smooth (Icc 0 N) d r f (k+1)*smooth (Icc 0 N) d r g (d*S+(r:ℤ)-k) ≤ smooth (Icc 0 N) d r f k*smooth (Icc 0 N) d r g (d*S+(r:ℤ)-k-1) := by
  have hzeroF : ∀ i, N < i → f i=0 := by
    intro i hi
    have hh : ¬ 0 < f i := fun h => (not_le_of_gt hi) ((hfs i).mp h).2
    exact le_antisymm (le_of_not_gt hh) (hf i)
  have hzeroG : ∀ i, N < i → g i=0 := by
    intro i hi
    have hh : ¬ 0 < g i := fun h => (not_le_of_gt hi) ((hgs i).mp h).2
    exact le_antisymm (le_of_not_gt hh) (hg i)
  have h := finite_mlr_transfer (Icc (0:ℤ) S) f (fun i => g (S-i))
    (mask d r k) (mask d r (k+1))
    (fun i _ j _ hij => anti_mlr f g N S hNS hf hg hfs hgs ha i j hij)
    (fun i _ j _ hij => mask_minor d r k i j hd hij)
  change smooth (Icc 0 S) d r f (k+1)*
      smooth (Icc 0 S) d r (fun i => g (S-i)) k ≤ smooth (Icc 0 S) d r f k*
      smooth (Icc 0 S) d r (fun i => g (S-i)) (k+1) at h
  rw [smooth_reflect,smooth_reflect,
    show d*S+(r:ℤ)-(k+1)=d*S+(r:ℤ)-k-1 by ring] at h
  rw [smooth_extend N S d r f (k+1) hNS hzeroF,
    smooth_extend N S d r f k hNS hzeroF,
    smooth_extend N S d r g _ hNS hzeroG,
    smooth_extend N S d r g _ hNS hzeroG]
  exact h

/-- Antisymmetric convolution clipped at its reflection centre. -/
def folded (T : ℤ) (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  if 2*k < T then u k-u (T-k) else 0

/-- Reflection subtraction decreases the forward ratio when the unsigned
sequence is ordered against its own reflection. The clipped endpoint is
included. -/
theorem folded_ratio (T : ℤ) (u : ℤ → ℝ)
    (hu : ∀ k, 0 ≤ u k) (hf : ∀ k, 0 ≤ folded T u k)
    (ha : ∀ k, u (k+1)*u (T-k) ≤ u k*u (T-k-1))
    (k : ℤ) : folded T u (k+1)*u k ≤ folded T u k*u (k+1) := by
  by_cases h : 2*(k+1) < T
  · have hk : 2*k < T := by omega
    simp only [folded,ite_eq_left h,ite_eq_left hk,
      show T-(k+1)=T-k-1 by ring]
    nlinarith only [ha k]
  · rw [folded,ite_eq_right h,zero_mul]
    exact mul_nonneg (hf k) (hu (k+1))

/-- Any mixed anti-diagonal product bound on unsigned sequences survives
reflection subtraction, as long as the lower folded coefficients are
nonnegative and each reflection decreases its own forward ratios. -/
theorem folded_mixed_product (T i j : ℤ) (u v : ℤ → ℝ)
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hf : ∀ k, 0 ≤ folded T u k) (hg : ∀ k, 0 ≤ folded T v k)
    (ha : ∀ k, u (k+1)*u (T-k) ≤ u k*u (T-k-1))
    (hb : ∀ k, v (k+1)*v (T-k) ≤ v k*v (T-k-1))
    (hi : 0 < u i) (hj : 0 < v j)
    (hm : u (i+1)*v (j+1) ≤ u i*v j) :
    folded T u (i+1)*folded T v (j+1) ≤ folded T u i*folded T v j := by
  have h1 := mul_le_mul (folded_ratio T u hu hf ha i) (folded_ratio T v hv hg hb j)
    (mul_nonneg (hg (j+1)) (hv j)) (mul_nonneg (hf i) (hu (i+1)))
  have h2 := mul_le_mul_of_nonneg_left hm (mul_nonneg (hf i) (hg j))
  have h3 : (folded T u (i+1)*folded T v (j+1))*(u i*v j) ≤ (folded T u i*folded T v j)*(u i*v j) := by
    nlinarith only [h1,h2]
  exact le_of_mul_le_mul_right h3 (mul_pos hi hj)

end
end Swarm.BBFM7.FoldedAnti
