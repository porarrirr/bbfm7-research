import Swarm.Contributions.BBFM7CentralChordTop
import BBFM.Binary.Results

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.CentralChord
noncomputable section
set_option maxHeartbeats 0

lemma firstDifference_sum (I : Finset ℕ) (P : ℕ → ℤ[X]) (z : ℤ) :
    firstDifference (∑ i ∈ I, P i) z=∑ i ∈ I, firstDifference (P i) z := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [firstDifference,intCoeff]
  | @insert a I ha ih =>
    simp only [sum_insert ha,firstDifference_add,ih]

/-- Induction over the actual binary numerator. The sum-index width of the
strict chord is the largest power of two not exceeding the source index.
In contrast to a curvature band, this invariant doubles exactly under
dyadic smoothing, so the interval does not shrink at the next scale. -/
theorem source_strict_dyadic (m r : ℕ) (hr : 4 ≤ r)
    (hlo : 2^r ≤ m) (hhi : m < 2^(r+1)) :
    StrictCentral (numB (2*m)) (center (2*m)) (2^(r+1)) ((2:ℤ)^(2*m)) := by
  induction m using Nat.strong_induction_on generalizing r with
  | h m ih =>
    by_cases hsmall : m ≤ 48
    · have hr5 : r ≤ 5 := by
        by_contra h
        have hp : (2:ℕ)^6 ≤ 2^r := pow_le_pow_right₀ (by decide) (by omega)
        norm_num at hp
        omega
      interval_cases r
      · norm_num at hlo hhi ⊢
        exact strict_base32 m (by omega) (by omega)
      · norm_num at hlo hhi ⊢
        exact strict_base64 m (by omega) (by omega)
    · have hr5 : 5 ≤ r := by
        by_contra h
        have he : r=4 := by omega
        rw [he] at hhi
        norm_num at hhi
        omega
      let H : ℕ := 2^r
      have hHlo : 32 ≤ H := by
        exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hr5
      have hHm : H ≤ m := hlo
      have hmax : m < 2*H := by
        simpa [H,pow_succ,Nat.mul_comm] using hhi
      have hrprev : r-1+1=r := by omega
      have hH : H=2*2^(r-1) := by
        calc
          H=2^(r-1+1) := by rw [hrprev]
          _=2*2^(r-1) := by rw [pow_succ]; ring
      have hwidth : 2^(r+1)=2*H := by simp [H,pow_succ,Nat.mul_comm]
      rw [hwidth]
      have smaller (j : ℕ) (hjlo : H ≤ j) (hjhi : j ≤ m) :
          StrictCentral (numB j) (center j) H ((2:ℤ)^(2*(j/2))) := by
        have hlow : 2^(r-1) ≤ j/2 := by omega
        have hhigh : j/2 < 2^(r-1+1) := by rw [hrprev]; omega
        have hh := ih (j/2) (by omega) (r-1) (by omega) hlow hhigh
        rw [hrprev,← numB_even_part j,← center_even_part j] at hh
        exact hh
      intro i k hik hk hlo'
      have hhi' : i+k ≤ 2*(center (2*m):ℤ)+1 := by omega
      let a := H-1
      have haH : a+1=H := by dsimp [a]; omega
      have ham : a < m := by omega
      have hdiv : 2^r ∣ a+1 := by rw [haH]
      have hv := (padicValNat_dvd_iff_le_of_ne_one (p:=2) (n:=r)
        (by decide) (by omega : a+1≠0)).mp hdiv
      have hq : H ≤ jumpLength a := by
        unfold jumpLength H
        exact pow_le_pow_right₀ (by decide) (by omega)
      have hpre := prefix_chord_margin m a a (2*H) (by omega)
        (mem_Ico.mpr ⟨le_rfl,ham⟩) (by omega) i k (by omega) hlo' hhi'
      have htop := top_block_strict m H (by omega) (by omega) (smaller m hHm le_rfl)
        i k hik hk (by omega)
      have hmid : 0 ≤ firstDifference (∑ j ∈ Ico H m, sourceBlock m j) i-
          firstDifference (∑ j ∈ Ico H m, sourceBlock m j) k := by
        rw [firstDifference_sum,firstDifference_sum,← sum_sub_distrib]
        apply sum_nonneg
        intro j hj
        have hj' := mem_Ico.mp hj
        have hs := smaller j hj'.1 (by omega)
        have hC := strict_to_chord _ _ _ _ (numB_shape j (by omega)) (by positivity) hs
        have hu := upper_block_chord m j H (by omega) (by omega) hC
          i k (by omega) (by omega) hhi'
        omega
      have he : numB (2*m)=prefixNumerator m a+
          (∑ j ∈ Ico H m, sourceBlock m j)+sourceBlock m m := by
        have hp : (∑ j ∈ range H, sourceBlock m j)=prefixNumerator m a := by
          rw [← haH]
          exact sourceBlock_prefix m a (by omega)
        rw [numB_unrolled,sum_range_succ,
          ← sum_range_add_sum_Ico (sourceBlock m) hHm,hp]
      rw [he]
      simp only [firstDifference_add]
      have hA := (amplitude_bounds (2*m)).2
      linarith only [hpre,htop,hmid,hA]

/-- Linear-width central Turan region, valid independently of the size of
the most recent carry jump. This does not cover the unrestricted middle. -/
theorem linear_band_lc (n r k : ℕ) (hr : 4 ≤ r)
    (hlo : 2^r ≤ n/2) (hhi : n/2 < 2^(r+1)) (hk : 1 ≤ k)
    (hkc : k ≤ center n) (hband : center n ≤ k+2^r) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1) ≤ (numB n).coeff k^2 := by
  have h := source_strict_dyadic (n/2) r hr hlo hhi
  rw [← numB_even_part n,← center_even_part n] at h
  have hn2 : 2 ≤ n := by
    have hp : (2:ℕ)^4 ≤ 2^r := pow_le_pow_right₀ (by decide) hr
    norm_num at hp
    omega
  have hC := strict_to_chord _ _ _ _ (numB_shape n hn2) (by positivity) h
  have hw : 2^(r+1)=2*2^r := by rw [pow_succ]; ring
  have ht := chord_turan (numB n) _ _ (k:ℤ) hC (by rw [hw]; omega) (by omega)
    (intCoeff_nonneg _ (numB_nonneg n) _) (intCoeff_nonneg _ (numB_nonneg n) _)
  rwa [show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,
    show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega,intCoeff_nat,intCoeff_nat,intCoeff_nat] at ht

end
end Swarm.BBFM7.CentralChord
