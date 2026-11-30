import BBFM.Binary.LCLocalization
import BBFM.Binary.SignInterval

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.CentralChord

/-- Compare two slopes whenever their midpoint belongs to a fixed interval.
Unlike adjacent curvature, the entire midpoint interval survives convolution
with a uniform kernel, irrespective of its length. -/
def Chord (f : ℤ → ℤ) (lo hi : ℤ) : Prop :=
  ∀ i j : ℤ, i ≤ j → lo ≤ i+j → i+j ≤ hi → f j ≤ f i

def window (f : ℤ → ℤ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | L+1, z => window f L z + f (z-L)

lemma window_head (f : ℤ → ℤ) (L : ℕ) (z : ℤ) :
    window f (L+1) z = f z + window f L (z-1) := by
  induction L with
  | zero => simp [window]
  | succ L ih =>
    change window f (L+1) z+f (z-(L+1 : ℕ)) =
      f z+(window f L (z-1)+f (z-1-L))
    rw [ih,show z-(L+1 : ℕ)=z-1-L by omega]
    ring

lemma window_chord (f : ℤ → ℤ) (lo hi : ℤ) (h : Chord f lo hi) (L : ℕ) :
    Chord (window f (L+1)) (lo+L) (hi+L) := by
  induction L with
  | zero =>
    intro i j hij hlo hhi
    simpa [window] using h i j hij (by omega) (by omega)
  | succ L ih =>
    intro i j hij hlo hhi
    by_cases he : i=j
    · simp [he]
    have h1 := h (i-(L+1 : ℕ)) j (by omega) (by omega) (by omega)
    have h2 := ih i (j-1) (by omega) (by omega) (by omega)
    rw [window_head f (L+1) j]
    change f j + window f (L+1) (j-1) ≤ 
      window f (L+1) i + f (i-(L+1 : ℕ))
    omega

/-- Quantitative version: removing the two exterior terms leaves a chord
comparison on a shorter window with exactly the same input midpoint. -/
lemma window_margin (f : ℤ → ℤ) (lo hi : ℤ) (h : Chord f lo hi)
    (L : ℕ) (i j : ℤ) (hij : i<j)
    (hlo : lo+(L+1 : ℕ) ≤ i+j) (hhi : i+j ≤ hi+(L+1 : ℕ)) :
    f (i-(L+1 : ℕ))-f j ≤ 
      window f (L+2) i-window f (L+2) j := by
  have h2 := window_chord f lo hi h L i (j-1) (by omega) (by omega) (by omega)
  rw [window_head f (L+1) j]
  change _ ≤ window f (L+1) i+f (i-(L+1 : ℕ)) -
      (f j+window f (L+1) (j-1))
  omega

lemma duplicate_chord (f : ℤ → ℤ) (lo hi : ℤ) (h : Chord f lo hi) :
    Chord (fun z => f (z/2)) (2*lo+1) (2*hi+1) := by
  intro i j hij hlo hhi
  exact h (i/2) (j/2) (by omega) (by omega) (by omega)

lemma window_firstDifference (P : ℤ[X]) (L : ℕ) (z : ℤ) :
    window (firstDifference P) L z = intCoeff P z-intCoeff P (z-L) := by
  induction L with
  | zero => simp [window]
  | succ L ih =>
    simp only [window, ih, firstDifference, Nat.cast_succ]
    rw [show z-(↑L+1 : ℤ)=z-↑L-1 by ring]
    ring

lemma uniform_chord (P : ℤ[X]) (lo hi : ℤ)
    (h : Chord (firstDifference P) lo hi) (L : ℕ) :
    Chord (firstDifference (uniform (L+1)*P)) (lo+L) (hi+L) := by
  intro i j hij hlo hhi
  have hh := window_chord _ _ _ h L i j hij hlo hhi
  rw [window_firstDifference, window_firstDifference] at hh
  simpa only [uniform_difference] using hh

lemma dyadic_twice_firstDifference (P : ℤ[X]) (z : ℤ) :
    firstDifference ((1+X)^2*P.comp (X^2)) z = firstDifference P (z/2) := by
  rw [show (1+X : ℤ[X])^2*P.comp (X^2) =
    (1+X)*((1+X)*P.comp (X^2)) by ring]
  unfold firstDifference
  rw [intCoeff_one_add_X_mul ((1+X)*P.comp (X^2)) z,
    intCoeff_one_add_X_mul ((1+X)*P.comp (X^2)) (z-1)]
  simp only [intCoeff_duplicate, duplicateSequence]
  rw [show (z-1-1)/2=z/2-1 by omega]
  ring

/-- The midpoint interval doubles in width, with no loss at either end. -/
lemma dyadic_twice_chord (P : ℤ[X]) (lo hi : ℤ)
    (h : Chord (firstDifference P) lo hi) :
    Chord (firstDifference ((1+X)^2*P.comp (X^2))) (2*lo+1) (2*hi+1) := by
  intro i j hij hlo hhi
  simp only [dyadic_twice_firstDifference]
  exact duplicate_chord _ _ _ h i j hij hlo hhi

lemma lower_mono_interval (P : ℤ[X]) (d : ℕ) (h : HasShape P d)
    (i : ℤ) (L : ℕ) (hL : 2*(i+L) ≤ (d : ℤ)) :
    intCoeff P i ≤ intCoeff P (i+L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hh := ih (by omega)
    have hn := intCoeff_mono P d h (i+L) (by omega)
    rw [show i+(↑(L+1):ℤ)=i+L+1 by omega]
    exact hh.trans hn

lemma shape_pair_left (P : ℤ[X]) (d : ℕ) (h : HasShape P d)
    (i j : ℤ) (hij : i ≤ j) (hs : i+j ≤ d) :
    intCoeff P i ≤ intCoeff P j := by
  by_cases hj : 2*j ≤ (d : ℤ)
  · have hh := lower_mono_interval P d h i (j-i).toNat (by omega)
    rwa [show i+↑(j-i).toNat=j by omega] at hh
  · have hh := lower_mono_interval P d h i ((d : ℤ)-j-i).toNat (by omega)
    rw [show i+↑((d : ℤ)-j-i).toNat=(d : ℤ)-j by omega,
      intCoeff_reflection P d h.support h.symm j] at hh
    exact hh

lemma shape_pair_right (P : ℤ[X]) (d : ℕ) (h : HasShape P d)
    (i j : ℤ) (hij : i ≤ j) (hs : (d : ℤ) ≤ i+j) :
    intCoeff P j ≤ intCoeff P i := by
  have hh := shape_pair_left P d h ((d : ℤ)-j) ((d : ℤ)-i) (by omega) (by omega)
  simpa only [intCoeff_reflection P d h.support h.symm] using hh

/-- A single long ordinary uniform convolution creates a chord interval of
width L from mere symmetry and unimodality. -/
lemma uniform_seed (P : ℤ[X]) (d L : ℕ) (h : HasShape P d) :
    Chord (firstDifference (uniform L*P)) d ((d : ℤ)+2*L) := by
  intro i j hij hlo hhi
  have h1 := shape_pair_right P d h i j hij hlo
  have h2 := shape_pair_left P d h (i-L) (j-L) (by omega) (by omega)
  rw [uniform_difference, uniform_difference]
  omega

lemma firstDifference_add (P Q : ℤ[X]) (z : ℤ) :
    firstDifference (P+Q) z = firstDifference P z+firstDifference Q z := by
  have h (t : ℤ) : intCoeff (P+Q) t=intCoeff P t+intCoeff Q t := by
    unfold intCoeff
    split_ifs <;> simp [coeff_add]
  unfold firstDifference
  rw [h,h]
  ring

lemma chord_add (P Q : ℤ[X]) (lo hi : ℤ)
    (hP : Chord (firstDifference P) lo hi)
    (hQ : Chord (firstDifference Q) lo hi) :
    Chord (firstDifference (P+Q)) lo hi := by
  intro i j hij hlo hhi
  simp only [firstDifference_add]
  exact add_le_add (hP i j hij hlo hhi) (hQ i j hij hlo hhi)

lemma chord_curvature (P : ℤ[X]) (lo hi z : ℤ)
    (h : Chord (firstDifference P) lo hi)
    (hlo : lo ≤ 2*z+1) (hhi : 2*z+1 ≤ hi) : 0 ≤ curvature P z := by
  have hh := h z (z+1) (by omega) (by omega) (by omega)
  unfold firstDifference at hh
  rw [show z+1-1=z by ring] at hh
  unfold curvature
  omega

theorem chord_turan (P : ℤ[X]) (lo hi z : ℤ)
    (h : Chord (firstDifference P) lo hi)
    (hlo : lo ≤ 2*z+1) (hhi : 2*z+1 ≤ hi)
    (ha : 0 ≤ intCoeff P (z-1)) (hb : 0 ≤ intCoeff P (z+1)) :
    intCoeff P (z-1)*intCoeff P (z+1) ≤ intCoeff P z^2 := by
  apply concavity_implies_turan _ _ _ ha hb
  have hh := chord_curvature P lo hi z h hlo hhi
  unfold curvature at hh
  omega

end Swarm.BBFM7.CentralChord
