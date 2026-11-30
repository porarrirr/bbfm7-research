import BBFM.Binary.Results
import BBFM.Binary.PowerConcavity
import BBFM.Binary.GeometricLC

open Polynomial BinaryShape BinaryResearch
namespace Swarm.BBFM7.SlopePC

/-- The first difference of a zero-extended sequence. -/
def diff (f : ℤ → ℤ) (k : ℤ) : ℤ := f k-f (k-1)

/-- Prefix summation raises the quantitative parameter by one at the boundary. -/
theorem prefix_pc_boundary (p a b : ℤ)
    (h : PowerConcaveAt p 0 a b) : PowerConcaveAt (p+1) 0 a (a+b) := by
  unfold PowerConcaveAt at h ⊢
  nlinarith only [h]

/-- One exact induction step for prefix summation. This does not assume
symmetry or monotonicity of the differences. -/
theorem prefix_pc_step (p A x y z : ℤ) (hp : 1≤p) (hA : 0≤A)
    (hx : 0≤x) (hy : 0<y)
    (hD : PowerConcaveAt p x y z)
    (hprev : PowerConcaveAt (p+1) (A-x) A (A+y)) :
    PowerConcaveAt (p+1) A (A+y) (A+y+z) := by
  have hL : 0<y+(p-1)*x :=
    add_pos_of_pos_of_nonneg hy (mul_nonneg (by omega) hx)
  have hD' : (y+(p-1)*x)*(z-y)≤p*y*(y-x) := by
    unfold PowerConcaveAt at hD
    nlinarith only [hD]
  have hprev' : (p+1)*A*(y-x)≤p*x*y := by
    unfold PowerConcaveAt at hprev
    nlinarith only [hprev]
  have h1 := mul_le_mul_of_nonneg_left hD'
    (show 0≤(p+1)*A by positivity)
  have h2 := mul_le_mul_of_nonneg_left hprev'
    (show 0≤p*y by positivity)
  have h3 := mul_le_mul_of_nonneg_left hD' hy.le
  have hout : ((p+1)*A*(z-y))*(y+(p-1)*x)≤
      ((p+1)*y^2-y*z)*(y+(p-1)*x) := by
    nlinarith only [h1,h2,h3]
  have h := le_of_mul_le_mul_right hout hL
  unfold PowerConcaveAt
  nlinarith only [h]

theorem prefix_pc_local (p : ℤ) (f : ℤ → ℤ) (k : ℤ)
    (hp : 1≤p) (hA : 0≤f (k-1)) (hx : 0≤diff f (k-1))
    (hy : 0<diff f k)
    (hD : PowerConcaveAt p (diff f (k-1)) (diff f k) (diff f (k+1)))
    (hprev : PowerConcaveAt (p+1) (f (k-2)) (f (k-1)) (f k)) :
    PowerConcaveAt (p+1) (f (k-1)) (f k) (f (k+1)) := by
  have e0 : f (k-1)-diff f (k-1)=f (k-2) := by
    unfold diff
    rw [show k-1-1=k-2 by ring]
    ring
  have e1 : f (k-1)+diff f k=f k := by unfold diff; ring
  have e2 : f (k-1)+diff f k+diff f (k+1)=f (k+1) := by
    rw [e1]
    unfold diff
    rw [show k+1-1=k by ring]
    ring
  have hprev' : PowerConcaveAt (p+1)
      (f (k-1)-diff f (k-1)) (f (k-1)) (f (k-1)+diff f k) := by
    rw [e0,e1]
    exact hprev
  have h := prefix_pc_step p (f (k-1)) (diff f (k-1)) (diff f k)
    (diff f (k+1)) hp hA hx hy hD hprev'
  rwa [e2,e1] at h

/-- A finite lower prefix of a positive PC difference sequence is PC with
one additional unit in the parameter, without an assumption on its tail. -/
theorem prefix_pc_lower (p : ℤ) (f : ℤ → ℤ) (N : ℕ)
    (hp : 1≤p) (hneg : ∀ z, z<0 → f z=0)
    (hfn : ∀ k : ℕ, k≤N → 0≤f k)
    (hdpos : ∀ k : ℕ, k≤N → 0<diff f k)
    (hd : ∀ k : ℕ, k<N →
      PowerConcaveAt p (diff f ((k : ℤ)-1)) (diff f k) (diff f ((k : ℤ)+1))) :
    ∀ k : ℕ, k<N →
      PowerConcaveAt (p+1) (f ((k : ℤ)-1)) (f k) (f ((k : ℤ)+1)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hn1 := hneg (-1) (by norm_num)
    have hn2 := hneg (-2) (by norm_num)
    have h := hd 0 hk
    norm_num [diff,hn1,hn2] at h ⊢
    unfold PowerConcaveAt at h ⊢
    nlinarith only [h]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have he1 : ((k+1 : ℕ) : ℤ)-1=k := by omega
    have he2 : ((k+1 : ℕ) : ℤ)-2=(k : ℤ)-1 := by omega
    have he3 : ((k+1 : ℕ) : ℤ)=(k : ℤ)+1 := by omega
    apply prefix_pc_local p f ((k+1 : ℕ) : ℤ) hp
    · rw [he1]
      exact hfn k (by omega)
    · rw [he1]
      exact (hdpos k (by omega)).le
    · exact hdpos (k+1) (by omega)
    · exact hd (k+1) hk
    · rw [he1,he2,he3]
      exact hprev

/-- A new sufficient invariant, stronger than source PC on the lower half.
The source first differences, rather than the source coefficients, carry it. -/
def LowerSlopePC (n : ℕ) : Prop :=
  (∀ k : ℕ, k≤center n → 0<diff (intCoeff (numB n)) k) ∧
  (∀ k : ℕ, k<center n →
    PowerConcaveAt ((n : ℤ)-2)
      (diff (intCoeff (numB n)) ((k : ℤ)-1))
      (diff (intCoeff (numB n)) k)
      (diff (intCoeff (numB n)) ((k : ℤ)+1)))

theorem lower_source_pc_of_slope_pc (n : ℕ) (hn : 6≤n)
    (h : LowerSlopePC n) (k : ℕ) (hk : k<center n) :
    PowerConcaveAt ((n : ℤ)-1)
      (intCoeff (numB n) ((k : ℤ)-1))
      (intCoeff (numB n) k)
      (intCoeff (numB n) ((k : ℤ)+1)) := by
  have h' := prefix_pc_lower ((n : ℤ)-2) (intCoeff (numB n)) (center n)
    (by omega) (fun z hz => by simp [intCoeff,show ¬ 0≤z by omega])
    (fun j _ => intCoeff_nonneg _ (numB_nonneg n) j) h.1 h.2 k hk
  rw [show (n : ℤ)-2+1=(n : ℤ)-1 by ring] at h'
  exact h'

theorem source_lc_of_slope_pc (n : ℕ) (hn : 6≤n) (h : LowerSlopePC n) :
    CoeffLogConcave (numB n) := by
  apply logconcave_of_symmetric_lower _ (center n) (numB_support n) (numB_symmetry n)
  intro k hk0 hk
  by_cases he : k=center n
  · have hc : 1≤center n := by omega
    have hs := (numB_shape n (by omega)).mono (k-1) (by omega)
    rw [Nat.sub_add_cancel hk0] at hs
    have hr := numB_symmetry n (k-1) (by omega)
    rw [show 2*center n-(k-1)=k+1 by omega] at hr
    have hn1 := numB_nonneg n (k-1)
    have hn2 := numB_nonneg n k
    rw [← hr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs)
      (show 0≤(numB n).coeff k+(numB n).coeff (k-1) by omega)]
  · have hp := lower_source_pc_of_slope_pc n hn h k (by omega)
    rw [show (k : ℤ)-1=((k-1 : ℕ) : ℤ) by omega,
      show (k : ℤ)+1=((k+1 : ℕ) : ℤ) by omega,
      intCoeff_nat,intCoeff_nat,intCoeff_nat] at hp
    exact powerConcaveAt_logconcave _ _ _ _ (by omega)
      (numB_nonneg n _) (numB_coeff_pos n (by omega) k (by omega))
      (numB_nonneg n _) hp

open BinaryCertificate in
lemma small6 : CoeffLogConcave (numB 6) := by
  apply logconcave_of_symmetric_lower _ (center 6) (numB_support 6) (numB_symmetry 6)
  intro k hk0 hk
  have hc : center 6=5 := by decide +kernel
  rw [hc] at hk
  rw [← Bases.numerator006]
  interval_cases k <;> simp only [listPoly_coeff] <;> decide +kernel

open BinaryCertificate in
lemma small8 : CoeffLogConcave (numB 8) := by
  apply logconcave_of_symmetric_lower _ (center 8) (numB_support 8) (numB_symmetry 8)
  intro k hk0 hk
  have hc : center 8=12 := by decide +kernel
  rw [hc] at hk
  rw [← Bases.numerator008]
  interval_cases k <;> simp only [listPoly_coeff] <;> decide +kernel

open BinaryCertificate in
lemma small10 : CoeffLogConcave (numB 10) := by
  apply logconcave_of_symmetric_lower _ (center 10) (numB_support 10) (numB_symmetry 10)
  intro k hk0 hk
  have hc : center 10=13 := by decide +kernel
  rw [hc] at hk
  rw [← Bases.numerator010]
  interval_cases k <;> simp only [listPoly_coeff] <;> decide +kernel

/-- An alternative exact reduction of the original conjecture to an
all-large-even-index slope invariant. The three small even cases are finite. -/
theorem revised_of_slope_pc
    (h : ∀ m : ℕ, 6≤m → LowerSlopePC (2*m)) : BBFM.RevisedConjecture7 := by
  intro n hn
  rw [numB_even_part n]
  let m := n/2
  have hm : 3≤m := by dsimp [m]; omega
  change CoeffLogConcave (numB (2*m))
  by_cases hm6 : 6≤m
  · exact source_lc_of_slope_pc _ (by omega) (h m hm6)
  · have hs : m=3 ∨ m=4 ∨ m=5 := by omega
    rcases hs with h3 | h4 | h5
    · rw [h3]; exact small6
    · rw [h4]; exact small8
    · rw [h5]; exact small10

#print axioms prefix_pc_step
#print axioms prefix_pc_lower
#print axioms revised_of_slope_pc

end Swarm.BBFM7.SlopePC
