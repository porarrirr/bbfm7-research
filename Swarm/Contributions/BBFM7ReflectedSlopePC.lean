import Swarm.Contributions.BBFM7ShrinkingSlopePC
import BBFM.Binary.LogConcavity.PowerConcavityReflection

open Finset Polynomial BinaryResearch BinaryShape

namespace Swarm.BBFM7.ReflectedSlope

lemma pc_decrease_left (p a A b c : ℤ) (hp : 1≤p)
    (hb : 0≤b) (hc : 0≤c) (ha : a≤A)
    (h : PowerConcaveAt p A b c) : PowerConcaveAt p a b c := by
  have hcoef : 0≤b+(p-1)*c := add_nonneg hb (mul_nonneg (by omega) hc)
  have hd := mul_nonneg (sub_nonneg.mpr ha) hcoef
  unfold PowerConcaveAt at *
  nlinarith only [h,hd]

lemma pc_decrease_right (p a b c C : ℤ) (hp : 1≤p)
    (ha : 0≤a) (hb : 0≤b) (hc : c≤C)
    (h : PowerConcaveAt p a b C) : PowerConcaveAt p a b c := by
  have hcoef : 0≤b+(p-1)*a := add_nonneg hb (mul_nonneg (by omega) ha)
  have hd := mul_nonneg (sub_nonneg.mpr hc) hcoef
  unfold PowerConcaveAt at *
  nlinarith only [h,hd]

lemma pc_concave (p a b c : ℤ) (hp : 1≤p)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+c≤2*b) :
    PowerConcaveAt p a b c := by
  apply BinaryRealification.real_pc_to_integer
  exact BinaryUniformPower.pc_of_nonnegative_concave _ _ _ _
    (by exact_mod_cast hp) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast h)

lemma slide_left_identity (f : ℤ → ℤ) (x : ℤ) (n : ℕ) :
    segment f x n+f (x+n)=f x+segment f (x+1) n := by
  rw [← segment_right,segment_left]

lemma slide_right_identity (f : ℤ → ℤ) (x : ℤ) (n : ℕ) :
    segment f (x+1) n+f (x+n+1)=f (x+1)+segment f (x+2) n := by
  have h := slide_left_identity f (x+1) n
  simpa only [show x+1+(n:ℤ)=x+n+1 by ring,show x+1+1=x+2 by ring] using h

/-- Convex translating window with increasing right endpoint. The case of
a zero left endpoint uses the finite reverse-prefix budget; otherwise the
existing strictly increasing potential theorem applies. -/
theorem sliding_pc_right (p : ℤ) (f : ℤ → ℤ)
    (hp : 1≤p) (hn : ∀ z, 0≤f z) (hc : Cross f)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (x : ℤ) (n : ℕ)
    (hr : f (x+n)<f (x+n+1))
    (hconv : f (x+1)-f x<f (x+n+1)-f (x+n)) :
    PowerConcaveAt (p+1) (segment f x n) (segment f (x+1) n)
      (segment f (x+2) n) := by
  let A := segment f x n
  let B := segment f (x+1) n
  let C := segment f (x+2) n
  have hAB : A+f (x+n)=f x+B := slide_left_identity f x n
  have hBC : B+f (x+n+1)=f (x+1)+C := slide_right_identity f x n
  change PowerConcaveAt (p+1) A B C
  by_cases hzero : f (x+1)=0
  · have hcross := hc x (x+n) (by omega)
    rw [hzero,zero_mul] at hcross
    have hpos : 0<f (x+n+1) := lt_of_le_of_lt (hn _) hr
    have haz : f x=0 := by
      have h : f x*f (x+n+1)≤0*f (x+n+1) := by simpa using hcross
      exact le_antisymm (le_of_mul_le_mul_right h hpos) (hn _)
    let xr : ℤ := -(x+(n:ℤ)+1)
    have hdec : (fun z : ℤ => f (-z)) (xr+1)<(fun z : ℤ => f (-z)) xr := by
      dsimp [xr]
      rw [show -(-(x+(n:ℤ)+1)+1)=x+n by ring,neg_neg]
      exact hr
    have hbud := descending_budget p (fun z : ℤ => f (-z)) hp
      (fun z => hn _) (cross_reverse f hc) (pc_reverse_sequence p f hpc) xr n hdec
    have he : xr+1=-(x+1)-(n:ℤ)+1 := by dsimp [xr]; ring
    rw [he,reversed_segment] at hbud
    have he1 : -xr=x+n+1 := by dsimp [xr]; ring
    simp only [he1,show -(-(x+1)-(n:ℤ)+1)=x+n by ring] at hbud
    have hA : A=B-f (x+n) := by omega
    have hC : C=B+f (x+n+1) := by omega
    rw [hA,hC]
    unfold PowerConcaveAt
    dsimp only [B]
    nlinarith only [hbud]
  · have hbpos : 0<f (x+1) := lt_of_le_of_ne (hn _) (Ne.symm hzero)
    have hfirst : f x<f (x+1) := by
      by_contra! hbad
      have hcross := hc x (x+n) (by omega)
      have h₁ := mul_pos hbpos (sub_pos.mpr hr)
      have h₂ := mul_nonneg (sub_nonneg.mpr hbad) (hn (x+n+1))
      nlinarith only [hcross,h₁,h₂]
    have hinc : ∀ i : ℕ, i≤n → f (x+i)<f (x+i+1) := by
      intro i
      induction i with
      | zero =>
        intro _
        simpa using hfirst
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hpos : 0<f (x+(i+1:ℕ)) := by
          rw [Nat.cast_add,Nat.cast_one]
          have hh := hn (x+i)
          have he : x+((i:ℤ)+1)=x+i+1 := by ring
          rw [he]
          omega
        have hh := hc (x+(i+1:ℕ)) (x+n) (by omega)
        change f (x+(i+1:ℕ))*f (x+n+1)≤
          f (x+(i+1:ℕ)+1)*f (x+n) at hh
        by_contra! hbad
        have h₁ := mul_pos hpos (sub_pos.mpr hr)
        have h₂ := mul_nonneg (sub_nonneg.mpr hbad) (hn (x+n))
        nlinarith only [hh,h₁,h₂]
    let F : ℕ → ℝ := fun i => (f (x+i):ℝ)
    have hFinc : ∀ i≤n, F i<F (i+1) := by
      intro i hi
      dsimp only [F]
      rw [Nat.cast_add,Nat.cast_one,show x+((i:ℤ)+1)=x+i+1 by ring]
      exact_mod_cast hinc i hi
    have hFpc : ∀ i<n, BinaryPowerConcavity.PC (p:ℝ) (F i) (F (i+1)) (F (i+2)) := by
      intro i hi
      dsimp only [F]
      apply (BinaryRealification.powerConcaveAt_iff_real p _ _ _).mp
      have h := hpc (x+((i+1:ℕ):ℤ))
      rw [show x+((i+1:ℕ):ℤ)-1=x+i by omega,
        show x+((i+1:ℕ):ℤ)+1=x+((i+2:ℕ):ℤ) by omega] at h
      exact h
    have hFconv : F 1-F 0<F (n+1)-F n := by
      dsimp only [F]
      simp only [Nat.cast_one,Nat.cast_zero,add_zero,Nat.cast_add,
        show x+((n:ℤ)+1)=x+n+1 by ring]
      exact_mod_cast hconv
    have h := BinaryUniformPower.increasing_window_powerConcave (p:ℝ) F n
      (by exact_mod_cast hp) (fun i hi => by
        dsimp only [F]
        exact_mod_cast hn (x+((i+1:ℕ):ℤ)))
      hFinc hFpc hFconv
    dsimp only at h
    have hW : (∑ i ∈ range n, F (i+1))=(B:ℝ) := by
      dsimp only [B,segment,F]
      rw [Int.cast_sum]
      apply sum_congr rfl
      intro i hi
      rw [Nat.cast_add,Nat.cast_one,show x+((i:ℤ)+1)=x+1+i by ring]
    have hA : (B:ℝ)-F n+F 0=(A:ℝ) := by
      simp only [F,Nat.cast_zero,add_zero]
      exact_mod_cast (show B-f (x+n)+f x=A by omega)
    have hC : (B:ℝ)+F (n+1)-F 1=(C:ℝ) := by
      simp only [F,Nat.cast_add,Nat.cast_one,show x+((n:ℤ)+1)=x+n+1 by ring]
      exact_mod_cast (show B+f (x+n+1)-f (x+1)=C by omega)
    rw [hW,hA,hC] at h
    apply BinaryRealification.real_pc_to_integer
    simpa only [Int.cast_add,Int.cast_one] using h

/-- Ordinary uniform windows of a nonnegative PC sequence cost one unit of
PC even without symmetry or global unimodality. -/
theorem sliding_pc (p : ℤ) (f : ℤ → ℤ)
    (hp : 1≤p) (hn : ∀ z, 0≤f z) (hc : Cross f)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (x : ℤ) (n : ℕ) :
    PowerConcaveAt (p+1) (segment f x n) (segment f (x+1) n)
      (segment f (x+2) n) := by
  by_cases hconc : segment f x n+segment f (x+2) n≤2*segment f (x+1) n
  · exact pc_concave _ _ _ _ (by omega) (segment_nonneg f hn _ _)
      (segment_nonneg f hn _ _) (segment_nonneg f hn _ _) hconc
  · have hAB := slide_left_identity f x n
    have hBC := slide_right_identity f x n
    have hconv : f (x+1)-f x<f (x+n+1)-f (x+n) := by omega
    by_cases hr : f (x+n)<f (x+n+1)
    · exact sliding_pc_right p f hp hn hc hpc x n hr hconv
    · let xr : ℤ := -x-(n:ℤ)-1
      have hrr : (fun z : ℤ => f (-z)) (xr+n)<
          (fun z : ℤ => f (-z)) (xr+n+1) := by
        dsimp [xr]
        rw [show -(-x-(n:ℤ)-1+n)=x+1 by ring,
          show -(-x-(n:ℤ)-1+n+1)=x by ring]
        omega
      have hcv : (fun z : ℤ => f (-z)) (xr+1)-(fun z : ℤ => f (-z)) xr <
          (fun z : ℤ => f (-z)) (xr+n+1)-(fun z : ℤ => f (-z)) (xr+n) := by
        dsimp [xr]
        rw [show -(-x-(n:ℤ)-1+1)=x+n by ring,
          show -(-x-(n:ℤ)-1)=x+n+1 by ring,
          show -(-x-(n:ℤ)-1+n+1)=x by ring,
          show -(-x-(n:ℤ)-1+n)=x+1 by ring]
        omega
      have h := sliding_pc_right p (fun z : ℤ => f (-z)) hp (fun z => hn _)
        (cross_reverse f hc) (pc_reverse_sequence p f hpc) xr n hrr hcv
      have h₀ : xr=-(x+2)-(n:ℤ)+1 := by dsimp [xr]; ring
      have h₁ : xr+1=-(x+1)-(n:ℤ)+1 := by dsimp [xr]; ring
      have h₂ : xr+2=-x-(n:ℤ)+1 := by dsimp [xr]; ring
      have he₀ : segment (fun z => f (-z)) xr n=segment f (x+2) n := by
        rw [h₀,reversed_segment]
      have he₁ : segment (fun z => f (-z)) (xr+1) n=segment f (x+1) n := by
        rw [h₁,reversed_segment]
      have he₂ : segment (fun z => f (-z)) (xr+2) n=segment f x n := by
        rw [h₂,reversed_segment]
      rw [he₀,he₁,he₂] at h
      exact (powerConcaveAt_reverse _ _ _ _).mp h

lemma pc_width_one (p : ℤ) (f : ℤ → ℤ) (hp : 1≤p)
    (hn : ∀ z, 0≤f z)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (x : ℤ) :
    PowerConcaveAt (p+1) (segment f x 3) (segment f (x+1) 1) 0 := by
  have hs : segment f x 3=f x+f (x+1)+f (x+2) := by
    rw [show (3:ℕ)=2+1 by decide,segment_right f x 2,
      segment_right f x 1,segment_right f x 0,segment_zero]
    norm_num
  have hm : segment f (x+1) 1=f (x+1) := by
    rw [segment_right f (x+1) 0,segment_zero]
    simp
  have h := hpc (x+1)
  rw [show x+1-1=x by ring,show x+1+1=x+2 by ring] at h
  have hprod := mul_nonneg (mul_nonneg (show 0≤p-1 by omega) (hn x)) (hn (x+2))
  rw [hs,hm]
  unfold PowerConcaveAt at *
  nlinarith only [h,hprod]

/-- Full quantitative reflected-window closure, including both transition
points and the zero-extension first/last-ratio constraints. -/
theorem folded_pc (p : ℤ) (f : ℤ → ℤ)
    (hp : 1≤p) (hn : ∀ z, 0≤f z) (hc : Cross f)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (D : ℤ) (L : ℕ) (k : ℤ) :
    PowerConcaveAt (p+1) (folded f D L (k-1)) (folded f D L k)
      (folded f D L (k+1)) := by
  let x : ℤ := k-L
  have hx0 : k-1-L+1=x := by dsimp [x]; ring
  have hx1 : k-L+1=x+1 := rfl
  have hx2 : k+1-L+1=x+2 := by dsimp [x]; ring
  unfold folded
  rw [hx0,hx1,hx2]
  by_cases hlo : 2*k<D
  · rw [width_full D L (k-1) (by omega),width_full D L k hlo]
    have hnxt : width D L (k+1)≤L := Nat.min_le_left _ _
    exact pc_decrease_right _ _ _ _ _ (by omega) (segment_nonneg f hn _ _)
      (segment_nonneg f hn _ _) (segment_mono f hn _ _ _ hnxt)
      (sliding_pc p f hp hn hc hpc x L)
  · let w := (D+(L:ℤ)-1-2*k).toNat
    have hm : width D L k=w := width_shrink D L k (by omega)
    have hr : width D L (k+1)=w-2 := by
      rw [width_shrink D L (k+1) (by omega)]
      dsimp [w]
      omega
    have hl : width D L (k-1)≤w+2 := by
      have h := Nat.min_le_right L (D+(L:ℤ)-1-2*(k-1)).toNat
      change width D L (k-1)≤_ at h
      dsimp [w]
      omega
    rw [hm,hr]
    by_cases hzero : w=0
    · rw [hzero,show (0:ℕ)-2=0 by decide,segment_zero,segment_zero]
      simp [PowerConcaveAt]
    · by_cases hone : w=1
      · have hlen : width D L (k-1)≤3 := by omega
        rw [hone,show (1:ℕ)-2=0 by decide,segment_zero]
        exact pc_decrease_left _ _ _ _ _ (by omega) (segment_nonneg f hn _ _)
          (by norm_num) (segment_mono f hn _ _ _ hlen) (pc_width_one p f hp hn hpc x)
      · let t := w-2
        have hw : w=t+2 := by dsimp [t]; omega
        have hlen : width D L (k-1)≤t+4 := by omega
        rw [hw,show t+2-2=t by omega]
        exact pc_decrease_left _ _ _ _ _ (by omega) (segment_nonneg f hn _ _)
          (segment_nonneg f hn _ _) (segment_mono f hn _ _ _ hlen)
          (shrinking_pc p f hp hn hc hpc x t)

theorem uniform_lowerSlope_pc (P : ℤ[X]) (d L : ℕ) (hL : 1≤L)
    (hP : HasShape P d) (p : ℤ) (hp : 1≤p)
    (hc : Cross (lowerSlope P d))
    (hpc : ∀ z, PowerConcaveAt p (lowerSlope P d (z-1))
      (lowerSlope P d z) (lowerSlope P d (z+1))) (k : ℤ) :
    PowerConcaveAt (p+1) (lowerSlope (uniform L*P) (d+L-1) (k-1))
      (lowerSlope (uniform L*P) (d+L-1) k)
      (lowerSlope (uniform L*P) (d+L-1) (k+1)) := by
  rw [uniform_lowerSlope_eq_folded P d L hL hP,
    uniform_lowerSlope_eq_folded P d L hL hP,
    uniform_lowerSlope_eq_folded P d L hL hP]
  exact folded_pc p _ hp (lowerSlope_nonneg P d hP) hc hpc _ _ _

/-- Quantitative version of the source geometric slope reduction. -/
theorem geometric_slope_pc_below (m : ℕ) (hm : 49≤m) (p : ℤ) (hp : 1≤p)
    (hc : Cross (lowerSlope (residual (2*m)) (2*center (2*m)-1)))
    (hpc : ∀ z, PowerConcaveAt p
      (lowerSlope (residual (2*m)) (2*center (2*m)-1) (z-1))
      (lowerSlope (residual (2*m)) (2*center (2*m)-1) z)
      (lowerSlope (residual (2*m)) (2*center (2*m)-1) (z+1)))
    (k : ℤ) (hk : k+1<center (2*m)) :
    PowerConcaveAt (p+1) (firstDifference (jump m*numB (2*m)) (k-1))
      (firstDifference (jump m*numB (2*m)) k)
      (firstDifference (jump m*numB (2*m)) (k+1)) := by
  have hshape := (strong_even m (by omega)).residualShape
  have hq := jumpLength_two_le m
  have hcenter := center_window (2*m) (by omega)
  have h := uniform_lowerSlope_pc (residual (2*m)) (2*center (2*m)-1)
    (2*jumpLength m) (by omega) hshape p hp hc hpc k
  unfold lowerSlope at h
  rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)] at h
  rw [geometric_slope_below m (k-1) (by omega),
    geometric_slope_below m k (by omega),geometric_slope_below m (k+1) hk]
  exact h

end Swarm.BBFM7.ReflectedSlope
