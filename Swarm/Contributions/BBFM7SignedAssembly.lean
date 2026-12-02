import Swarm.Contributions.BBFM7SignedCross
import Swarm.Contributions.BBFM7SignedCrossCharge

open Finset BinaryResearch
open Swarm.BBFM7.SignedCross

namespace Swarm.BBFM7.SignedAssembly

lemma defect_swap (p : ℤ) (g : ℤ → ℤ) (i j : ℤ) :
    defect p g j i = -defect p g i j := by
  unfold defect
  ring

lemma defect_reflect (p D : ℤ) (g : ℤ → ℤ)
    (hs : ∀ z, g (D-z) = -g z) (i j : ℤ) :
    defect p g (D-1-j) (D-1-i) = defect p g i j := by
  unfold defect
  rw [show D-1-j+1=D-j by ring,show D-1-i+1=D-i by ring,
    show D-1-j=D-(j+1) by ring,show D-1-i=D-(i+1) by ring,
    hs j,hs i,hs (j+1),hs (i+1)]
  ring

/-- All signed nonlocal defects of the relevant bounded distance are
nonnegative under a single anti-diagonal condition, unsigned nonlocal PC,
and the finite-tail ratio bounds. Both reflection parities are included. -/
theorem signed_nonlocal (p N D : ℤ) (f g : ℤ → ℤ)
    (hp : 1 ≤ p) (hN : p+1 ≤ 2*N) (hD : D=2*N+1 ∨ D=2*N+2)
    (hn : ∀ z, 0 ≤ f z)
    (hpos : ∀ z, 0 ≤ z → z ≤ N → 0 < f z)
    (hleft : ∀ z, z ≤ N → g z=f z)
    (hs : ∀ z, g (D-z) = -g z)
    (hcross : ∀ i j, i ≤ j → f i*f (j+1) ≤ f (i+1)*f j)
    (hunsigned : ∀ i j, i ≤ j → 0 ≤ defect p f i j)
    (htail : ∀ t, 0 ≤ t → t ≤ N → (N-t)*f t ≤ (p+N-t)*f (t+1))
    (hanti : ∀ i j, 0 ≤ i → i ≤ N → 0 ≤ j → j ≤ N → i+j=D-1-(p+1)/2 → f (i+1)*f (j+1) ≤ f i*f j)
    (i j : ℤ) (hij : i ≤ j) (hgap : 2*(j-i) ≤ p+1) :
    0 ≤ defect p g i j := by
  have hDlo : 2*N+1 ≤ D := by rcases hD with h | h <;> omega
  have hDhi : D ≤ 2*N+2 := by rcases hD with h | h <;> omega
  have hr (z : ℤ) (hz : D-N ≤ z) : g z= -f (D-z) := by
    have h := hs (D-z)
    rw [show D-(D-z)=z by ring,hleft (D-z) (by omega)] at h
    exact h
  have hll (a b : ℤ) (hab : a ≤ b) (hb : b < N) :
      0 ≤ defect p g a b := by
    unfold defect
    rw [hleft a (by omega),hleft (a+1) (by omega),
      hleft b (by omega),hleft (b+1) (by omega)]
    exact hunsigned a b hab
  have hbridge (a b : ℤ) (ha : N ≤ a) (ha' : a < D-N)
      (hb : D-N ≤ b) (hab : a ≤ b) (hgap' : 2*(b-a) ≤ p+1) :
      0 ≤ defect p g a b := by
    have ht0 : 0 ≤ D-1-b := by omega
    have htN : D-1-b ≤ N := by omega
    have htb := htail (D-1-b) ht0 htN
    rw [show D-1-b+1=D-b by ring] at htb
    have hdist : 0 ≤ b-a := by omega
    have hdistp : b-a ≤ p := by omega
    rcases hD with h | h
    · have haN : a=N := by omega
      have hga : g a=f N := by rw [haN,hleft _ (by omega)]
      have hga1 : g (a+1)= -f N := by
        rw [hr _ (by omega),show D-(a+1)=N by omega]
      rw [show N-(D-1-b)=b-a by omega,
        show p+N-(D-1-b)=p+(b-a) by omega] at htb
      have hpay := Swarm.BBFM7.SignedCrossCharge.central_bridge_nonneg p (b-a)
        (f (D-1-b)) (f (D-b)) (f N) hp hdist (hn _) (hn _) (hn _) htb
      unfold defect
      rw [hga,hga1,hr b hb,hr (b+1) (by omega),
        show D-(b+1)=D-1-b by ring]
      nlinarith only [hpay]
    · have hzero : g (N+1)=0 := by
        have hz := hs (N+1)
        rw [show D-(N+1)=N+1 by omega] at hz
        omega
      by_cases haN : a=N
      · have hga : g a=f N := by rw [haN,hleft _ (by omega)]
        have hga1 : g (a+1)=0 := by rwa [haN]
        have hpay := mul_nonneg (hn N)
          (add_nonneg (mul_nonneg (show 0 ≤ p-(b-a) by omega) (hn (D-1-b)))
            (mul_nonneg hdist (hn (D-b))))
        unfold defect
        rw [hga,hga1,hr b hb,hr (b+1) (by omega),
          show D-(b+1)=D-1-b by ring]
        nlinarith only [hpay]
      · have haN' : a=N+1 := by omega
        have hga : g a=0 := by rwa [haN']
        have hga1 : g (a+1)= -f N := by
          rw [hr _ (by omega),show D-(a+1)=N by omega]
        rw [show N-(D-1-b)=b-a by omega,
          show p+N-(D-1-b)=p+(b-a) by omega] at htb
        have hpay := mul_nonneg (hn N)
          (sub_nonneg.mpr htb)
        unfold defect
        rw [hga,hga1,hr b hb,hr (b+1) (by omega),
          show D-(b+1)=D-1-b by ring]
        nlinarith only [hpay]
  by_cases hJ : j < N
  · exact hll i j hij hJ
  by_cases hI : D-N ≤ i
  · rw [← defect_reflect p D g hs i j]
    exact hll _ _ (by omega) (by omega)
  by_cases hL : i < N
  · by_cases hR : D-N ≤ j
    · have hi0 : 0 ≤ i := by omega
      have ht0 : 0 ≤ D-1-j := by omega
      have htN : D-1-j ≤ N := by omega
      have hH : N ≤ D-1-(p+1)/2 := by omega
      have hsum : D-1-(p+1)/2 ≤ i+(D-1-j) := by omega
      have hprod := antidiagonal_extend f N (D-1-(p+1)/2) hH hn hpos hcross hanti
        i (D-1-j) hi0 (by omega) ht0 htN hsum
      exact defect_cross_of_product p D i j f g hp hij hgap hn
        (hleft i (by omega)) (hleft (i+1) (by omega)) (hr j hR)
        (by simpa only [show D-(j+1)=D-1-j by ring] using hr (j+1) (by omega))
        (by simpa only [show D-1-j+1=D-j by ring] using hprod)
    · rw [← defect_reflect p D g hs i j]
      exact hbridge _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hR : D-N ≤ j
    · exact hbridge i j (by omega) (by omega) hR hij hgap
    · by_cases he : i=j
      · subst j
        unfold defect
        ring_nf
        exact le_refl _
      · have hDe : D=2*N+2 := by omega
        have hiN : i=N := by omega
        have hjN : j=N+1 := by omega
        have hzero : g (N+1)=0 := by
          have hz := hs (N+1)
          rw [show D-(N+1)=N+1 by omega] at hz
          omega
        have hneg : g (N+2)= -f N := by
          rw [hr _ (by omega),show D-(N+2)=N by omega]
        rw [hiN,hjN]
        unfold defect
        rw [hleft N (by omega),hzero,show N+1+1=N+2 by ring,hneg]
        have hpay := mul_nonneg (show 0 ≤ p-1 by omega) (sq_nonneg (f N))
        nlinarith only [hpay]

/-- The signed nonlocal theorem is exactly sufficient for the binomial
wedge identity: only pairs with a strictly positive ordered minor require
a distance bound. -/
theorem signed_weighted_nonneg (s : Finset ℤ) (p N D : ℤ)
    (f g : ℤ → ℤ) (W : ℤ → ℤ → ℤ)
    (hp : 1 ≤ p) (hN : p+1 ≤ 2*N) (hD : D=2*N+1 ∨ D=2*N+2)
    (hn : ∀ z, 0 ≤ f z)
    (hpos : ∀ z, 0 ≤ z → z ≤ N → 0 < f z)
    (hleft : ∀ z, z ≤ N → g z=f z)
    (hs : ∀ z, g (D-z) = -g z)
    (hcross : ∀ i j, i ≤ j → f i*f (j+1) ≤ f (i+1)*f j)
    (hunsigned : ∀ i j, i ≤ j → 0 ≤ defect p f i j)
    (htail : ∀ t, 0 ≤ t → t ≤ N → (N-t)*f t ≤ (p+N-t)*f (t+1))
    (hanti : ∀ i j, 0 ≤ i → i ≤ N → 0 ≤ j → j ≤ N → i+j=D-1-(p+1)/2 → f (i+1)*f (j+1) ≤ f i*f j)
    (hw : ∀ i j, i ≤ j → 0 ≤ W i j)
    (hws : ∀ i j, W j i= -W i j)
    (hwgap : ∀ i j, i ≤ j → 0 < W i j → 2*(j-i) ≤ p+1) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, W i j*defect p g i j := by
  have hordered (i j : ℤ) (hij : i ≤ j) : 0 ≤ W i j*defect p g i j := by
    by_cases h : 0 < W i j
    · exact mul_nonneg h.le (signed_nonlocal p N D f g hp hN hD hn hpos hleft
        hs hcross hunsigned htail hanti i j hij (hwgap i j hij h))
    · have hz : W i j=0 := by have := hw i j hij; omega
      rw [hz,zero_mul]
  apply sum_nonneg
  intro i hi
  apply sum_nonneg
  intro j hj
  by_cases hij : i ≤ j
  · exact hordered i j hij
  · rw [hws j i,defect_swap p g j i,neg_mul_neg]
    exact hordered j i (by omega)

/-- The ordinary unsigned local PC assumption supplies the tail premise
via the backward ratio recursion. -/
theorem integer_tail (p : ℤ) (N : ℕ) (f : ℤ → ℤ)
    (hp : 1 ≤ p) (hpos : ∀ t, 0 ≤ t → t ≤ N → 0 < f t)
    (hz : f ((N:ℤ)+1)=0)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (t : ℤ) (ht0 : 0 ≤ t) (htN : t ≤ N) :
    ((N:ℤ)-t)*f t ≤ (p+(N:ℤ)-t)*f (t+1) := by
  have h := Swarm.BBFM7.SignedCrossCharge.tail_ratio p N (fun i => f (i:ℤ)) hp
    (fun i hi => hpos _ (by omega) (by omega))
    (by simpa using hz)
    (by
      intro i hi
      have hh := hpc ((i:ℤ)+1)
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show (i:ℤ)+1-1=i by ring,
        show (i:ℤ)+1+1=(i:ℤ)+2 by ring] using hh)
    t.toNat (by omega)
  have ht : (t.toNat:ℤ)=t := by omega
  rw [show ((N-t.toNat:ℕ):ℤ)=(N:ℤ)-t by omega,Nat.cast_add,Nat.cast_one,ht] at h
  convert h using 1
  ring

end Swarm.BBFM7.SignedAssembly
