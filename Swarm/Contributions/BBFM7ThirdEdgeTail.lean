import BBFM.Binary.SourceEdge

open Finset BinaryResearch
namespace Swarm.BBFM7.ThirdEdgeTail

def F (m j : ℤ) : ℤ :=
  8*j^3 - 6*(m+1)*j^2 + (12*m+10)*j - 6*m*(m+1)

def G (m q : ℤ) : ℤ :=
  2*q^3 - 4*q^2 + 5*q*m + 6*q - m^2 - 2*m

def T (m q : ℤ) : ℤ := (m+1-q) * G m q

def U (m h : ℤ) : ℤ :=
  -96*h^5 + (60*m+420)*h^4 - (300*m+720)*h^3 +
    (90*m^2+525*m+570)*h^2 - (15*m^3+135*m^2+315*m+174)*h

lemma tail_difference (m q : ℤ) : T m q - T m (q+1) = F m q := by
  unfold T G F
  ring

lemma anti_difference (m h : ℤ) : U m (h+1) - U m h = 15*T m (2*h) := by
  unfold U T G
  ring

lemma total_identity (m : ℤ) (h : ℕ) :
    15 * (∑ r ∈ range h, T m (2*(r:ℤ))) = U m h := by
  induction h with
  | zero => simp [U]
  | succ h ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    linarith [anti_difference m h]

lemma total_nonneg (m : ℕ) (hm : 4 ≤ m) :
    0 ≤ ∑ r ∈ range (m/2+1), T m (2*(r:ℤ)) := by
  have hi := total_identity (m:ℤ) (m/2+1)
  rcases Nat.even_or_odd' m with ⟨h, hh | hh⟩
  · have hh2 : 2 ≤ h := by omega
    have hd : m/2 = h := by omega
    rw [hd, hh] at hi ⊢
    push_cast at hi ⊢
    have hu : U (2*(h:ℤ)) ((h:ℤ)+1) =
        6*(h:ℤ)*((h:ℤ)-1)*((h:ℤ)+1)*(4*(h:ℤ)^2+10*(h:ℤ)+9) := by
      unfold U
      ring
    rw [hu] at hi
    have h1 : (0:ℤ) ≤ (h:ℤ)-1 := by omega
    have hn : 0 ≤ 6*(h:ℤ)*((h:ℤ)-1)*((h:ℤ)+1)*(4*(h:ℤ)^2+10*(h:ℤ)+9) := by positivity
    linarith
  · have hh2 : 2 ≤ h := by omega
    have hd : m/2 = h := by omega
    rw [hd, hh] at hi ⊢
    push_cast at hi ⊢
    have hu : U (2*(h:ℤ)+1) ((h:ℤ)+1) =
        3*((h:ℤ)+1)*((h:ℤ)+2)*(8*((h:ℤ)-2)^3+64*((h:ℤ)-2)^2+146*((h:ℤ)-2)+85) := by
      unfold U
      ring
    rw [hu] at hi
    have h2 : (0:ℤ) ≤ (h:ℤ)-2 := by omega
    have hn : 0 ≤ 3*((h:ℤ)+1)*((h:ℤ)+2)*(8*((h:ℤ)-2)^3+64*((h:ℤ)-2)^2+146*((h:ℤ)-2)+85) := by positivity
    linarith

lemma core_mono (m : ℕ) : Monotone (fun r : ℕ => G m (2*(r:ℤ))) := by
  apply monotone_nat_of_le_succ
  intro r
  push_cast
  unfold G
  nlinarith [sq_nonneg (r:ℤ), Nat.cast_nonneg (R := ℤ) r, Nat.cast_nonneg (R := ℤ) m]

lemma weighted_nonneg_of_cut (L c : ℕ) (f w : ℕ → ℤ)
    (hw0 : ∀ r, 0 ≤ w r) (hw : Monotone w)
    (hf : 0 ≤ ∑ r ∈ range L, f r)
    (hneg : ∀ r ∈ range L, r < c → f r ≤ 0)
    (hpos : ∀ r ∈ range L, c ≤ r → 0 ≤ f r) :
    0 ≤ ∑ r ∈ range L, f r * w r := by
  calc
    0 ≤ (∑ r ∈ range L, f r) * w c := mul_nonneg hf (hw0 c)
    _ = ∑ r ∈ range L, f r * w c := by rw [sum_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro r hr
      by_cases h : r < c
      · exact mul_le_mul_of_nonpos_left (hw (Nat.le_of_lt h)) (hneg r hr h)
      · exact mul_le_mul_of_nonneg_left (hw (by omega)) (hpos r hr (by omega))

theorem weighted_tail_nonneg (m : ℕ) (hm : 4 ≤ m) :
    0 ≤ ∑ r ∈ range (m/2+1), T m (2*(r:ℤ)) * b r := by
  have hfactor : ∀ r ∈ range (m/2+1), (0:ℤ) ≤ (m:ℤ)+1-2*(r:ℤ) := by
    intro r hr
    have hh := mem_range.mp hr
    omega
  by_cases hex : ∃ r : ℕ, 0 ≤ G m (2*(r:ℤ))
  · let c := Nat.find hex
    have hc : 0 ≤ G m (2*(c:ℤ)) := Nat.find_spec hex
    apply weighted_nonneg_of_cut (m/2+1) c _ b b_nonneg b_mono (total_nonneg m hm)
    · intro r hr hrc
      have hn : ¬ 0 ≤ G m (2*(r:ℤ)) := Nat.find_min hex hrc
      exact mul_nonpos_of_nonneg_of_nonpos (hfactor r hr) (by omega)
    · intro r hr hcr
      exact mul_nonneg (hfactor r hr) (hc.trans (core_mono m hcr))
  · apply weighted_nonneg_of_cut (m/2+1) (m/2+1) _ b b_nonneg b_mono (total_nonneg m hm)
    · intro r hr _
      have hn : ¬ 0 ≤ G m (2*(r:ℤ)) := fun h => hex ⟨r,h⟩
      exact mul_nonpos_of_nonneg_of_nonpos (hfactor r hr) (by omega)
    · intro r hr hh
      exact False.elim ((not_le_of_gt (mem_range.mp hr)) hh)


/-- Discrete summation by parts using the exact even and odd partition steps. -/
lemma partition_summation_by_parts (f : ℕ → ℤ) (L : ℕ) :
    (∑ j ∈ range (L+1), (f j - f (j+1))*b j) + f (L+1)*b L =
      ∑ r ∈ range (L/2+1), f (2*r)*b r := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    rcases Nat.even_or_odd' L with ⟨r, hr | hr⟩
    · have hh : (L+1)/2 = L/2 := by omega
      have hb : b (L+1) = b L := by rw [hr, b_odd]
      rw [hh, hb]
      nlinarith [ih]
    · have hh : (L+1)/2 = L/2+1 := by omega
      have hb : b (L+1) = b L + b (L/2+1) := by
        rw [hr, b_odd, show 2*r+1+1 = 2*r+2 by omega, b_even,
          show (2*r+1)/2+1 = r+1 by omega]
      have hidx : L+1 = 2*(L/2+1) := by omega
      rw [hh, sum_range_succ, ← hidx, hb]
      nlinarith [ih]

theorem weighted_cubic_nonneg (m : ℕ) (hm : 4 ≤ m) :
    0 ≤ ∑ j ∈ range (m+1), F m j * b j := by
  have h := partition_summation_by_parts (fun j => T m j) m
  dsimp at h
  push_cast at h
  simp only [tail_difference] at h
  have hz : T (m:ℤ) ((m:ℤ)+1) = 0 := by simp [T]
  rw [hz, zero_mul, add_zero] at h
  rw [h]
  exact weighted_tail_nonneg m hm

end Swarm.BBFM7.ThirdEdgeTail
