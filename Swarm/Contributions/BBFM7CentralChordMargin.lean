import Swarm.Contributions.BBFM7CentralChord

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.CentralChord

lemma shift_chord (P : ℤ[X]) (a : ℕ) (lo hi : ℤ)
    (h : Chord (firstDifference P) lo hi) :
    Chord (firstDifference (X^a*P)) (lo+2*a) (hi+2*a) := by
  intro i j hij hlo hhi
  have hh := h (i-a) (j-a) (by omega) (by omega) (by omega)
  unfold firstDifference at hh ⊢
  simp only [intCoeff_X_pow_mul]
  rw [show i-1-a=i-a-1 by ring, show j-1-a=j-a-1 by ring]
  exact hh

lemma scale_chord (P : ℤ[X]) (a lo hi : ℤ) (ha : 0 ≤ a)
    (h : Chord (firstDifference P) lo hi) :
    Chord (firstDifference (C a*P)) lo hi := by
  have he (z : ℤ) : intCoeff (C a*P) z=a*intCoeff P z := by
    unfold intCoeff
    split_ifs <;> simp
  intro i j hij hlo hhi
  have hh := h i j hij hlo hhi
  unfold firstDifference at hh ⊢
  simp only [he, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hh ha

lemma binomial_chord (P : ℤ[X]) (lo hi : ℤ)
    (h : Chord (firstDifference P) lo hi) (r : ℕ) :
    Chord (firstDifference ((1+X)^r*P)) (lo+r) (hi+r) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    have hu : (uniform 2 : ℤ[X])=1+X := by
      norm_num [uniform,Finset.sum_range_succ]
    have hh := uniform_chord _ _ _ ih 1
    rw [hu] at hh
    simpa only [pow_succ',mul_assoc,Nat.cast_succ,add_assoc,Nat.cast_zero,zero_add] using hh

private lemma three_two :
    (1+X : ℤ[X])^2*uniform 3=uniform 5+C (2:ℤ)*X*uniform 3+X^2 := by
  norm_num [uniform,Finset.sum_range_succ]
  ring

private lemma three_four :
    (1+X : ℤ[X])^4*uniform 3 =
      C (6:ℤ)*X^2*uniform 3+uniform 7+C (4:ℤ)*X*uniform 5+C (3:ℤ)*X^3 := by
  norm_num [uniform,Finset.sum_range_succ]
  ring

/-- A deliberately conservative weight of the centered three-point layer.
The residual retains the entire chord interval. -/
noncomputable def threeRemainder (s : ℕ) (P : ℤ[X]) : ℤ[X] :=
  (1+X)^(4*s+2)*P-C ((6:ℤ)^s)*X^(2*s)*uniform 3*P

lemma threeRemainder_zero (P : ℤ[X]) :
    threeRemainder 0 P=X*P := by
  norm_num [threeRemainder,uniform,Finset.sum_range_succ]
  ring

lemma threeRemainder_step (s : ℕ) (P : ℤ[X]) :
    threeRemainder (s+1) P =
      (1+X)^4*threeRemainder s P+
      C ((6:ℤ)^s)*X^(2*s)*
        (uniform 7*P+C (4:ℤ)*(X^1*(uniform 5*P))+C (3:ℤ)*(X^3*P)) := by
  unfold threeRemainder
  rw [show 4*(s+1)+2=4+(4*s+2) by omega,
      pow_add (1+X : ℤ[X]) 4 (4*s+2),
      show 2*(s+1)=2*s+2 by omega, pow_add (X : ℤ[X]) (2*s) 2,
      pow_succ (6:ℤ) s, map_mul]
  linear_combination (C ((6:ℤ)^s)*X^(2*s)*P)*three_four

theorem threeRemainder_chord (P : ℤ[X]) (lo hi : ℤ)
    (h : Chord (firstDifference P) lo hi) (s : ℕ) :
    Chord (firstDifference (threeRemainder s P)) (lo+(4*s+2:ℕ)) (hi+(4*s+2:ℕ)) := by
  induction s with
  | zero =>
    rw [threeRemainder_zero]
    simpa using shift_chord P 1 lo hi h
  | succ s ih =>
    rw [threeRemainder_step]
    have h0 := binomial_chord _ _ _ ih 4
    have h7 := uniform_chord _ _ _ h 6
    have h5 := scale_chord _ 4 _ _ (by norm_num) (shift_chord _ 1 _ _ (uniform_chord _ _ _ h 4))
    have h1 := scale_chord _ 3 _ _ (by norm_num) (shift_chord _ 3 _ _ h)
    have h5' : Chord (firstDifference (C (4:ℤ)*(X^1*(uniform 5*P)))) (lo+6) (hi+6) := by
      convert h5 using 1 <;> omega
    have h1' : Chord (firstDifference (C (3:ℤ)*(X^3*P))) (lo+6) (hi+6) := by
      convert h1 using 1 <;> omega
    have h7' : Chord (firstDifference (uniform 7*P)) (lo+6) (hi+6) := by
      simpa using h7
    have hs := chord_add _ _ _ _ (chord_add _ _ _ _ h7' h5') h1'
    have ht := scale_chord _ ((6:ℤ)^s) _ _ (by positivity)
      (shift_chord _ (2*s) _ _ hs)
    have he : C ((6:ℤ)^s)*X^(2*s)*
          (uniform 7*P+C (4:ℤ)*(X^1*(uniform 5*P))+C (3:ℤ)*(X^3*P)) =
        C ((6:ℤ)^s)*(X^(2*s)*
          (uniform 7*P+C (4:ℤ)*(X^1*(uniform 5*P))+C (3:ℤ)*(X^3*P))) := by ring
    rw [he]
    have h0' : Chord (firstDifference ((1+X)^4*threeRemainder s P))
        (lo+(4*(s+1)+2:ℕ)) (hi+(4*(s+1)+2:ℕ)) := by
      convert h0 using 1 <;> push_cast <;> omega
    apply chord_add _ _ _ _ h0'
    convert ht using 1 <;> push_cast <;> omega

/-- The remaining parity uses a single additional pair of Bernoulli factors. -/
noncomputable def threeRemainderEven (s : ℕ) (P : ℤ[X]) : ℤ[X] :=
  (1+X)^(4*s+4)*P-C (2*(6:ℤ)^s)*X^(2*s+1)*uniform 3*P

lemma threeRemainderEven_eq (s : ℕ) (P : ℤ[X]) :
    threeRemainderEven s P =
      (1+X)^2*threeRemainder s P+
      C ((6:ℤ)^s)*(X^(2*s)*(uniform 5*P+X^2*P)) := by
  unfold threeRemainderEven threeRemainder
  rw [show 4*s+4=2+(4*s+2) by omega,pow_add (1+X : ℤ[X]) 2 (4*s+2),
      pow_succ (X : ℤ[X]) (2*s),map_mul]
  linear_combination (C ((6:ℤ)^s)*X^(2*s)*P)*three_two

theorem threeRemainderEven_chord (P : ℤ[X]) (lo hi : ℤ)
    (h : Chord (firstDifference P) lo hi) (s : ℕ) :
    Chord (firstDifference (threeRemainderEven s P)) (lo+(4*s+4:ℕ)) (hi+(4*s+4:ℕ)) := by
  rw [threeRemainderEven_eq]
  have h0 := binomial_chord _ _ _ (threeRemainder_chord P lo hi h s) 2
  have h5 := uniform_chord _ _ _ h 4
  have h1 := shift_chord P 2 _ _ h
  have h5' : Chord (firstDifference (uniform 5*P)) (lo+4) (hi+4) := by simpa using h5
  have h1' : Chord (firstDifference (X^2*P)) (lo+4) (hi+4) := by
    convert h1 using 1 <;> omega
  have hs := chord_add _ _ _ _ h5' h1'
  have ht := scale_chord _ ((6:ℤ)^s) _ _ (by positivity) (shift_chord _ (2*s) _ _ hs)
  have h0' : Chord (firstDifference ((1+X)^2*threeRemainder s P))
      (lo+(4*s+4:ℕ)) (hi+(4*s+4:ℕ)) := by
    convert h0 using 1 <;> push_cast <;> omega
  apply chord_add _ _ _ _ h0'
  convert ht using 1 <;> push_cast <;> omega

lemma margin_weight (s : ℕ) (hs : 10 ≤ s) :
    40*(4:ℤ)^s ≤ (6:ℤ)^s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    rw [pow_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℤ) ≤ 4)
    have hn : 0 ≤ (6:ℤ)^s := by positivity
    omega

end Swarm.BBFM7.CentralChord
