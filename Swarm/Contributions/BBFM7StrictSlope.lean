import Swarm.Contributions.BBFM7SlopePC
import BBFM.Binary.GeometricShape

open Polynomial BinaryShape BinaryResearch
namespace Swarm.BBFM7.SlopePC

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unnecessarySeqFocus false

/-- Strict increase to the first of the middle coefficients, excluding
the equal middle pair of an odd-degree symmetric polynomial. -/
def StrictLower (P : ℤ[X]) (d : ℕ) : Prop :=
  ∀ k : ℕ, 2*(k+1)≤d → P.coeff k<P.coeff (k+1)

lemma bernoulli_difference_at (P : ℤ[X]) (k : ℕ) :
    ((1+X)*P).coeff (k+1)-((1+X)*P).coeff k =
      P.coeff (k+1)-intCoeff P ((k : ℤ)-1) := by
  have hc (j : ℕ) : ((1+X)*P).coeff j = P.coeff j+intCoeff P ((j : ℤ)-1) := by
    rw [← intCoeff_nat,intCoeff_one_add_X_mul,intCoeff_nat]
  rw [hc,hc,show ((k+1 : ℕ) : ℤ)-1=k by omega,intCoeff_nat]
  ring

theorem bernoulli_strict (P : ℤ[X]) (d : ℕ) (hshape : HasShape P d)
    (h0 : 0<P.coeff 0) (hstrict : StrictLower P d) :
    StrictLower ((1+X)*P) (d+1) := by
  intro k hk
  have hdiff := bernoulli_difference_at P k
  cases k with
  | zero =>
    have hp := BinaryLC.shape_positive P d hshape h0 1 (by omega)
    norm_num [intCoeff] at hdiff
    have hz : ((1+X)*P).coeff 0=P.coeff 0 := by rw [mul_coeff_zero]; norm_num
    rw [← hz] at hdiff
    rw [← sub_pos]
    change 0 < ((1+X)*P).coeff 1-((1+X)*P).coeff 0
    rw [hdiff]
    exact hp
  | succ k =>
    have h1 := hstrict k (by omega)
    have h2 := hshape.mono (k+1) (by omega)
    rw [show ((k+1 : ℕ) : ℤ)-1=k by omega,intCoeff_nat] at hdiff
    rw [← sub_pos,hdiff]
    linarith

theorem binomial_strict_mul (P : ℤ[X]) (d r : ℕ)
    (hshape : HasShape P d) (h0 : 0<P.coeff 0) (hstrict : StrictLower P d) :
    StrictLower (((1+X)^r)*P) (d+r) := by
  induction r with
  | zero => simpa using hstrict
  | succ r ih =>
    have hs := binomial_mul_shape P d r hshape
    have hz : 0<(((1+X)^r)*P).coeff 0 := by
      rw [mul_coeff_zero,coeff_one_add_X_pow]
      simpa using h0
    have h := bernoulli_strict _ _ hs hz ih
    simpa only [pow_succ',mul_assoc,Nat.add_assoc] using h

/-- Duplicating an even symmetric sequence and convolving once more
with (1+X) removes every duplication plateau on the lower half. -/
theorem squared_binomial_strict (P : ℤ[X]) (c : ℕ)
    (h0 : 0<P.coeff 0) (hstrict : StrictLower P (2*c)) :
    StrictLower (((1+X)^2)*P.comp (X^2)) (4*c+2) := by
  let Q : ℤ[X] := (1+X)*P.comp (X^2)
  have he : ((1+X)^2)*P.comp (X^2)=(1+X)*Q := by dsimp [Q]; ring
  rw [he]
  intro k hk
  have hdiff := bernoulli_difference_at Q k
  have hq (j : ℕ) : Q.coeff j=P.coeff (j/2) := duplicated_coeff P j
  rw [hq] at hdiff
  cases k with
  | zero =>
    norm_num [intCoeff] at hdiff
    have hz : ((1+X)*Q).coeff 0=Q.coeff 0 := by rw [mul_coeff_zero]; norm_num
    rw [← hz] at hdiff
    rw [← sub_pos]
    change 0 < ((1+X)*Q).coeff 1-((1+X)*Q).coeff 0
    rw [hdiff]
    exact h0
  | succ k =>
    rw [show ((k+1 : ℕ) : ℤ)-1=k by omega,intCoeff_nat,hq] at hdiff
    have hindex : (k+1+1)/2=k/2+1 := by omega
    rw [hindex] at hdiff
    have hh := hstrict (k/2) (by omega)
    rw [← sub_pos,hdiff]
    linarith

theorem binomial_comp_square_strict (P : ℤ[X]) (c r : ℕ)
    (hr : 2≤r) (hshape : HasShape P (2*c)) (h0 : 0<P.coeff 0)
    (hstrict : StrictLower P (2*c)) :
    StrictLower (((1+X)^r)*P.comp (X^2)) (4*c+r) := by
  let Q : ℤ[X] := (1+X)^2*P.comp (X^2)
  have hQshape : HasShape Q (4*c+2) := by
    have h := binomial_comp_square_shape P (2*c) 2 (by omega) hshape
    convert h using 1 <;> omega
  have hQ0 : 0<Q.coeff 0 := by
    dsimp [Q]
    rw [mul_coeff_zero,coeff_one_add_X_pow,comp_square_coeff]
    simpa using h0
  have hQstrict : StrictLower Q (4*c+2) := squared_binomial_strict P c h0 hstrict
  have h := binomial_strict_mul Q (4*c+2) (r-2) hQshape hQ0 hQstrict
  have he : ((1+X)^(r-2))*Q=((1+X)^r)*P.comp (X^2) := by
    dsimp [Q]
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hr]
  rw [he] at h
  convert h using 1 <;> omega

open BinaryCertificate in
lemma strict_of_list (n : ℕ) (p : List ℕ) (hp : listPoly p=numB n)
    (h : consecutiveBound (center n) 1 p=true) :
    StrictLower (numB n) (2*center n) := by
  intro k hk
  have hh := consecutiveBound_at (center n) 1 p h k (by omega)
  rw [← hp,listPoly_coeff,listPoly_coeff]
  exact_mod_cast (show p[k]?.getD 0 < p[k+1]?.getD 0 by omega)

open BinaryCertificate in
theorem strict_base_even (m : ℕ) (hm : 6≤m) (hhi : m≤49) :
    StrictLower (numB (2*m)) (2*center (2*m)) := by
  interval_cases m
  · exact strict_of_list 12 Bases.p012 Bases.numerator012 (by decide +kernel)
  · exact strict_of_list 14 Bases.p014 Bases.numerator014 (by decide +kernel)
  · exact strict_of_list 16 Bases.p016 Bases.numerator016 (by decide +kernel)
  · exact strict_of_list 18 Bases.p018 Bases.numerator018 (by decide +kernel)
  · exact strict_of_list 20 Bases.p020 Bases.numerator020 (by decide +kernel)
  · exact strict_of_list 22 Bases.p022 Bases.numerator022 (by decide +kernel)
  · exact strict_of_list 24 Bases.p024 Bases.numerator024 (by decide +kernel)
  · exact strict_of_list 26 Bases.p026 Bases.numerator026 (by decide +kernel)
  · exact strict_of_list 28 Bases.p028 Bases.numerator028 (by decide +kernel)
  · exact strict_of_list 30 Bases.p030 Bases.numerator030 (by decide +kernel)
  · exact strict_of_list 32 Bases.p032 Bases.numerator032 (by decide +kernel)
  · exact strict_of_list 34 Bases.p034 Bases.numerator034 (by decide +kernel)
  · exact strict_of_list 36 Bases.p036 Bases.numerator036 (by decide +kernel)
  · exact strict_of_list 38 Bases.p038 Bases.numerator038 (by decide +kernel)
  · exact strict_of_list 40 Bases.p040 Bases.numerator040 (by decide +kernel)
  · exact strict_of_list 42 Bases.p042 Bases.numerator042 (by decide +kernel)
  · exact strict_of_list 44 Bases.p044 Bases.numerator044 (by decide +kernel)
  · exact strict_of_list 46 Bases.p046 Bases.numerator046 (by decide +kernel)
  · exact strict_of_list 48 Bases.p048 Bases.numerator048 (by decide +kernel)
  · exact strict_of_list 50 Bases.p050 Bases.numerator050 (by decide +kernel)
  · exact strict_of_list 52 Bases.p052 Bases.numerator052 (by decide +kernel)
  · exact strict_of_list 54 Bases.p054 Bases.numerator054 (by decide +kernel)
  · exact strict_of_list 56 Bases.p056 Bases.numerator056 (by decide +kernel)
  · exact strict_of_list 58 Bases.p058 Bases.numerator058 (by decide +kernel)
  · exact strict_of_list 60 Bases.p060 Bases.numerator060 (by decide +kernel)
  · exact strict_of_list 62 Bases.p062 Bases.numerator062 (by decide +kernel)
  · exact strict_of_list 64 Bases.p064 Bases.numerator064 (by decide +kernel)
  · exact strict_of_list 66 Bases.p066 Bases.numerator066 (by decide +kernel)
  · exact strict_of_list 68 Bases.p068 Bases.numerator068 (by decide +kernel)
  · exact strict_of_list 70 Bases.p070 Bases.numerator070 (by decide +kernel)
  · exact strict_of_list 72 Bases.p072 Bases.numerator072 (by decide +kernel)
  · exact strict_of_list 74 Bases.p074 Bases.numerator074 (by decide +kernel)
  · exact strict_of_list 76 Bases.p076 Bases.numerator076 (by decide +kernel)
  · exact strict_of_list 78 Bases.p078 Bases.numerator078 (by decide +kernel)
  · exact strict_of_list 80 Bases.p080 Bases.numerator080 (by decide +kernel)
  · exact strict_of_list 82 Bases.p082 Bases.numerator082 (by decide +kernel)
  · exact strict_of_list 84 Bases.p084 Bases.numerator084 (by decide +kernel)
  · exact strict_of_list 86 Bases.p086 Bases.numerator086 (by decide +kernel)
  · exact strict_of_list 88 Bases.p088 Bases.numerator088 (by decide +kernel)
  · exact strict_of_list 90 Bases.p090 Bases.numerator090 (by decide +kernel)
  · exact strict_of_list 92 Bases.p092 Bases.numerator092 (by decide +kernel)
  · exact strict_of_list 94 Bases.p094 Bases.numerator094 (by decide +kernel)
  · exact strict_of_list 96 Bases.p096 Bases.numerator096 (by decide +kernel)
  · exact strict_of_list 98 centralBase098 centralBase098_source (by decide +kernel)

/-- Unconditional strict source monotonicity, hence positive lower slopes,
for all even parameters from 12. This removes positivity from the new
first-difference PC obligation. -/
theorem strict_even (m : ℕ) (hm : 6≤m) :
    StrictLower (numB (2*m)) (2*center (2*m)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsmall : m≤49
    · exact strict_base_even m hm hsmall
    · have hhalf := ih (m/2) (by omega) (by omega)
      have hhalf' : StrictLower (numB m) (2*center m) := by
        rw [numB_even_part m,center_even_part m]
        exact hhalf
      have hG := geometric_source_shape (m-1) (by omega)
      have hS := binomial_comp_square_strict (numB m) (center m) (2*m)
        (by omega) (numB_shape m (by omega))
        (numB_coeff_pos m (by omega) 0 (by omega)) hhalf'
      have hc := center_double m
      have hd : 4*center m+2*m=2*center (2*m) := by omega
      rw [hd] at hS
      rw [show 2*(m-1)+2=2*m by omega] at hG
      have he := numB_even_recurrence (m-1)
      rw [show 2*(m-1)+2=2*m by omega,show m-1+1=m by omega] at he
      intro k hk
      have hg := hG.mono k (by omega)
      have hs := hS k hk
      rw [he,coeff_add,coeff_add]
      linarith

theorem lower_slope_pos_even (m : ℕ) (hm : 6≤m) (k : ℕ)
    (hk : k≤center (2*m)) : 0<diff (intCoeff (numB (2*m))) k := by
  change 0<firstDifference (numB (2*m)) (k : ℤ)
  by_cases h0 : k=0
  · subst k
    simp [firstDifference,intCoeff,numB_coeff_zero,b_pos]
  · rw [firstDifference_nat _ _ (by omega)]
    have h := strict_even m hm (k-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤k)] at h
    linarith

/-- Only the actual slope power-concavity inequalities remain. Strict
positivity and the small source parameters are discharged independently. -/
theorem revised_of_slope_inequalities
    (h : ∀ m : ℕ, 6≤m → ∀ k : ℕ, k<center (2*m) →
      PowerConcaveAt (((2*m : ℕ) : ℤ)-2)
        (diff (intCoeff (numB (2*m))) ((k : ℤ)-1))
        (diff (intCoeff (numB (2*m))) k)
        (diff (intCoeff (numB (2*m))) ((k : ℤ)+1))) :
    BBFM.RevisedConjecture7 := by
  apply revised_of_slope_pc
  intro m hm
  exact ⟨lower_slope_pos_even m hm,h m hm⟩

#print axioms strict_even
#print axioms revised_of_slope_inequalities

end Swarm.BBFM7.SlopePC
