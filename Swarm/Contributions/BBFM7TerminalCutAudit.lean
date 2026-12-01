import Swarm.Contributions.BBFM7ThreeDomainCoverage
import Swarm.Contributions.BBFM7StructuralReduction

/-! A reduced finite base using the eventual central certificate.
No finite acceptance or analytic theorem is asserted here. -/

open scoped BigOperators
namespace Swarm.BBFM7.TerminalCutAudit
open ExactSaddleOverlap

def numerator (m i : ℕ) : ℕ :=
  12 * (m / 2^i) * 2^i * m^3

def denominator (m i : ℕ) : ℕ :=
  let a := 128 * 2^i
  12*m^3 + 6*m^2*a + 3*m*a^2 + a^3

def upperTerm (m i : ℕ) : ℕ :=
  numerator m i / denominator m i + 1

def finiteCut (m : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (Nat.log 2 m + 1), upperTerm m i) - (5*m/128)

lemma exp_cubic_lower (x : ℝ) (hx : 0 ≤ x) :
    1+x+x^2/2+x^3/6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg (x := x) hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith only [h]

lemma meanTerm_le_upper (m i : ℕ) (hm : 0 < m) :
    meanTerm m i 128 ≤ (upperTerm m i : ℝ) := by
  let w : ℕ := 2^i
  let x : ℝ := 128*(w:ℝ)/(m:ℝ)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hD : 0 < denominator m i := by unfold denominator; positivity
  have hDR : 0 < (denominator m i : ℝ) := by exact_mod_cast hD
  have hpoly : 0 < 2+x+x^2/2+x^3/6 := by positivity
  have hden : 2+x+x^2/2+x^3/6 ≤ 1+Real.exp x := by
    linarith only [exp_cubic_lower x hx]
  have hratio : meanTerm m i 128 ≤ (numerator m i : ℝ)/(denominator m i : ℝ) := by
    calc
      meanTerm m i 128 = (2*((m/w:ℕ):ℝ)*(w:ℝ))/(1+Real.exp x) := by
        unfold meanTerm logistic
        dsimp [x,w]
        ring
      _ ≤ (2*((m/w:ℕ):ℝ)*(w:ℝ))/(2+x+x^2/2+x^3/6) :=
        div_le_div_of_nonneg_left (by positivity) hpoly hden
      _ = (numerator m i : ℝ)/(denominator m i : ℝ) := by
        unfold numerator denominator
        dsimp [x,w]
        push_cast
        field_simp [ne_of_gt hmR, ne_of_gt hpoly, ne_of_gt hDR] <;> ring
  have hmod := Nat.mod_lt (numerator m i) hD
  have hsplit := Nat.div_add_mod (numerator m i) (denominator m i)
  have hnat : numerator m i ≤ upperTerm m i * denominator m i := by
    unfold upperTerm
    rw [Nat.add_mul, one_mul, Nat.mul_comm (numerator m i / denominator m i)]
    omega
  have hcast : (numerator m i : ℝ) ≤
      (upperTerm m i : ℝ)*(denominator m i : ℝ) := by exact_mod_cast hnat
  exact hratio.trans ((div_le_iff₀ hDR).2 hcast)

/-- Integer cutoff strictly beyond (or equal to) the central start.
Natural subtraction is safe: the cast of the truncated difference
is at least the real difference even if the latter is negative. -/
theorem central_start_le_cut (m : ℕ) (hm : 0 < m) :
    CentralIntervalChain.fineMean m (Nat.log 2 m+1)
      (Real.exp (-(128/(m:ℝ)))) - 5*(m:ℝ)/128 ≤ (finiteCut m : ℝ) := by
  rw [ShiftFourCoverage.central_reference_eq]
  have hsum : referenceMean m 128 ≤
      ∑ i ∈ Finset.range (Nat.log 2 m+1), (upperTerm m i : ℝ) := by
    unfold referenceMean
    exact Finset.sum_le_sum (fun i _ => meanTerm_le_upper m i hm)
  let A := ∑ i ∈ Finset.range (Nat.log 2 m+1), upperTerm m i
  let B := 5*m/128
  have hA : referenceMean m 128 ≤ (A:ℝ) := by
    simpa [A, Nat.cast_sum] using hsum
  have hBnat : B*128 ≤ 5*m := Nat.div_mul_le_self _ _
  have hBcast : (B:ℝ)*128 ≤ 5*(m:ℝ) := by exact_mod_cast hBnat
  have hsub : A ≤ (A-B)+B := by omega
  have hsubR : (A:ℝ) ≤ ((A-B:ℕ):ℝ)+(B:ℝ) := by exact_mod_cast hsub
  change referenceMean m 128 - 5*(m:ℝ)/128 ≤ ((A-B:ℕ):ℝ)
  linarith only [hA,hBcast,hsubR]

/-- Only the strict interior below the integer central cutoff is
needed for rows 512..2047. All other finite positions are supplied by
the literal central theorem or the existing structural reduction. -/
theorem finite_interior_of_cut
    (hbase : ∀ m k : ℕ, 3 ≤ m → m < 2048 → 2 ≤ k →
      k+1 < BinaryResearch.center (2*m) →
      (m < 512 ∨ k < finiteCut m) →
      Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k)
    (hcentral : ∀ m k : ℕ, 512 ≤ m → 1 ≤ k →
      CentralIntervalChain.fineMean m (Nat.log 2 m+1)
        (Real.exp (-(128/(m:ℝ)))) - 5*(m:ℝ)/128 ≤ (k:ℝ) →
      (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ) →
      Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k)
    (m k : ℕ) (hm : 3 ≤ m) (hmhi : m < 2048) (hk : 2 ≤ k)
    (hki : k+1 < BinaryResearch.center (2*m)) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases hsmall : m < 512
  · exact hbase m k hm hmhi hk hki (Or.inl hsmall)
  by_cases hcut : k < finiteCut m
  · exact hbase m k hm hmhi hk hki (Or.inr hcut)
  have hcast : (finiteCut m : ℝ) ≤ (k:ℝ) := by
    exact_mod_cast (show finiteCut m ≤ k by omega)
  exact hcentral m k (by omega) (by omega)
    ((central_start_le_cut m (by omega)).trans hcast)
    (by exact_mod_cast (show k ≤ BinaryResearch.center (2*m) by omega))

end Swarm.BBFM7.TerminalCutAudit

#print axioms Swarm.BBFM7.TerminalCutAudit.central_start_le_cut
#print axioms Swarm.BBFM7.TerminalCutAudit.finite_interior_of_cut
