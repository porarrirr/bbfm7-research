import Swarm.Contributions.BBFM7ShiftStreamReplay
import BBFM.Binary.PrefixBudget

/-!
# Source-linked central prefix replay
Refs #1, #162, #177, #179, #182.

Use the verified positive-shift recurrence to generate the actual central
prefix, not a coefficient array supplied by an external program.
The normalized tilted weights are rational; the only approximation is
the directed integer mantissa of the original coefficient.
-/

open Polynomial BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.CentralShiftStream

open Swarm.BBFM7.ShiftStream

def layersAt : ℕ → List RowState
  | 0 => initialLayers
  | m+1 => nextLayers m 0 (layersAt m)

theorem layersAt_length (m : ℕ) : (layersAt m).length = 14 := by
  induction m with
  | zero => simp [layersAt, initialLayers]
  | succ m ih => exact (nextLayers_length m 0 (layersAt m)).trans ih

theorem layersAt_rep (m : ℕ) (hm : m ≤ 8191) :
    LayerRep m 0 (layersAt m) := by
  induction m with
  | zero => exact replicate_rep 14 0
  | succ m ih =>
    apply nextLayers_rep m 0 (layersAt m) (ih (by omega))
    rw [layersAt_length]
    norm_num
    omega

def rowAt (m : ℕ) : RowState :=
  (layersAt m).headD RowState.init

theorem rowAt_rep (m : ℕ) (hm : m ≤ 8191) :
    (rowAt m).Rep (numB (2*m)) := by
  have hne : layersAt m ≠ [] := by
    intro h
    have hh := layersAt_length m
    rw [h] at hh
    simp at hh
  exact nextLayers_head_rep m 0 _ hne (layersAt_rep m hm)

/-- Extend a true source row by the intervening positive jump factors. -/
def prefixExtend (a : ℕ) (s : RowState) : ℕ → RowState
  | 0 => s
  | n+1 => applyOps (maskOps 0 (a+n) 1) (prefixExtend a s n)

theorem prefixExtend_rep (a : ℕ) (s : RowState)
    (hs : s.Rep (numB (2*a))) (n : ℕ) :
    (prefixExtend a s n).Rep (prefixNumerator (a+n) a) := by
  induction n with
  | zero => simpa [prefixExtend, prefixNumerator, tailFactor_self] using hs
  | succ n ih =>
    have h := applyOps_rep (maskOps 0 (a+n) 1) _ _ ih
    rw [maskOps_poly, pow_one, comp_X] at h
    change (applyOps (maskOps 0 (a+n) 1) (prefixExtend a s n)).Rep
      (jump (a+n) * prefixNumerator (a+n) a) at h
    rw [← prefixNumerator_top_step (a+n) a (by omega)] at h
    simpa only [prefixExtend, Nat.add_assoc] using h

def prefixState (M a : ℕ) : RowState :=
  prefixExtend a (rowAt a) (M-a)

/-- Literal protected prefix, including its zero-extended coefficient tail.
No exact source coefficients are passed into the executable generator. -/
theorem prefixState_rep (M a : ℕ) (ha : a ≤ M) (hM : M ≤ 8191) :
    (prefixState M a).Rep (prefixNumerator M a) := by
  have h := prefixExtend_rep a (rowAt a) (rowAt_rep a (by omega)) (M-a)
  simpa only [prefixState, Nat.add_sub_of_le ha] using h

theorem coeff_accuracy (s : RowState) (p : ℤ[X]) (h : s.Rep p) (k : ℕ) :
    0 ≤ (p.coeff k : ℝ) ∧
    ((arrRead s.data k).value : ℝ) ≤ (p.coeff k : ℝ) ∧
    (1-(s.depth : ℝ)*roundEps)*(p.coeff k : ℝ) ≤
      ((arrRead s.data k).value : ℝ) := by
  obtain ⟨t, ht, hc, hd⟩ := h k
  have hc' : (t.exactValue : ℝ) = (p.coeff k : ℝ) := by exact_mod_cast hc
  have hnn : 0 ≤ (p.coeff k : ℝ) := by rw [← hc']; positivity
  have he : 0 ≤ roundEps := by norm_num [roundEps]
  have hd' : (t.depth : ℝ) ≤ (s.depth : ℝ) := by exact_mod_cast hd
  have ha := t.eval_accuracy
  rw [ht, hc'] at ha
  refine ⟨hnn, ha.1, ?_⟩
  exact (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hd' he) 1) hnn).trans ha.2

/-- Padded integer tilt weights. Multiplication by q^D clears all
denominators; the mantissa value is an integer (not a machine float). -/
def approxWeight (s : RowState) (D n q : ℕ) (j : ℤ) : ℕ :=
  if 0 ≤ j ∧ j ≤ (D : ℤ) then
    (arrRead s.data j.toNat).value * n^j.toNat * q^(D-j.toNat)
  else 0

noncomputable def exactWeight (p : ℤ[X]) (D n q : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j ∧ j ≤ (D : ℤ) then
    (p.coeff j.toNat : ℝ) * (n : ℝ)^j.toNat * (q : ℝ)^(D-j.toNat)
  else 0

def approxMass (s : RowState) (D n q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (D+1), approxWeight s D n q (i : ℤ)

noncomputable def exactMass (p : ℤ[X]) (D n q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (D+1), exactWeight p D n q (i : ℤ)

theorem weight_accuracy (s : RowState) (p : ℤ[X]) (h : s.Rep p)
    (D n q : ℕ) (j : ℤ) :
    0 ≤ exactWeight p D n q j ∧
    (approxWeight s D n q j : ℝ) ≤ exactWeight p D n q j ∧
    (1-(s.depth : ℝ)*roundEps)*exactWeight p D n q j ≤
      (approxWeight s D n q j : ℝ) := by
  by_cases hj : 0 ≤ j ∧ j ≤ (D : ℤ)
  · have hh := coeff_accuracy s p h j.toNat
    have hn : 0 ≤ (n : ℝ)^j.toNat := by positivity
    have hq : 0 ≤ (q : ℝ)^(D-j.toNat) := by positivity
    simp only [approxWeight, exactWeight, ite_eq_left hj, Nat.cast_mul, Nat.cast_pow]
    refine ⟨mul_nonneg (mul_nonneg hh.1 hn) hq,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2.1 hn) hq, ?_⟩
    calc
      _ = ((1-(s.depth : ℝ)*roundEps)*(p.coeff j.toNat : ℝ)) *
            (n : ℝ)^j.toNat * (q : ℝ)^(D-j.toNat) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh.2.2 hn) hq
  · simp [approxWeight, exactWeight, hj]

theorem mass_accuracy (s : RowState) (p : ℤ[X]) (h : s.Rep p)
    (D n q : ℕ) :
    (approxMass s D n q : ℝ) ≤ exactMass p D n q ∧
    (1-(s.depth : ℝ)*roundEps)*exactMass p D n q ≤
      (approxMass s D n q : ℝ) := by
  unfold approxMass exactMass
  push_cast
  constructor
  · exact Finset.sum_le_sum (fun i _ => (weight_accuracy s p h D n q (i : ℤ)).2.1)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (weight_accuracy s p h D n q (i : ℤ)).2.2)

/-- A common one-sided relative error survives normalization without a
factor of two. This also applies to both zero-extension endpoints. -/
theorem normalized_error (e v w A T : ℝ)
    (he : 0 ≤ e) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hA : 0 < A) (hAT : A ≤ T) (hvA : v ≤ A) (hwT : w ≤ T)
    (hvw : v ≤ w) (hl : (1-e)*w ≤ v) (hm : (1-e)*T ≤ A) :
    |v/A-w/T| ≤ e := by
  have hT : 0 < T := hA.trans_le hAT
  have hvn : 0 ≤ v/A := div_nonneg hv hA.le
  have hwn : 0 ≤ w/T := div_nonneg hw hT.le
  have hv1 : v/A ≤ 1 := (div_le_iff₀ hA).mpr (by simpa using hvA)
  have hw1 : w/T ≤ 1 := (div_le_iff₀ hT).mpr (by simpa using hwT)
  have hfirst : (1-e)*(w/T) ≤ v/A := by
    by_cases hn : 0 ≤ 1-e
    · apply (le_div_iff₀ hA).mpr
      have hh := mul_le_mul_of_nonneg_left hAT (mul_nonneg hn hwn)
      have hh' : ((1-e)*(w/T))*T = (1-e)*w := by
        field_simp [ne_of_gt hT]
      exact (hh.trans_eq hh').trans hl
    · have hh : (1-e)*(w/T) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) hwn
      exact hh.trans hvn
  have hsecond : (1-e)*(v/A) ≤ w/T := by
    apply (le_div_iff₀ hT).mpr
    have hh := mul_le_mul_of_nonneg_right hm hvn
    have hleft : (1-e)*T*(v/A) = ((1-e)*(v/A))*T := by ring
    have hright : A*(v/A) = v := by field_simp [ne_of_gt hA]
    rw [hleft, hright] at hh
    exact hh.trans hvw
  have hp := mul_le_mul_of_nonneg_left hv1 he
  have hq := mul_le_mul_of_nonneg_left hw1 he
  apply abs_le.mpr
  constructor <;> nlinarith only [hfirst, hsecond, hp, hq]

/-- Every padded coefficient is bounded by the corresponding full mass. -/
theorem weight_le_mass (s : RowState) (p : ℤ[X]) (h : s.Rep p)
    (D n q : ℕ) (j : ℤ) :
    (approxWeight s D n q j : ℝ) ≤ (approxMass s D n q : ℝ) ∧
    exactWeight p D n q j ≤ exactMass p D n q := by
  by_cases hj : 0 ≤ j ∧ j ≤ (D : ℤ)
  · have hk : j.toNat ∈ Finset.range (D+1) := by
      have hc := Int.toNat_of_nonneg hj.1
      apply Finset.mem_range.mpr
      omega
    have he : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj.1
    constructor
    · have hn : approxWeight s D n q (j.toNat : ℤ) ≤ approxMass s D n q := by
        unfold approxMass
        exact Finset.single_le_sum (s := Finset.range (D+1)) (a := j.toNat)
          (fun i _ => Nat.zero_le (approxWeight s D n q (i : ℤ))) hk
      rw [he] at hn
      exact_mod_cast hn
    · have hr : exactWeight p D n q (j.toNat : ℤ) ≤ exactMass p D n q := by
        unfold exactMass
        exact Finset.single_le_sum (s := Finset.range (D+1)) (a := j.toNat)
          (fun i _ => (weight_accuracy s p h D n q (i : ℤ)).1) hk
      rwa [he] at hr
  · simp only [approxWeight, exactWeight, ite_eq_right hj, Nat.cast_zero]
    exact ⟨by positivity, Finset.sum_nonneg
      (fun i _ => (weight_accuracy s p h D n q (i : ℤ)).1)⟩

/-- Error in the units of the central certificate, S = 2^60. The depth
is the actual value computed by the verified source generator. -/
theorem normalized_weight_error (s : RowState) (p : ℤ[X]) (h : s.Rep p)
    (D n q : ℕ) (hd : s.depth ≤ 8*D) (hA : 0 < approxMass s D n q)
    (j : ℤ) :
    |(approxWeight s D n q j : ℝ)/(approxMass s D n q : ℝ) -
      exactWeight p D n q j/exactMass p D n q| ≤ (D : ℝ)/2^60 := by
  have hw := weight_accuracy s p h D n q j
  have hm := mass_accuracy s p h D n q
  have hwm := weight_le_mass s p h D n q j
  have he : 0 ≤ (s.depth : ℝ)*roundEps := by
    apply mul_nonneg (by positivity)
    norm_num [roundEps]
  have hAr : 0 < (approxMass s D n q : ℝ) := by exact_mod_cast hA
  have hh := normalized_error ((s.depth : ℝ)*roundEps)
    (approxWeight s D n q j : ℝ) (exactWeight p D n q j)
    (approxMass s D n q : ℝ) (exactMass p D n q)
    he (by positivity) hw.1 hAr hm.1 hwm.1 hwm.2 hw.2.1 hw.2.2 hm.2
  have hdr : (s.depth : ℝ) ≤ 8*(D : ℝ) := by exact_mod_cast hd
  refine hh.trans ?_
  unfold roundEps
  norm_num
  linarith

def signedDelta (s : RowState) (D n q : ℕ) (j : ℤ) : ℤ :=
  2*(approxWeight s D n q j : ℤ) -
    (approxWeight s D n q (j-1) : ℤ) -
    (approxWeight s D n q (j+1) : ℤ)

noncomputable def exactProbability (p : ℤ[X]) (D n q : ℕ) (j : ℤ) : ℝ :=
  exactWeight p D n q j / exactMass p D n q

/-- Integer cross multiplication, with signed right hand side. No
division rounding or assumption on the sign of the target envelope. -/
def pointCheck (s : RowState) (D n q : ℕ) (B R2 xi j : ℤ) : Bool :=
  decide ((B*(R2-(j-xi)^2)+4*(D : ℤ)) * (approxMass s D n q : ℤ) ≤
    2^60 * signedDelta s D n q j)

theorem pointCheck_sound (s : RowState) (p : ℤ[X]) (h : s.Rep p)
    (D n q : ℕ) (B R2 xi j : ℤ)
    (hd : s.depth ≤ 8*D) (hA : 0 < approxMass s D n q)
    (hc : pointCheck s D n q B R2 xi j = true) :
    (B : ℝ)*((R2 : ℝ)-((j : ℝ)-(xi : ℝ))^2)/2^60 ≤
      2*exactProbability p D n q j -
        exactProbability p D n q (j-1) -
        exactProbability p D n q (j+1) := by
  have hAr : 0 < (approxMass s D n q : ℝ) := by exact_mod_cast hA
  unfold pointCheck at hc
  have hci := of_decide_eq_true hc
  have hr : ((B : ℝ)*((R2 : ℝ)-((j : ℝ)-(xi : ℝ))^2)+4*(D : ℝ)) *
      (approxMass s D n q : ℝ) ≤
      2^60 * (signedDelta s D n q j : ℝ) := by exact_mod_cast hci
  have hp := (le_div_iff₀ hAr).mpr hr
  unfold signedDelta at hp
  push_cast at hp
  rw [mul_div_assoc, sub_div, sub_div, mul_div_assoc] at hp
  have h0 := abs_le.mp (normalized_weight_error s p h D n q hd hA j)
  have h1 := abs_le.mp (normalized_weight_error s p h D n q hd hA (j-1))
  have h2 := abs_le.mp (normalized_weight_error s p h D n q hd hA (j+1))
  unfold exactProbability
  linarith only [hp, h0.2, h1.1, h2.1]

/-- A checker using only the prefix parameters and the envelope witness. -/
def prefixPointCheck (M a D n q : ℕ) (B R2 xi j : ℤ) : Bool :=
  let s := prefixState M a
  decide (s.data.size ≤ D+1 ∧ s.depth ≤ 8*D ∧ 0 < approxMass s D n q) &&
    pointCheck s D n q B R2 xi j

theorem prefixPointCheck_sound (M a D n q : ℕ) (B R2 xi j : ℤ)
    (ha : a ≤ M) (hM : M ≤ 8191)
    (hc : prefixPointCheck M a D n q B R2 xi j = true) :
    (B : ℝ)*((R2 : ℝ)-((j : ℝ)-(xi : ℝ))^2)/2^60 ≤
      2*exactProbability (prefixNumerator M a) D n q j -
        exactProbability (prefixNumerator M a) D n q (j-1) -
        exactProbability (prefixNumerator M a) D n q (j+1) := by
  unfold prefixPointCheck at hc
  have hh := Bool.and_eq_true_iff.mp hc
  have hd : (prefixState M a).data.size ≤ D+1 ∧
      (prefixState M a).depth ≤ 8*D ∧ 0 < approxMass (prefixState M a) D n q :=
    of_decide_eq_true hh.1
  exact pointCheck_sound _ _ (prefixState_rep M a ha hM)
    D n q B R2 xi j hd.2.1 hd.2.2 hh.2

/-- The accepted degree check excludes truncating the original polynomial. -/
theorem prefix_support (M a D k : ℕ) (ha : a ≤ M) (hM : M ≤ 8191)
    (hs : (prefixState M a).data.size ≤ D+1) (hk : D < k) :
    (prefixNumerator M a).coeff k = 0 :=
  (prefixState M a).coeff_out _ (prefixState_rep M a ha hM) k (by omega)

/-- Compatibility with the old certificate's stronger coordinate-error
estimate. All coordinates are in units of S. If the old witness passes
with padding 4(4D+16), then the new one passes with padding 4D. -/
theorem preserve_witness (D L r0 r1 r2 p0 p1 p2 v0 v1 v2 : ℝ)
    (hD : 0 ≤ D)
    (ho0 : |r0-p0| ≤ D+3) (ho1 : |r1-p1| ≤ D+3)
    (ho2 : |r2-p2| ≤ D+3)
    (hn0 : |v0-p0| ≤ D) (hn1 : |v1-p1| ≤ D)
    (hn2 : |v2-p2| ≤ D)
    (hold : L+4*(4*D+16) ≤ 2*r0-r1-r2) :
    L+4*D ≤ 2*v0-v1-v2 := by
  have a0 := abs_le.mp ho0
  have a1 := abs_le.mp ho1
  have a2 := abs_le.mp ho2
  have b0 := abs_le.mp hn0
  have b1 := abs_le.mp hn1
  have b2 := abs_le.mp hn2
  linarith only [hD, hold, a0.2, a1.1, a2.1, b0.1, b1.2, b2.2]

/-- A finite envelope witness checks all D+3 relevant indices, including
both exterior boundary indices. The two explicit radius checks ensure
the same bound on the remaining infinite zero tail. -/
def prefixEnvelopeCheck (M a D n q : ℕ) (B R2 xi : ℤ) : Bool :=
  let s := prefixState M a
  decide (s.data.size ≤ D+1 ∧ s.depth ≤ 8*D ∧ 0 < approxMass s D n q ∧
    0 < n ∧ 0 < q ∧ 0 ≤ B ∧ 0 ≤ xi ∧ xi ≤ (D : ℤ) ∧
    R2 ≤ (xi+1)^2 ∧ R2 ≤ ((D : ℤ)+1-xi)^2) &&
    (List.range (D+3)).all (fun i =>
      pointCheck s D n q B R2 xi ((i : ℤ)-1))

theorem exactProbability_out (p : ℤ[X]) (D n q : ℕ) (j : ℤ)
    (hj : j < 0 ∨ (D : ℤ) < j) :
    exactProbability p D n q j = 0 := by
  have hn : ¬ (0 ≤ j ∧ j ≤ (D : ℤ)) := by omega
  simp [exactProbability, exactWeight, hn]

/-- The finite Boolean certificate implies the envelope at EVERY integer,
including arbitrarily distant indices. -/
theorem prefixEnvelopeCheck_sound (M a D n q : ℕ) (B R2 xi : ℤ)
    (ha : a ≤ M) (hM : M ≤ 8191)
    (hc : prefixEnvelopeCheck M a D n q B R2 xi = true) (j : ℤ) :
    (B : ℝ)*((R2 : ℝ)-((j : ℝ)-(xi : ℝ))^2)/2^60 ≤
      2*exactProbability (prefixNumerator M a) D n q j -
        exactProbability (prefixNumerator M a) D n q (j-1) -
        exactProbability (prefixNumerator M a) D n q (j+1) := by
  unfold prefixEnvelopeCheck at hc
  have hh := Bool.and_eq_true_iff.mp hc
  have hcond : (prefixState M a).data.size ≤ D+1 ∧
      (prefixState M a).depth ≤ 8*D ∧ 0 < approxMass (prefixState M a) D n q ∧
      0 < n ∧ 0 < q ∧ 0 ≤ B ∧ 0 ≤ xi ∧ xi ≤ (D : ℤ) ∧
      R2 ≤ (xi+1)^2 ∧ R2 ≤ ((D : ℤ)+1-xi)^2 := of_decide_eq_true hh.1
  obtain ⟨_, hd, hA, _, _, hB, hx0, hxD, hRlo, hRhi⟩ := hcond
  by_cases hj : -1 ≤ j ∧ j ≤ (D : ℤ)+1
  · let i := (j+1).toNat
    have hi' : (i : ℤ) = j+1 := Int.toNat_of_nonneg (by omega)
    have hi : i ∈ List.range (D+3) := by
      apply List.mem_range.mpr
      omega
    have hpc := List.all_eq_true.mp hh.2 i hi
    rw [hi', add_sub_cancel_right] at hpc
    exact pointCheck_sound _ _ (prefixState_rep M a ha hM)
      D n q B R2 xi j hd hA hpc
  · have hj' : j < -1 ∨ (D : ℤ)+1 < j := by omega
    have hz (l : ℤ) (hl : l = j ∨ l = j-1 ∨ l = j+1) :
        exactProbability (prefixNumerator M a) D n q l = 0 := by
      apply exactProbability_out
      omega
    rw [hz j (Or.inl rfl), hz (j-1) (Or.inr (Or.inl rfl)),
      hz (j+1) (Or.inr (Or.inr rfl))]
    simp only [mul_zero, sub_zero]
    have hBr : 0 ≤ (B : ℝ) := by exact_mod_cast hB
    have hx0r : 0 ≤ (xi : ℝ) := by exact_mod_cast hx0
    have hxDr : (xi : ℝ) ≤ (D : ℝ) := by exact_mod_cast hxD
    have hRlor : (R2 : ℝ) ≤ ((xi : ℝ)+1)^2 := by exact_mod_cast hRlo
    have hRhir : (R2 : ℝ) ≤ ((D : ℝ)+1-(xi : ℝ))^2 := by exact_mod_cast hRhi
    have hsq : (R2 : ℝ) ≤ ((j : ℝ)-(xi : ℝ))^2 := by
      rcases hj' with hjl | hjr
      · have hjlr : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        have h := mul_nonneg (show 0 ≤ -1-(j : ℝ) by linarith)
          (show 0 ≤ 2*(xi : ℝ)+1-(j : ℝ) by linarith)
        nlinarith only [h, hRlor]
      · have hjrr : (D : ℝ)+1 ≤ (j : ℝ) := by
          exact_mod_cast (show (D : ℤ)+1 ≤ j by omega)
        have h := mul_nonneg (show 0 ≤ (j : ℝ)-(D : ℝ)-1 by linarith)
          (show 0 ≤ (j : ℝ)+(D : ℝ)+1-2*(xi : ℝ) by linarith)
        nlinarith only [h, hRhir]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hBr (sub_nonpos.mpr hsq)) (by positivity)

end Swarm.BBFM7.CentralShiftStream

#print axioms Swarm.BBFM7.CentralShiftStream.prefixState_rep
#print axioms Swarm.BBFM7.CentralShiftStream.prefixPointCheck_sound
#print axioms Swarm.BBFM7.CentralShiftStream.preserve_witness
#print axioms Swarm.BBFM7.CentralShiftStream.prefixEnvelopeCheck_sound
