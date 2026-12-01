import Swarm.Contributions.BBFM7PhaseDomination

/-! Source instantiation for the exact dyadic conditional mass of #180,
including its complex modulus reweighting and deleted-root cutoff. -/
open Finset
open scoped BigOperators
open Swarm.BBFM7.LiteralDyadicPaths

namespace Swarm.BBFM7.PhaseDomination

noncomputable section

private theorem layer_nonneg (r : ℝ) (hr : 0 ≤ r) (next : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ next j) (m lo a : ℕ) :
    0 ≤ layerMass r next m lo a := by
  unfold layerMass
  exact sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hr _) (hn _))

private theorem layer_cut_mono (r : ℝ) (hr : 0 ≤ r) (next : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ next j) (m lo : ℕ) :
    Monotone (layerMass r next m lo) := by
  intro a b hab
  unfold layerMass
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun j _ _ => mul_nonneg (pow_nonneg hr _) (hn _))

private theorem event_nonneg (r : ℝ) (hr : 0 ≤ r) (next : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ next j) (m lo a e : ℕ) :
    0 ≤ eventMass r next m lo a e := by
  unfold eventMass
  split_ifs
  · exact layer_nonneg r hr next hn m lo _
  · exact le_rfl

private theorem event_step (r : ℝ) (hr : 0 ≤ r) (next : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ next j) (m lo a e : ℕ) :
    eventMass r next m lo a (e+1) ≤ eventMass r next m lo a e := by
  by_cases h : e+1 ≤ a ∧ lo ≤ a-(e+1)
  · have he : e ≤ a ∧ lo ≤ a-e := by omega
    simp only [eventMass, ite_eq_left h, ite_eq_left he]
    exact layer_cut_mono r hr next hn m lo (by omega)
  · rw [eventMass, ite_eq_right h]
    exact event_nonneg r hr next hn m lo a e

private theorem event_le_mass (r : ℝ) (hr : 0 ≤ r) (next : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ next j) (m lo a e : ℕ) :
    eventMass r next m lo a e ≤ layerMass r next m lo a := by
  unfold eventMass
  split_ifs
  · exact layer_cut_mono r hr next hn m lo (by omega)
  · exact layer_nonneg r hr next hn m lo a

/-- The exact mass of a single actual excess value (including the
last admissible value), obtained from successive survival probabilities. -/
theorem event_mass_difference (r : ℝ) (next : ℕ → ℝ) (m lo a e : ℕ) :
    eventMass r next m lo a e - eventMass r next m lo a (e+1) =
      if e ≤ a ∧ lo ≤ a-e then r^(m-(a-e))*next ((a-e)/2) else 0 := by
  by_cases he : e ≤ a ∧ lo ≤ a-e
  · by_cases hnext : e+1 ≤ a ∧ lo ≤ a-(e+1)
    · simp only [eventMass, ite_eq_left he, ite_eq_left hnext, layerMass]
      have hlen : a-e+1-lo = a-(e+1)+1-lo+1 := by omega
      rw [hlen, sum_range_succ,
        show lo+(a-(e+1)+1-lo)=a-e by omega]
      ring
    · have heq : a-e=lo := by omega
      simp only [eventMass, ite_eq_right hnext, sub_zero, heq, layerMass]
      rw [show lo+1-lo=1 by omega, sum_range_one]
      simp
  · have hnext : ¬ (e+1 ≤ a ∧ lo ≤ a-(e+1)) := by omega
    rw [eventMass, ite_eq_right he, eventMass, ite_eq_right hnext, ite_eq_right he]
    simp

/-- For a zero-mass history the next distribution is irrelevant. Use
the independent reference there; positive-mass histories use the literal
normalized finite source mass with its original cutoff. -/
def normalizedTail (r R : ℝ) (next : ℕ → ℝ) (m lo a K e : ℕ) : ℝ :=
  if 0 < layerMass r next m lo a then
    eventMass r next m lo a e / layerMass r next m lo a
  else geoTail K R e

theorem normalized_weight (r R : ℝ) (next : ℕ → ℝ)
    (m lo a K e : ℕ) (hp : 0 < layerMass r next m lo a) :
    normalizedTail r R next m lo a K e -
      normalizedTail r R next m lo a K (e+1) =
      (if e ≤ a ∧ lo ≤ a-e then r^(m-(a-e))*next ((a-e)/2) else 0) /
        layerMass r next m lo a := by
  simp only [normalizedTail, ite_eq_left hp]
  rw [← sub_div, event_mass_difference]

theorem normalized_ok (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (next : ℕ → ℝ) (hn : ∀ j, 0 ≤ next j)
    (m lo a K : ℕ) (hlo : lo ≤ a) (hK : a ≤ K) :
    TailOK K (normalizedTail r R next m lo a K) := by
  by_cases hp : 0 < layerMass r next m lo a
  · constructor
    · simp only [normalizedTail, ite_eq_left hp]
      have h0 : 0 ≤ a ∧ lo ≤ a-0 := ⟨Nat.zero_le a, by simpa using hlo⟩
      rw [eventMass, ite_eq_left h0]
      exact div_self (ne_of_gt hp)
    · simp only [normalizedTail, ite_eq_left hp]
      have hstop : ¬ (K+1 ≤ a ∧ lo ≤ a-(K+1)) := by omega
      rw [eventMass, ite_eq_right hstop]
      simp
    · intro e
      simp only [normalizedTail, ite_eq_left hp]
      exact div_le_div_of_nonneg_right (event_step r hr next hn m lo a e) hp.le
  · have hEq : normalizedTail r R next m lo a K = geoTail K R := by
      funext e
      simp only [normalizedTail, ite_eq_right hp]
    rw [hEq]
    exact geo_ok K R hR hR1

theorem normalized_dominated (r R : ℝ) (hr : 0 ≤ r)
    (hchoice : r ≤ R ∨ R=1)
    (next : ℕ → ℝ) (hn : ∀ j, 0 ≤ next j) (hmono : Monotone next)
    (m lo a K e : ℕ) (ha : a ≤ m) (he : e ≤ K) :
    normalizedTail r R next m lo a K e ≤ geoTail K R e := by
  by_cases hp : 0 < layerMass r next m lo a
  · simp only [normalizedTail, ite_eq_left hp, geoTail, ite_eq_left he]
    rcases hchoice with h | h
    · apply (div_le_iff₀ hp).mpr
      calc
        _ ≤ r^e*layerMass r next m lo a := event_tail r hr next hn hmono m lo a e ha
        _ ≤ R^e*layerMass r next m lo a :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h e) hp.le
    · rw [h, one_pow]
      apply (div_le_iff₀ hp).mpr
      simpa only [one_mul] using event_le_mass r hr next hn m lo a e
  · simp only [normalizedTail, ite_eq_right hp, le_refl]

/-- One actual dyadic stage, with a common deterministic upper cap and
a nonnegative reference weight. A reference ratio 1 means the constant
cap, so it also handles actual modulus ratios greater than one. -/
structure SourceStage where
  d : ℕ
  m : ℕ
  lo : ℕ
  w : ℕ
  cap : ℕ
  cost : ℝ
  ratio : ℝ
  cap_ge : m ≤ cap
  cost_nonneg : 0 ≤ cost
  ratio_nonneg : 0 ≤ ratio
  ratio_le_one : ratio ≤ 1

def sourceCut (s : SourceStage) (a : ℕ) : ℕ := min a s.m
def sourceLo (s : SourceStage) (a : ℕ) : ℕ := min s.lo (sourceCut s a)
def continuation (r : ℕ → ℝ) (s : SourceStage) (b : ℕ) : ℝ :=
  mass r s.d (s.m/2) b (2*s.w)

def sourceTail (r : ℕ → ℝ) (s : SourceStage) (a e : ℕ) : ℝ :=
  normalizedTail (r s.w) s.ratio (continuation r s)
    s.m (sourceLo s a) (sourceCut s a) s.cap e

def nextCut (s : SourceStage) (a e : ℕ) : ℕ := (sourceCut s a-e)/2

theorem source_tail_ok (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (s : SourceStage) (a : ℕ) : TailOK s.cap (sourceTail r s a) := by
  unfold sourceTail
  apply normalized_ok _ _ (hr s.w) s.ratio_nonneg s.ratio_le_one
    _ (fun b => mass_nonneg r hr s.d (s.m/2) b (2*s.w))
  · exact min_le_right _ _
  · exact (min_le_right _ _).trans s.cap_ge

theorem source_tail_bound (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (s : SourceStage) (hchoice : r s.w ≤ s.ratio ∨ s.ratio=1)
    (a e : ℕ) (he : e ≤ s.cap) :
    sourceTail r s a e ≤ geoTail s.cap s.ratio e := by
  unfold sourceTail
  exact normalized_dominated _ _ (hr s.w) hchoice _
    (fun b => mass_nonneg r hr s.d (s.m/2) b (2*s.w))
    (mass_mono r hr s.d (s.m/2) (2*s.w)) _ _ _ _ _
    (min_le_right _ _) he

/-- At every admissible positive-mass history the kernel is exactly
the literal conditional transition, not a surrogate stochastic model.
The next cutoff equals j/2 for j=a-e. -/
theorem source_weight (r : ℕ → ℝ) (s : SourceStage) (a e : ℕ)
    (ha : a ≤ s.m) (hlo : s.lo ≤ a)
    (hp : 0 < layerMass (r s.w) (continuation r s) s.m s.lo a) :
    sourceTail r s a e-sourceTail r s a (e+1) =
      (if e ≤ a ∧ s.lo ≤ a-e then
        (r s.w)^(s.m-(a-e))*continuation r s ((a-e)/2) else 0) /
        layerMass (r s.w) (continuation r s) s.m s.lo a := by
  simp only [sourceTail, sourceLo, sourceCut, min_eq_left ha, min_eq_left hlo]
  exact normalized_weight _ _ _ _ _ _ _ _ hp

theorem source_next (s : SourceStage) (a e : ℕ) (ha : a ≤ s.m) :
    nextCut s a e = (a-e)/2 := by simp [nextCut, sourceCut, min_eq_left ha]

/-- Actual source phase payment. Applies for either tiltRatio z or
factorRatio (complexA t) (complexB t). The per-stage reference ratio
has to be an actual certified upper bound, or 1 for deterministic cap.
The only valid source states reached are a≤m and lo≤a; the min-clamp
merely makes the kernel total for the generic induction. -/
theorem source_phase_payment (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (ss : List SourceStage) (hchoice : ∀ s ∈ ss, r s.w ≤ s.ratio ∨ s.ratio=1)
    (a : ℕ) (x h : ℝ) (hx : 0 ≤ x) :
    adaptive SourceStage.cap SourceStage.cost (sourceTail r) nextCut
      (phaseEnvelope h) ss a x ≤
      h^2 + refVariance SourceStage.cap SourceStage.cost SourceStage.ratio ss +
        (x+refMean SourceStage.cap SourceStage.cost SourceStage.ratio ss-h)^2 := by
  have hd : ∀ (ss : List SourceStage),
      (∀ s ∈ ss, r s.w ≤ s.ratio ∨ s.ratio=1) → ∀ a x,
      adaptive SourceStage.cap SourceStage.cost (sourceTail r) nextCut
        (phaseEnvelope h) ss a x ≤
      independent SourceStage.cap SourceStage.cost SourceStage.ratio (phaseEnvelope h) ss x := by
    intro ss
    induction ss with
    | nil => intro _ a x; exact le_rfl
    | cons s ss ih =>
      intro hs a x
      have ht : ∀ t ∈ ss, r t.w ≤ t.ratio ∨ t.ratio=1 :=
        fun t ht => hs t (by simp [ht])
      simp only [adaptive, independent]
      calc
        _ ≤ average s.cap (sourceTail r s a)
            (fun e => independent SourceStage.cap SourceStage.cost SourceStage.ratio
              (phaseEnvelope h) ss (x+s.cost*e)) := by
          apply average_mono (source_tail_ok r hr s a)
          intro e _
          exact ih ht (nextCut s a e) _
        _ ≤ _ := by
          apply average_tail_le (source_tail_ok r hr s a)
            (geo_ok _ _ s.ratio_nonneg s.ratio_le_one)
            (source_tail_bound r hr s (hs s (by simp)) a)
          intro e f hef
          apply independent_mono SourceStage.cap SourceStage.cost SourceStage.ratio
            SourceStage.ratio_nonneg SourceStage.ratio_le_one
            (phaseEnvelope h) (phaseEnvelope_mono h) ss
          have hefR : (e : ℝ) ≤ f := by exact_mod_cast hef
          exact add_le_add_right (mul_le_mul_of_nonneg_left hefR s.cost_nonneg) _
  exact (hd ss hchoice a x).trans (independent_envelope_bound _ _ _
    SourceStage.ratio_nonneg SourceStage.ratio_le_one SourceStage.cost_nonneg ss x h hx)

end

#print axioms event_mass_difference
#print axioms normalized_weight
#print axioms adaptive_le_independent
#print axioms independent_square
#print axioms source_weight
#print axioms source_phase_payment

end Swarm.BBFM7.PhaseDomination
