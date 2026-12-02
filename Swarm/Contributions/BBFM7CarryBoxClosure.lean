import Swarm.Contributions.BBFM7CarryBoxTransport

/-! Eliminate the artificial large-cap witness. An elementary finite
power bound makes each signed remainder arbitrarily small. The final
comparison uses a single finite box, chosen after the desired error,
so no infinite sum or MGF differentiation is introduced. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.CarryBoxClosure
open Swarm.BBFM7.FiniteGeometricSquare
open Swarm.BBFM7.CarryTopCapMoments
open Swarm.BBFM7.CarryBoxTransport

noncomputable section

def termError (t : Term) (n : ℕ) : ℝ :=
  t.r^n*(resolvent t.r t.q.absCoeffs).eval (n:ℝ)

lemma termError_nonneg (t : Term) (hr : 0 ≤ t.r ∧ t.r < 1) (n : ℕ) :
    0 ≤ termError t n := by
  have h := resolvent_abs t.r t.q (n:ℝ) hr.1 hr.2 (Nat.cast_nonneg _)
  exact mul_nonneg (pow_nonneg hr.1 _) ((abs_nonneg _).trans h)

lemma absCoeffs_idem (q : Quad) : q.absCoeffs.absCoeffs = q.absCoeffs := by
  cases q
  simp [Quad.absCoeffs]

lemma termError_antitone (t : Term) (hr : 0 ≤ t.r ∧ t.r < 1) :
    Antitone (termError t) := by
  intro K n hKn
  have h := uniform_term_remainder t.r t.q.absCoeffs hr.1 hr.2 K n hKn
  change |termError t n| ≤ t.r^K*(resolvent t.r t.q.absCoeffs.absCoeffs).eval (K:ℝ) at h
  rw [abs_of_nonneg (termError_nonneg t hr n),absCoeffs_idem] at h
  exact h

/-- An elementary inverse-linear bound for a power, proved by finite
induction rather than a convergence theorem. -/
theorem power_linear_bound (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    r^n*(1+(n:ℝ)*(1-r)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    have h : r*(1+((n:ℝ)+1)*(1-r)) ≤ 1+(n:ℝ)*(1-r) := by
      nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (sq_nonneg (1-r))]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hr _)).trans ih

/-- A finite witness for arbitrary accuracy. Cubing the inverse-linear
bound pays the entire quadratic growth of the remainder. -/
theorem termError_small (t : Term) (hr : 0 ≤ t.r ∧ t.r < 1)
    (eta : ℝ) (heta : 0 < eta) : ∃ n : ℕ, termError t n < eta := by
  let delta := 1-t.r
  let Q := resolvent t.r t.q.absCoeffs
  let C := Q.a+Q.b+Q.c
  have hd : 0 < delta := by dsimp [delta]; linarith [hr.2]
  have hd' : 0 < 1-t.r := by linarith [hr.2]
  have ha : 0 ≤ Q.a := by
    show 0 ≤ abs t.q.a/(1-t.r)+abs t.q.b*t.r/(1-t.r)^2+
      abs t.q.c*t.r*(1+t.r)/(1-t.r)^3
    exact add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) hd'.le)
      (div_nonneg (mul_nonneg (abs_nonneg _) hr.1) (pow_nonneg hd'.le 2)))
      (div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hr.1)
        (add_nonneg zero_le_one hr.1)) (pow_nonneg hd'.le 3))
  have hb : 0 ≤ Q.b := by
    show 0 ≤ abs t.q.b/(1-t.r)+2*abs t.q.c*t.r/(1-t.r)^2
    exact add_nonneg (div_nonneg (abs_nonneg _) hd'.le)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hr.1)
        (pow_nonneg hd'.le 2))
  have hc : 0 ≤ Q.c := by
    show 0 ≤ abs t.q.c/(1-t.r)
    positivity
  have hC : 0 ≤ C := add_nonneg (add_nonneg ha hb) hc
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (9*C/(eta*delta^3)))
  have hk1 : (1:ℝ) < (k:ℝ) := (le_max_left _ _).trans_lt hk
  have hk0 : (0:ℝ) < (k:ℝ) := by linarith
  have hk2 : 9*C/(eta*delta^3) < (k:ℝ) := (le_max_right _ _).trans_lt hk
  have hkd : 0 < (k:ℝ)*delta := mul_pos hk0 hd
  have hbound : t.r^k ≤ 1/((k:ℝ)*delta) := by
    apply (le_div_iff₀ hkd).2
    have hh := power_linear_bound t.r hr.1 k
    change t.r^k*(1+(k:ℝ)*delta) ≤ 1 at hh
    exact (mul_le_mul_of_nonneg_left (by linarith : (k:ℝ)*delta ≤
      1+(k:ℝ)*delta) (pow_nonneg hr.1 k)).trans hh
  have hpow : t.r^(3*k) ≤ (1/((k:ℝ)*delta))^3 := by
    rw [show 3*k=k*3 by omega,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hr.1 k) hbound 3
  let x : ℝ := (3*k:ℕ)
  have hx : x = 3*(k:ℝ) := by dsimp [x]; push_cast; ring
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hxx : x ≤ x^2 := by nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have h1x : 1 ≤ x^2 := hx1.trans hxx
  have hQ : Q.eval x ≤ C*x^2 := by
    unfold Quad.eval C
    have h1 := mul_le_mul_of_nonneg_left h1x ha
    have h2 := mul_le_mul_of_nonneg_left hxx hb
    nlinarith only [h1,h2]
  have hQ0 : 0 ≤ Q.eval x := by
    unfold Quad.eval
    exact add_nonneg (add_nonneg ha (mul_nonneg hb hx0)) (mul_nonneg hc (sq_nonneg _))
  have h9 : 9*C < (k:ℝ)*(eta*delta^3) :=
    (div_lt_iff₀ (by positivity : 0 < eta*delta^3)).1 hk2
  refine ⟨3*k,?_⟩
  change t.r^(3*k)*Q.eval x < eta
  calc
    _ ≤ (1/((k:ℝ)*delta))^3*(C*x^2) :=
      (mul_le_mul_of_nonneg_right hpow hQ0).trans
        (mul_le_mul_of_nonneg_left hQ (by positivity))
    _ = 9*C/((k:ℝ)*delta^3) := by
      rw [hx]
      field_simp [hk0.ne',hd.ne']; ring
    _ < eta := by
      apply (div_lt_iff₀ (by positivity : 0 < (k:ℝ)*delta^3)).2
      nlinarith only [h9]

lemma error_nonneg (ts : List Term) (h : Good ts) (n : ℕ) : 0 ≤ errorAt n ts := by
  induction ts with
  | nil => simp [errorAt]
  | cons t ts ih =>
    exact add_nonneg (termError_nonneg t (h t (by simp)) n)
      (ih (fun u hu => h u (by simp [hu])))

lemma error_antitone (ts : List Term) (h : Good ts) :
    Antitone (fun n => errorAt n ts) := by
  intro K n hKn
  induction ts with
  | nil => simp [errorAt]
  | cons t ts ih =>
    exact add_le_add (termError_antitone t (h t (by simp)) hKn)
      (ih (fun u hu => h u (by simp [hu])))

theorem error_small (ts : List Term) (h : Good ts) (eta : ℝ) (heta : 0 < eta) :
    ∃ n : ℕ, errorAt n ts < eta := by
  induction ts generalizing eta with
  | nil => exact ⟨0,by simpa [errorAt] using heta⟩
  | cons t ts ih =>
    have ht := h t (by simp)
    have hts : Good ts := fun u hu => h u (by simp [hu])
    obtain ⟨a,ha⟩ := termError_small t ht (eta/2) (by linarith)
    obtain ⟨b,hb⟩ := ih hts (eta/2) (by linarith)
    refine ⟨max a b,?_⟩
    have ha' := termError_antitone t ht (le_max_left a b)
    have hb' := error_antitone ts hts (le_max_right a b)
    change termError t (max a b)+errorAt (max a b) ts < eta
    linarith only [ha,hb,ha',hb']

lemma raw_mass_zero_ge_one (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i) (d : ℕ) : 1 ≤ (raw r B eps d 0).z := by
  induction d with
  | zero => simp [raw]
  | succ d ih =>
    simp only [raw,pow_zero,one_mul]
    have hnonneg : ∀ j ∈ range (2*0+eps d+1),
        0 ≤ (raw r B eps d j).z := by
      intro j _
      rw [← free_mass r B eps d j 0]
      exact free_nonneg r B eps (fun _ => 1) hr (fun _ => zero_le_one) d j 0
    exact ih.trans (Finset.single_le_sum hnonneg
      (mem_range.mpr (by omega : 0 < 2*0+eps d+1)))

theorem closed_mass_ge_one (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (d : ℕ) :
    1 ≤ closedTotal (expansion r B eps d).mass := by
  let M := (expansion r B eps d).mass
  have hg : Good M := (expansion_valid r B eps hr d).2.2.1
  by_contra! h
  change closedTotal M < 1 at h
  let eta := (1-closedTotal M)/2
  have he : 0 < eta := by dsimp [eta]; linarith
  obtain ⟨n,hn⟩ := error_small M hg eta he
  let N := max n 1
  have hsmall : errorAt N M < eta :=
    (error_antitone M hg (le_max_left n 1)).trans_lt hn
  have hs : 1 ≤ ∑ j ∈ range N,(raw r B eps d j).z := by
    have hnonneg : ∀ j ∈ range N, 0 ≤ (raw r B eps d j).z := by
      intro j _
      rw [← free_mass r B eps d j 0]
      exact free_nonneg r B eps (fun _ => 1) (fun i => (hr i).1)
        (fun _ => zero_le_one) d j 0
    exact (raw_mass_zero_ge_one r B eps (fun i => (hr i).1) d).trans
      (Finset.single_le_sum hnonneg
        (mem_range.mpr (by dsimp [N]; omega)))
  have herr := (all_caps_error r B eps hr d N N le_rfl).1
  change |(∑ j ∈ range N,(raw r B eps d j).z)-closedTotal M| ≤ errorAt N M at herr
  have hu := (abs_le.mp herr).2
  dsimp [eta] at hsmall
  linarith only [hs,hu,hsmall,h]

theorem closed_square_nonneg (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (d : ℕ) (S : ℝ) :
    0 ≤ closedTotal (squareTerms (expansion r B eps d) S) := by
  let Q := squareTerms (expansion r B eps d) S
  have hg : Good Q := squareTerms_good _ S (expansion_valid r B eps hr d)
  by_contra! h
  change closedTotal Q < 0 at h
  obtain ⟨n,hn⟩ := error_small Q hg (-closedTotal Q/2) (by linarith)
  have hsum : 0 ≤ ∑ l ∈ range n,((raw r B eps d l).v-2*S*(raw r B eps d l).u+
      S^2*(raw r B eps d l).z) := by
    apply sum_nonneg
    intro l _
    have hh := free_nonneg r B eps (fun y => y^2) (fun i => (hr i).1) sq_nonneg d l (-S)
    rw [free_square] at hh
    nlinarith only [hh]
  have herr := signed_square_error r B eps hr d n n le_rfl S
  change |(∑ l ∈ range n,((raw r B eps d l).v-2*S*(raw r B eps d l).u+
    S^2*(raw r B eps d l).z))-closedTotal Q| ≤ errorAt n Q at herr
  linarith only [hsum,(abs_le.mp herr).2,hn,h]

/-- Arbitrarily large finite comparison boxes are sufficient: the artificial
cutoff and its error are completely eliminated from the conclusion.

The premise is precisely what an actual finite-law stochastic comparison
must supply (for example for the monotone adverse-tail payoff bounded by
a shifted square). The conclusion has no cap, limiting-law premise,
moment input, or external acceptance Boolean. -/
theorem exact_box_comparison (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (heps : ∀ i, eps i ≤ 1)
    (d m : ℕ) (S A : ℝ)
    (hcompare : ∀ K : ℕ, m ≤ K →
      A ≤ (∑ l ∈ range K,boxPay r B eps (fun y => y^2) K d l (-S))/
        (∑ l ∈ range K,boxPay r B eps (fun _ => 1) K d l 0)) :
    A ≤ closedTotal (squareTerms (expansion r B eps d) S)/
      closedTotal (expansion r B eps d).mass := by
  let M := (expansion r B eps d).mass
  let Q := squareTerms (expansion r B eps d) S
  let Z := closedTotal M
  let P := closedTotal Q
  have hz1 : 1 ≤ Z := closed_mass_ge_one r B eps hr d
  have hz : 0 < Z := by linarith
  have hp : 0 ≤ P := closed_square_nonneg r B eps hr d S
  change A ≤ P/Z
  by_contra! h
  have ha : 0 < A := (div_nonneg hp hz.le).trans_lt h
  have hgap : 0 < A*Z-P := by
    have h' := (div_lt_iff₀ hz).1 h
    linarith
  let eta := min (Z/2) ((A*Z-P)/(2*(A+1)))
  have he : 0 < eta := lt_min (by positivity) (by positivity)
  have hez : eta ≤ Z/2 := min_le_left _ _
  have hep : eta ≤ (A*Z-P)/(2*(A+1)) := min_le_right _ _
  have hm : Good M := (expansion_valid r B eps hr d).2.2.1
  have hq : Good Q := squareTerms_good _ S (expansion_valid r B eps hr d)
  obtain ⟨a,haerr⟩ := error_small M hm eta he
  obtain ⟨b,hberr⟩ := error_small Q hq eta he
  let n := max a b
  have hme : errorAt n M < eta :=
    (error_antitone M hm (le_max_left a b)).trans_lt haerr
  have hqe : errorAt n Q < eta :=
    (error_antitone Q hq (le_max_right a b)).trans_lt hberr
  let K := max m (2^d*n)
  have hpos : 0 < Z-errorAt n M := by linarith
  have hnum : 0 ≤ P+errorAt n Q := add_nonneg hp (error_nonneg Q hq n)
  have hh := normalized_box_square_le r B eps hr heps d n K
    (le_max_right m (2^d*n)) S hpos hnum
  have hA := (hcompare K (le_max_left m (2^d*n))).trans hh
  change A ≤ (P+errorAt n Q)/(Z-errorAt n M) at hA
  have hcross := (le_div_iff₀ hpos).1 hA
  have hmul := mul_lt_mul_of_pos_left hme ha
  have hbudget := (le_div_iff₀ (by positivity : 0 < 2*(A+1))).1 hep
  nlinarith only [hcross,hmul,hqe,hbudget,hgap]

end

#print axioms termError_small
#print axioms closed_mass_ge_one
#print axioms closed_square_nonneg
#print axioms exact_box_comparison

end Swarm.BBFM7.CarryBoxClosure
