import BBFM.Binary.Results
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact closed mesh and rational final acceptance for the indispensable
128 <= N <= 512 portion of #160. This does not assume the external
numbers are actual Fourier integral bounds. The latter is a separate
pointwise enclosure and integration obligation (#204/#208/#231). -/

namespace Swarm.BBFM7.NecessaryPhaseMesh

def uEndpoint (i : ℕ) : ℚ := (64 + (i : ℚ)) / 128

def nEndpoint : ℕ → ℕ
  | 0 => 128
  | 1 => 136
  | 2 => 144
  | 3 => 153
  | 4 => 162
  | 5 => 172
  | 6 => 182
  | 7 => 193
  | 8 => 205
  | 9 => 217
  | 10 => 230
  | 11 => 244
  | 12 => 259
  | 13 => 275
  | 14 => 292
  | 15 => 310
  | 16 => 329
  | 17 => 349
  | 18 => 370
  | 19 => 384
  | 20 => 408
  | 21 => 433
  | 22 => 460
  | 23 => 488
  | _ => 512

def betaEndpoint (i : ℕ) : ℚ :=
  if i ≤ 128 then (i : ℚ) / 128
  else if i ≤ 192 then 1 + ((i : ℚ) - 128) / 64
  else if i ≤ 256 then 2 + ((i : ℚ) - 192) / 32
  else 4 + ((i : ℚ) - 256) / 16

/-- Adjacent closed cells cover the endpoint interval, even without a
monotonicity assumption on the intermediate endpoints. -/
theorem adjacent_cover (f : ℕ → ℝ) (x : ℝ) :
    ∀ n : ℕ, 0 < n → f 0 ≤ x → x ≤ f n →
      ∃ i : ℕ, i < n ∧ f i ≤ x ∧ x ≤ f (i+1) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro _ hx0 hx
    by_cases h : x ≤ f n
    · by_cases hz : n = 0
      · subst n
        exact ⟨0, by omega, hx0, hx⟩
      · obtain ⟨i, hi, hl, hu⟩ := ih (by omega) hx0 h
        exact ⟨i, by omega, hl, hu⟩
    · exact ⟨n, by omega, le_of_lt (lt_of_not_ge h), hx⟩

theorem parameter_cover (u N : ℝ)
    (hu0 : 1/2 ≤ u) (hu1 : u ≤ 1) (hn0 : 128 ≤ N) (hn1 : N ≤ 512) :
    ∃ i j : ℕ, i < 64 ∧ j < 24 ∧
      (uEndpoint i : ℝ) ≤ u ∧ u ≤ (uEndpoint (i+1) : ℝ) ∧
      (nEndpoint j : ℝ) ≤ N ∧ N ≤ (nEndpoint (j+1) : ℝ) := by
  have huL : (uEndpoint 0 : ℝ) ≤ u := by
    norm_num [uEndpoint]; assumption
  have huH : u ≤ (uEndpoint 64 : ℝ) := by
    norm_num [uEndpoint]; assumption
  have hnL : (nEndpoint 0 : ℝ) ≤ N := by simpa [nEndpoint] using hn0
  have hnH : N ≤ (nEndpoint 24 : ℝ) := by simpa [nEndpoint] using hn1
  obtain ⟨i, hi, hil, hih⟩ := adjacent_cover
    (fun k => (uEndpoint k : ℝ)) u 64 (by decide) huL huH
  obtain ⟨j, hj, hjl, hjh⟩ := adjacent_cover
    (fun k => (nEndpoint k : ℝ)) N 24 (by decide) hnL hnH
  exact ⟨i, j, hi, hj, hil, hih, hjl, hjh⟩

theorem frequency_cover (beta : ℝ) (hl : 0 ≤ beta) (hh : beta ≤ 8) :
    ∃ i : ℕ, i < 320 ∧ (betaEndpoint i : ℝ) ≤ beta ∧
      beta ≤ (betaEndpoint (i+1) : ℝ) := by
  apply adjacent_cover (fun k => (betaEndpoint k : ℝ)) beta 320 (by decide)
  · norm_num [betaEndpoint]; assumption
  · norm_num [betaEndpoint]; assumption

/-- Sign-aware product bound, used on each literal frequency subcell.
The sign of the LOWER bound determines which multiplier to use. -/
theorem signed_lower (ell a b f w : ℝ)
    (hf : ell ≤ f) (ha : a ≤ w) (hb : w ≤ b) (hw : 0 ≤ w) :
    (if 0 ≤ ell then ell*a else ell*b) ≤ f*w := by
  have ht : ell*w ≤ f*w := mul_le_mul_of_nonneg_right hf hw
  by_cases h : 0 ≤ ell
  · simp only [h, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left ha h).trans ht
  · simp only [h, ↓reduceIte]
    exact (mul_le_mul_of_nonpos_left hb (le_of_lt (lt_of_not_ge h))).trans ht

/-- Final acceptance eliminates BOTH transcendental square-root comparisons.
c and d must be lower curvature and upper density integrals AFTER tail payment.
This predicate does not itself establish those integral enclosures. -/
def accepts (lo hi : ℕ) (c d : ℚ) : Bool :=
  decide (0 < c ∧ 0 ≤ d ∧ (3/200 : ℚ)^2 < c^2*(lo : ℚ)^3 ∧
    d^2*(hi : ℚ) < 4)

theorem accepts_sound (lo hi : ℕ) (c d : ℚ) (N curvature density : ℝ)
    (h : accepts lo hi c d = true)
    (hlo : (lo : ℝ) ≤ N) (hhi : N ≤ (hi : ℝ))
    (hcurv : (c : ℝ) ≤ curvature) (hdens : density ≤ (d : ℝ)) :
    (3/200 : ℝ) < N*Real.sqrt N*curvature ∧ Real.sqrt N*density < 2 := by
  have hp : 0 < c ∧ 0 ≤ d ∧ (3/200 : ℚ)^2 < c^2*(lo : ℚ)^3 ∧
      d^2*(hi : ℚ) < 4 := of_decide_eq_true h
  obtain ⟨hc, hd, hc2, hd2⟩ := hp
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc2' : (3/200 : ℝ)^2 < (c : ℝ)^2*(lo : ℝ)^3 := by
    have h' : (((3/200 : ℚ)^2 : ℚ) : ℝ) < ((c^2*(lo : ℚ)^3 : ℚ) : ℝ) := by exact_mod_cast hc2
    simpa using h'
  have hd2' : (d : ℝ)^2*(hi : ℝ) < 4 := by exact_mod_cast hd2
  have hN : 0 ≤ N := (Nat.cast_nonneg lo).trans hlo
  have hs : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt N)^2 = N := Real.sq_sqrt hN
  have hpow : (lo : ℝ)^3 ≤ N^3 := by
    have ht := mul_nonneg (sub_nonneg.mpr hlo)
      (show 0 ≤ N^2 + N*(lo : ℝ) + (lo : ℝ)^2 by positivity)
    nlinarith only [ht]
  have hc3 := hc2'.trans_le (mul_le_mul_of_nonneg_left hpow (sq_nonneg (c : ℝ)))
  have hcSq : ((c : ℝ)*N*Real.sqrt N)^2 = (c : ℝ)^2*N^3 := by
    rw [mul_pow, mul_pow, hs2]
    ring
  have hcv : (3/200 : ℝ) < (c : ℝ)*N*Real.sqrt N := by
    by_contra! hh
    have ht := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ (3/200 : ℝ) + (c : ℝ)*N*Real.sqrt N by positivity)
    nlinarith only [ht, hcSq, hc3]
  have hd3 := (mul_le_mul_of_nonneg_left hhi (sq_nonneg (d : ℝ))).trans_lt hd2'
  have hdSq : ((d : ℝ)*Real.sqrt N)^2 = (d : ℝ)^2*N := by
    rw [mul_pow, hs2]
  have hdv : (d : ℝ)*Real.sqrt N < 2 := by
    by_contra! hh
    have ht := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ (d : ℝ)*Real.sqrt N + 2 by positivity)
    nlinarith only [ht, hdSq, hd3]
  constructor
  · calc
      (3/200 : ℝ) < N*Real.sqrt N*(c : ℝ) := by
        simpa only [mul_comm, mul_left_comm, mul_assoc] using hcv
      _ ≤ _ := mul_le_mul_of_nonneg_left hcurv (mul_nonneg hN hs)
  · calc
      Real.sqrt N*density ≤ Real.sqrt N*(d : ℝ) :=
        mul_le_mul_of_nonneg_left hdens hs
      _ < 2 := by simpa only [mul_comm] using hdv

/-- Exact rational acceptance of FIVE external fixed-point replays.
These are not a proof that the constants bound the source integrals. -/
def q80 : ℚ := (2 : ℚ)^80

theorem diagnostic_accepts :
    accepts 128 136 (80194284106800741336/q80) (140812313850499957357225/q80) = true ∧
    accepts 128 136 (139526544726493753884/q80) (139748593894785710836185/q80) = true ∧
    accepts 259 275 (74978520136247894587/q80) (101696297750675947842132/q80) = true ∧
    accepts 488 512 (30012111300571320566/q80) (74889319150335229833530/q80) = true ∧
    accepts 488 512 (35019080822942508339/q80) (75438820069846470987977/q80) = true := by
  norm_num [accepts, q80]

end Swarm.BBFM7.NecessaryPhaseMesh
