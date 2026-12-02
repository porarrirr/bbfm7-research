import Swarm.Contributions.BBFM7LazyCarryBitReplay

namespace Swarm.BBFM7.LazyCarry.BitReplay

open BinaryCertificate
open Swarm.BBFM7Structural (CoefficientLC)

private def cutUpperTerm (m i : ℕ) : ℕ :=
  let a := 128 * 2^i
  (12 * (m / 2^i) * 2^i * m^3) /
    (12*m^3 + 6*m^2*a + 3*m*a^2 + a^3) + 1

/-- The executable part of #439's `TerminalCutAudit.finiteCut`. Its unfolded
expression is identical to the cutoff in the coverage assembly. -/
def finiteCut (m : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (Nat.log 2 m + 1), cutUpperTerm m i) - (5*m/128)

/-- Check centers 1 through `cutoff - 1`, retaining digits 0 through
`cutoff` when the cutoff is positive. -/
def checkBelow (p N cutoff mass word : ℕ) : Bool :=
  let count := cutoff - 1
  let t := count.log2 + 1
  decide (mass < (1 <<< p) ∧ count + 2 ≤ N ∧ count ≤ 2^t) &&
    bitTree p t count (clip (p*(count+2)) word)

theorem checkBelow_sound (m p N cutoff : ℕ)
    (h : checkBelow p N cutoff (packedEven m 1)
      (packedEven m (2^p) % (2^p)^N) = true)
    (k : ℕ) (hk : 1 ≤ k) (hcut : k < cutoff) :
    CoefficientLC (numB (2*m)) k := by
  let b : ℕ := 2^p
  let count := cutoff - 1
  let t := count.log2 + 1
  have hr : (decide (packedEven m 1 < b ∧ count + 2 ≤ N ∧ count ≤ 2^t) &&
      WholewordFinite.checkTree b t count (packedEven m b % b^N % b^(count+2))) =
      true := by
    simpa only [checkBelow, bitTree_eq, ← checkTree_eq_exact, clip_eq,
      Nat.shiftLeft_eq, Nat.one_mul, pow_mul] using h
  have hparts := Bool.and_eq_true_iff.mp hr
  obtain ⟨hmass, hN, hcap⟩ := of_decide_eq_true hparts.1
  have htree := hparts.2
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow b hN)] at htree
  have hj : k - 1 < count := by dsimp [count]; omega
  have hleft : k - 1 < count + 2 := by omega
  have hmid : k < count + 2 := by omega
  have hright : k + 1 < count + 2 := by omega
  have hd := WholewordFinite.checkTree_sound b t count _ hcap htree (k-1) hj
  rw [show k-1+1=k by omega, show k-1+2=k+1 by omega,
    WholewordFinite.digit_mod b _ _ _ hleft, WholewordFinite.digit_mod b _ _ _ hmid,
    WholewordFinite.digit_mod b _ _ _ hright] at hd
  have hz : (WholewordFinite.digit b (packedEven m b) (k-1) : ℤ) *
      (WholewordFinite.digit b (packedEven m b) (k+1) : ℤ) ≤
        (WholewordFinite.digit b (packedEven m b) k : ℤ)^2 := by
    exact_mod_cast hd
  rw [WholewordFinite.source_digit m b (k-1) hmass,
    WholewordFinite.source_digit m b (k+1) hmass,
    WholewordFinite.source_digit m b k hmass] at hz
  exact hz

def replayBelow (cutoff : ℕ → ℕ) (p N : ℕ) : ℕ → ℕ → Stream → Stream → Bool
  | 0, _, _, _ => true
  | n+1, m, ms, vs =>
    let ms' := ms.step 1 0 m
    let vs' := step p (p*N) m vs
    checkBelow p N (cutoff (m+1)) ms'.root vs'.root &&
      replayBelow cutoff p N n (m+1) ms' vs'

theorem replayBelow_sound (cutoff : ℕ → ℕ) (p N n m : ℕ) (ms vs : Stream)
    (hm : ms.Rep 1 0 m) (hv : vs.Rep (2^p) ((2^p)^N) m)
    (hmc : m+n < 2^ms.cache.length) (hvc : m+n < 2^vs.cache.length)
    (h : replayBelow cutoff p N n m ms vs = true)
    (j k : ℕ) (hlo : m < j) (hhi : j ≤ m+n) (hk : 1 ≤ k) (hcut : k < cutoff j) :
    CoefficientLC (numB (2*j)) k := by
  induction n generalizing m ms vs with
  | zero => omega
  | succ n ih =>
    let ms' := ms.step 1 0 m
    let vs' := step p (p*N) m vs
    have hm' : ms'.Rep 1 0 (m+1) := ms.step_rep 1 0 m hm (by omega)
    have hv' : vs'.Rep (2^p) ((2^p)^N) (m+1) := by
      dsimp only [vs']
      rw [step_eq, pow_mul]
      exact vs.step_rep (2^p) ((2^p)^N) m hv (by omega)
    have hmc' : m+1+n < 2^ms'.cache.length := by
      dsimp only [ms']
      rw [Stream.step_length]
      omega
    have hvc' : m+1+n < 2^vs'.cache.length := by
      dsimp only [vs']
      rw [step_eq, Stream.step_length]
      omega
    change (checkBelow p N (cutoff (m+1)) ms'.root vs'.root &&
      replayBelow cutoff p N n (m+1) ms' vs') = true at h
    have hp := Bool.and_eq_true_iff.mp h
    by_cases hj : j = m+1
    · subst j
      have hr := hp.1
      rw [hm'.1, Nat.mod_zero, hv'.1] at hr
      exact checkBelow_sound (m+1) p N _ hr k hk hcut
    · exact ih (m+1) ms' vs' hm' hv' hmc' hvc' hp.2 (by omega) (by omega)

def rangeBelow (cutoff : ℕ → ℕ) (lo hi p N d : ℕ) : Bool :=
  let ms := advance 1 0 lo 0 (Stream.start 1 0 d)
  let vs := advanceBits p (p*N) lo 0 (Stream.start (1 <<< p) (1 <<< (p*N)) d)
  replayBelow cutoff p N (hi-lo) lo ms vs

theorem rangeBelow_sound {cutoff : ℕ → ℕ} {lo hi p N d : ℕ}
    (hcap : hi < 2^d) (h : rangeBelow cutoff lo hi p N d = true)
    (m k : ℕ) (hlo : lo < m) (hhi : m ≤ hi) (hk : 1 ≤ k) (hcut : k < cutoff m) :
    CoefficientLC (numB (2*m)) k := by
  let b : ℕ := 2^p
  let ms := advance 1 0 lo 0 (Stream.start 1 0 d)
  let vs := advance b (b^N) lo 0 (Stream.start b (b^N) d)
  have hstart : lo < 2^d := by omega
  have hms : ms.Rep 1 0 lo := by
    simpa only [Nat.zero_add] using advance_rep 1 0 lo 0 (Stream.start 1 0 d)
      (Stream.start_rep 1 0 d) (by simpa [Stream.start, initial_length] using hstart)
  have hvs : vs.Rep b (b^N) lo := by
    simpa only [Nat.zero_add] using advance_rep b (b^N) lo 0 (Stream.start b (b^N) d)
      (Stream.start_rep b (b^N) d) (by simpa [Stream.start, initial_length] using hstart)
  have hml : ms.cache.length = d := by simp [ms, advance_length, Stream.start, initial_length]
  have hvl : vs.cache.length = d := by simp [vs, advance_length, Stream.start, initial_length]
  have he : lo + (hi-lo) = hi := by omega
  have hr : replayBelow cutoff p N (hi-lo) lo ms vs = true := by
    simpa only [rangeBelow, advanceBits_eq, Nat.shiftLeft_eq, Nat.one_mul, pow_mul] using h
  exact replayBelow_sound cutoff p N (hi-lo) lo ms vs hms hvs
    (by rwa [hml, he]) (by rwa [hvl, he]) hr m k hlo (by rwa [he]) hk hcut

end Swarm.BBFM7.LazyCarry.BitReplay
