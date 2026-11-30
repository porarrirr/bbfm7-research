# BBFM7 synchronization reduction

## Result

`Swarm/Contributions/BBFM7SynchronizationReduction.lean` adds two kernel-checked reductions:

- `Swarm.BBFM7.evenLowerHalfSuffices`: the full conjecture follows from the coefficient inequalities on the lower half of every even numerator. The upper half and the zero tail are handled by the already proved symmetry and support theorems.
- `Swarm.BBFM7.largeSynchronizationSuffices`: the full conjecture follows from finite verification through the even index `2 * 48`, plus three large-index properties of the exact recurrence summands:
  1. log-concavity of `jump m * numB (2 * m)`;
  2. log-concavity of `(1 + X)^(2m+2) * (numB (m+1)).comp (X^2)`;
  3. their weak synchronization
     `a(k-1)b(k+1) + a(k+1)b(k-1) <= 2a(k)b(k)`.

The addition proof is the exact expansion of the squared middle coefficient; no synchronization or log-concavity hypothesis is hidden.

## Why this is the current obstruction

The exact recurrence writes the next even numerator as a sum of two nonnegative polynomials. Log-concavity is not closed under addition, even for symmetric unimodal sequences with a common center. Consequently, individual log-concavity of the recurrence summands is insufficient unless a cross-term inequality is also controlled.

The relevant literature is:

- Gross, Mansour, Tucker, and Wang: weak synchronization is sufficient for sums of log-concave sequences.
- Hu, Wang, Zhao, and Zhao, *Convolution preserves partial synchronicity of log-concave sequences*, MIA 20 (2017), 91-103: weak synchronization is not generally preserved by convolution, but the stronger partial synchronization relation is.

This distinction matters here because both recurrence summands are obtained by convolution/refinement operations. A terminal proof likely needs either a partial-synchronization invariant or a different quantitative cross-term invariant. The scan evidence in `research/BBFM7/notes/initial-scan.md` supports the conjecture but is not a proof.

## Remaining concrete gaps

1. Formalize finite exact certificates for the small even indices needed by `hsmall`.
2. Prove or circumvent large-index log-concavity of the geometric recurrence summand. `BBFM.Binary.GeometricLC.geometric_source_logconcave` reduces this to log-concavity of the residual, so a simultaneous induction may be needed.
3. Use the already formalized refinement/power-concavity chain, especially `BinaryResearch.source_smoothing_powerConcave`, for the refined summand.
4. Prove a cross-term invariant strong enough to survive the recurrence. Weak synchronization alone is not preserved by arbitrary convolution; partial synchronization is the documented candidate.

## Local verification in this session

`lake env leanchecker Swarm.Contributions.BBFM7Reduction Swarm.Contributions.BBFM7SynchronizationReduction` completed successfully, and `python3 scripts/check_research.py --base origin/main --source-only` passed. The full prescribed build remains blocked by the independently reported protected denominator memory failure (#17); the contribution itself was additionally compiled directly with `lake env lean -M32768` after kernel-building those protected dependencies with the same explicit memory limit.
