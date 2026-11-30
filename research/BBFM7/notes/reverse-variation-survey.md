# Reverse-variation experiments for BBFM7

Date: 2026-11-30
Branch evidence: `devin/1796039327-bbfm7-terminal-structural`

## Reduction being tested

`Swarm.Contributions.BBFM7VariationSlopeReduction.revisedConjecture7_of_variation_and_slope`
reduces the terminal conjecture to two quantitative statements.  The first is
the reverse-Bernoulli variation budget for

```text
P = (1+X) * residual (2*m)
```

with parameter `p = 4*(m+1)-2` in the notation of the reduction.  The forcing
sequence is

```text
gap(k) = P[k] - envelope(p,P[k],P[k+1]) - envelope(p,P[k-1],P[k])
```

and the required estimate is that the absolute variation of its second
difference up to `k` is at most `2*gap(k)+Δgap(k)` on the lower half.

## Floating-point reconnaissance

Using exact integer coefficients converted only afterward to floating point,
the budget was tested at `m = 10,20,30,50` on the lower half:

```text
m=10: 2 violations, both near the center (k=11,12)
m=20: 0 violations
m=30: 0 violations
m=50: 0 violations
```

The minimum sampled lower-half gap was positive throughout:

```text
m=10: min gap ≈ 1.6476654981456083
m=20: min gap ≈ 3.338734852807889
m=30: min gap ≈ 6.048313874570482
m=50: min gap ≈ 16.44827419349508
```

and the central gap grows extremely rapidly.  For example, at `m=50` the last
sampled central gap was approximately `9.418977024468454e23`.

This is not a proof and floating point is unsuitable as evidence for the
terminal theorem.  It is nevertheless useful negative/positive reconnaissance:
the reverse-Bernoulli budget is not obviously impossible, and after the early
range it appears to hold with rapidly increasing central slack.  The small
`m=10` violations are inside the finite certificate range and therefore do not
obstruct an asymptotic induction beginning at `m=50`.

## Mathematical interpretation

The experiment suggests a sharper invariant than plain power-concavity: the
corrected source is sufficiently steep that subtracting adjacent harmonic-mean
envelopes still leaves a positive, low-variation sequence.  This is closely
related to the already formalized quantitative central-slope invariant used in
the unimodality proof.  The missing step is a recurrence-level transfer theorem
showing that binomial smoothing preserves this variation budget strongly enough
to absorb the signed geometric correction.

A plausible proof decomposition is:

1. prove a clean variation budget for the pure binomially smoothed half-size
   numerator;
2. bound the additional variation introduced by the sparse geometric summand;
3. use the signed correction's support (it vanishes below the old center) and
   the exponential central slope to absorb its boundary effect;
4. combine the resulting first-residual PC with the existing geometric transfer
   and relative-slope obstruction.

The separate slope-proximity obstruction remains untouched by these experiments.

## Exact reproduction sketch

The coefficients were computed from the exact recurrence

```text
numB(2m+2) = jump(m) numB(2m) + (1+x)^(2m+2) numB(m+1)(x^2)
```

then the central signed monomial was subtracted and exact division by `1+x`
was performed by solving the recurrence `s[k]+s[k-1]=P[k]` in integer
arithmetic.  No Lean or audit-facing code is included here.
