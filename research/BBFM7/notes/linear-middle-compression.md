# Compression after the cubic edge and linear central band

Issue: #1 (BBFM7). This is a conditional compression, not a terminal proof.

`Swarm.Contributions.BBFM7LinearMiddleCompression` combines two independently
kernel-checked unconditional regions:

* the uniform cubic edge `16*(k+2)^3 <= n` from
  `Swarm.BBFM7.UniformEdge.cubic_edge`;
* the linear-width central band `center n <= k + 2^r`, where
  `2^r <= n/2 < 2^(r+1)`, from
  `Swarm.BBFM7.CentralChord.linear_band_lc`.

The new endpoint

```lean
Swarm.BBFM7.LinearMiddleCompression.revisedConjecture7_of_remainingCubicMiddle
```

reduces the registered conjecture to strict-interior even indices satisfying
simultaneously

```text
2*m < 16*(k+2)^3
```

and either the finite initial range `m < 16` or

```text
k + 2^(Nat.log 2 m) < center (2*m).
```

Thus low-edge indices and a linearly widening band below the center no longer
belong to the terminal obstruction. The remaining middle region is still
nonempty and no slope-proximity or reverse-variation hypothesis is proved.
Small even parameters are retained explicitly because the central-band
induction starts at dyadic exponent `r >= 4`.

Local verification: `python3 scripts/check_research.py --base
origin/devin/1796034300-bbfm7-cubic-edge` passed: 3259-job build,
contribution replay, axiom/endpoint audit, `BBFM7: open`.
