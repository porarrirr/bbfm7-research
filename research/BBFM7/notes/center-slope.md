# Reflected-center case of the mixed slope obstruction

Root #1. Status: kernel-checked reduction, not a terminal proof.

`Swarm/Contributions/BBFM7CenterSlope.lean` proves the mixed slope-proximity
inequality unconditionally at the reflected center of the two literal recurrence
summands.  Both summands have the same symmetric center.  At that index the two
slope-discrepancy factors are negatives of one another, so their product is
nonpositive, while local log-concavity of the smoothing summand at the center
follows from shape alone.

The endpoint

```lean
Swarm.BBFM7.CenterSlope.revisedConjecture7_of_interiorNegativeVariation_and_strictSlope
```

therefore compresses the current quantitative inputs to:

1. interior negative reverse-Bernoulli variation of the corrected source
   (`1 ≤ k`; the boundary case is proved in
   `BBFM7VariationBoundary.lean`); and
2. mixed slope proximity only at strict lower-interior indices
   `k < center (2*m)`.

This composition integrates the boundary and reflected-center cases on current
`main`.  It does not prove either remaining quantitative family and does not
add the terminal theorem `Swarm.Results.BBFM7.proof`.

Local command:

```sh
lake env lean -M6144 -DwarningAsError=true Swarm/Contributions/BBFM7CenterSlope.lean
```

The printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
