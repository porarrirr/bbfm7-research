# Concrete grouped Lean replay and reference completeness

Refs #1, #178, #252, #345, #362, #363, #367, #370.

This change implements the executable packed checker on the literal #362
witness lists (no newly searched witnesses), and closes the *logical interface*
between a sound optimized all-coefficient lower envelope and #367's reference
acceptance. This is a proof candidate pending Research CI.

## Concrete scheduler and engine

Tasks are pairs (M,index into concreteRow M), not externally supplied
coefficient data. Stable binary partition by the tilt numerator visits each
task at most 13 times. The theorem schedule_covers shows no task can disappear
when partitioned; packedFull_at extracts acceptance for the actual row and
witness. Each nonempty tilt group constructs a common maximal-row dyadic table,
with one child table per depth, exact gcd-reduced homogeneous masses, positive
packed Bernoulli factors, floor-rounded mixture weights, and a reversed
33-prefix tail chain. The guard uses only Nat operations, testing both
subtractions explicitly, so a truncated negative integer cannot be accepted.
Moment sums for the signed quadratic are computed by doubling.

Parsed all 16 witness modules at #362 commit 312d5ac0de473e29e0a004e8f0a65203c4387c68:
256 rows, 6469 witnesses, 1270 distinct tilt numerators, 213477 prefix checks.
A per-witness table would perform 2445189 top-level row steps; the grouped
table performs 508652 (79.2% fewer, not a measured kernel speedup). Largest
group: n=4096, all 256 rows; next n=4085, 47 rows. All B between 65536 and
40316114095 inclusive.

Independent exact BigInt diagnostic of this implementation's carry-product
homogeneous masses (rather than the geometric quotient) and natural guard
algebra: M=256, n=2445, all 33 prefixes pass, max deficit 29314/2^80;
M=511, n=3163, all 33 prefixes pass, max deficit 86935/2^80. The test read the
literal last witness in each #362 row. No floating-point coefficient or
curvature arithmetic. Separately #370 reports all 1270 groups and 213477
prefix guards passed using GMP with the equivalent homogeneous recurrence;
do not confuse that external result with Lean verification.

## Exact converse

For the actual prefix A=tiltedPoly(prefixNumerator(a+d,a),n/4096), the
source-linked reference integer weights are exactly
w_j=4096^D coeffZ(A,j), with zero extension. Their mass is
4096^D polyMass(A)>0. Multiplying an actual real lower envelope by
4096^D*2^60 therefore yields every signed integer comparison required by
the reference Boolean. referenceCheck_complete uses these identities
and the checked finite range without evaluating the reference Boolean.

packed_sound_of_envelopes supplies the exact contract for every accepted
optimized prefix. fullReplay_of_packed transports the actual finite
schedule to #367 fullReplay. The remaining obligations are the literal
source/table lower-polynomial invariant, guard digit and missing-mass
semantics of packedGuard (coordinate with #370 and the active #178 claims),
and the concrete kernel equality packedFull=true. No external execution
result is used as a theorem premise or substituted for those obligations.

## Verification boundary

Parent #367 pinned 9759647ea866a0dcf782f857996e74c9f51daf73, which depends
on #362 and CI-successful #345 da05c19 and #252. Parent #367 and #362 CI
were still running on inspection. Only new contribution files and this
note. Local Lean/Lake/gh absent and direct Git DNS blocked. Mandatory
check_research.py cannot be executed locally. Await pinned Research CI
and independent review. Do not merge or close #178/#1 before verified.
