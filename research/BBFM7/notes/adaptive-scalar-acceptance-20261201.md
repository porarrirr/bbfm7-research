# Exact adaptive large-shift scalar acceptance

Refs #228, #442, #507, #508, #512, #521, #524, #519. Claim 7312857813.

The physical cells are exactly the ten #507 cells: endpoints
[0,4,9,19,41,56,66,75,83,90,96]/288 and moment witness numerators
[284,393,396,344,408,406,381,367,360,358]/1000. No new partition.

The table in BBFM7AdaptivePolarScalarData gives rational bounds on the
physical count n, its square root, the normalized variance vl,vu, cubic
cost j3, quartic cost q4, twice the #508 reserve r, and the root variance
coefficient root. The original #507 rounded row definitions are used to
construct these values. The #524 cubic aggregate is rounded up one more
time to 10^-6; the quartic aggregate is twice the #507 C4, including its
pad, rounded up to 10^-6. The reserve is the downward-rounded #521
twoLayerLower. The count lower bound is rounded down to 10^-6. The
normalized high-arc coefficient retains the conservative root-2/n of
#507; it therefore also pays the sharper root-1/N of #479.

Let N=m*z, V the literal variance, J the literal cubic budget, Q the
literal quartic budget, R the #508 reserve, and rootRate=m*v(z).
The candidate normalized theorem proves all the #479 low-phase
coefficient comparisons and the required middle-arc rate from
n<=N, N*vl<=V<=N*vu, 0<=J<=N*j3, Q<=N*q4,
N*r<=2*R, and N*root<=rootRate. These are intended to be supplied by
the existing source/physical lemmas, not assumed in the final LC result.

For the scalar formula the Gaussian even moments use pi<22/7 (from
pi<3.1416), and the exponential tails use the elementary
exp(-x)<=1/(1+x/32)^32 for x>=0. This reuses #506's analytic method and
the #479 closedTail/closedEven formulas, on the original #507 mesh.
The exact directed rational diagnostic was executed using BigInt
fractions, including integer square roots. The downward-rounded
margins (denominator 10^6) are:
[517628,283821,263514,226057,210162,218662,209577,203548,207459,221401].
All are greater than 1/5, with the #479 1/50000 high-arc payment already
included. The minimum of these directed floor witnesses is 203548/10^6.
These are external arithmetic diagnostics, not kernel results.

The candidate finite rational Cert has 47 fields for each cell, with
each field proved separately using the ordinary kernel decision tactic.
The real proof transports them with exact_mod_cast. No external
acceptance predicate is assumed. The source-cap table correspondence
to #524 and #521 and the application to the actual signed phase and
source_lc_of_polar_scalar still require Lean verification. This is not
an unconditional coefficient theorem.

Local Lean/Lake/gh unavailable (checked via command -v), direct GitHub
DNS resolution failed. Mandatory local verification could not run.
No protected sources changed. Exact-head Research CI required.
