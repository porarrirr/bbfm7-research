# Completed external runs and proposed all-row coverage (2026-11-30 UTC)

**Status: mathematical proof candidate with external certificates, NOT a Lean proof of BBFM.RevisedConjecture7.** No terminal theorem is present. The independent pending analytic results must be reviewed and formalized, even if their helper modules pass CI.

## Completed runs on this branch

All three interval sweeps returned exit status 0 with every batch PASS. The following are displayed rounded extrema, not exact real endpoints; use the conservative thresholds .015 and 2.

| Range | Row threshold | Batches | Continuous cells | minimum scaled curvature lower | maximum scaled density upper |
| --- | --- | --- | --- | --- | --- |
| 48 <= N <= 512 | 524288 | 32 | 9088 | 0.0420229764603 | 1.39895185706 |
| 4 <= N <= 48 | 8192 | 32 | 31467 | 0.161387046851 | 1.52143046524 |
| 48 <= N <= 512 | 8192 | 32 | 9088 | 0.0353913117395 | 1.4317080549 |

The second and third sweeps together enclose 40555 cells for the reduced row threshold. See exact-conditional-suffix-4.md and exact-conditional-suffix-reproducer.md. The conditional suffix construction gives a direct independent approach to the shoulder; the lower cutoff for the modulus-reweighted phase bound permits use of the independently posted central candidate #162 already at m>=8192.

The shift-only finite bridge ran to completion with the source in shift-stream-finite-bridge.md and command `./finite_bridge 8191 2`. Final output:

```
m=7936 c=96512 depth=31747 tests=377817211 seconds=163.57
m=8064 c=97536 depth=32257 tests=390220987 seconds=165.22
m=8191 c=98305 depth=32751 tests=402657275 seconds=166.84
PASS m=3..8191 tests=402657275 maxdepth=32751
```

This is external unsigned integer arithmetic with an explicit one-sided error proof, not a floating-point sign test, and covers every original source row n=6..16383 after symmetry and odd/even reduction. It does not make a Lean kernel claim.

## How the proposed proof could cover every row

For m>=8192 use the following independent proof candidates for the literal core C_m, not an induction hypothesis about previous rows.

1. The quadratic edge and large/moderate tilt bridge #158 (and its dependencies #142/#143/#147/#148/#149) covers the outer prefix and reaches the shifted N=384 saddle `mu(384/m)-5m/384`, with relative margin >=1/(60m^2) or the stronger edge margin. In particular the small k=1..10 cubic edge is from #148, k=11..29 from #158; k=0 is automatic. The proof of coverage is stated in section 7 of the #158 note, not in its Lean helper.
2. This branch at the reduced cutoff covers the continuous shifted saddle map from N=512 to 48, shift 3/lambda; the N=512 endpoint is below the N=384 endpoint from #149, by the explicit variance comparison in the first note. The N=128 point `mu(128/m)-3m/128` is above the lower endpoint `mu(128/m)-5m/128` of #162. Thus it overlaps #162. The conditional suffix at N=4..48 provides independent additional inward coverage, but is not needed for this particular combination.
3. #162 states the central proof candidate for m>=2048, from that endpoint to the center of C_m, with relative margin >=1/(2^31*m^2). Symmetry supplies the opposite half. Each saddle map is continuous, so overlapping real ranges cover integer positions, rather than relying on a grid of sampled k.
4. If these candidates are all correct, take the integer M=2^31*m^2. Then the global Margin M (intCoeff (core m)) of #86 follows from the weakest relative margin, with zero extension handled by interval positivity. The required absorption budget 8*M<=b(2*m) also holds at this row threshold: using b(0)=1, b(2m)=b(2(m-1))+b(m), and b(2q+1)=b(2q), the external exact recurrence yields b(16384)=27893897106768940836. This exceeds 8*2^31*32767^2=18445618190982578176. Monotonicity gives the entire range 8192<=m<32768. For m>=32768, let q=floor(m/4)>=8192, q>=m/5. By #86 lemma b_quarter_lower, b(2m)>=(floor(m/2)+1)*b(floor(m/2))>=(floor(m/2)+1)*b(2q). Strong induction gives b(2q)>=8*2^31*q^2; the factor floor(m/2)+1>=25 pays the ratio m^2/q^2. The base value can be reproduced with Python: `a=[1]; for m in range(1,8193): a.append(a[-1]+a[m//2])` (put the for on its own line); the last entry is b(16384). This budget argument is mathematical, not a new compiled Lean lemma.
5. The finite bridge above supplies the source CoeffLogConcave premise for all m<=8191 in PositiveCoreMarginObstruction. Applying #86 theorem correctedBinaryLogConcavity_of_positiveCoreMargin with N=8191 would then give the exact original target.

This is a proposed complete domain partition at paper level. It is NOT a claim that all the independent analytic lemmas have been checked, nor that the floating/MPFR certificates are kernel proofs. The finite bridge uses only integer arithmetic but its recurrence and checker still need a Lean soundness theorem and kernel-compatible certificate. The earlier central minimum-over-conditional-laws exploration did not close, and is superseded for this combination by #162's different transport method.

## Lean status and next steps

The branch has only the scalar and finite weighted Lean helpers in BBFM7ModulusPhase.lean. The first CI failed on unused hypotheses treated as errors; the proofs elaborated and printed standard axioms. These hypotheses were removed in 734989e. Subsequent notes-only commits supersede that head. Local lean/lake/gh were absent and direct git failed DNS, so the required local pinned check could not run; connector equivalents were used for branch, claim, commits and draft PR. Protected files are unchanged. Do not merge or close #1 based on this note.

Next: integrate the actually verified positive-core and two-level path lemmas, formally prove the interval and stochastic enclosures and audit the independent central/edge candidates, then kernel-check the shift-only certificate soundness and its finite base. Only after the resulting literal theorem is compiled and audited may the root target be considered proved. Do not use native proof shortcuts.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3358 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
