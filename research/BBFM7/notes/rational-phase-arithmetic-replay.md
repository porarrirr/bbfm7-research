# Signed rational replay of the phase certificate arithmetic

Root #1; task #222; actual source: PR #160, research/BBFM7/notes/modulus-reweighted-phase-48-certificate.md (the C++ interval type, data(), and geom()). Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Scope and overlap

While working on #222, PR #224 independently submitted exp/log/sqrt/Taylor/atan primitives. This branch removes its overlapping elementary-function implementations and focuses on the arithmetic that connects independently certified transcendental leaves. The period reduction and monotonic small-angle branches are alternatives to the wide-angle/doubling and generic midpoint steps, not a replacement for the analytic phase inequalities. No source-level phase identity or distributional moment premise is claimed established by the arithmetic checker. See #208 for sign-aware inversion, #210/#211 for stochastic domination, and #224 for transcendental witnesses.

## Exact arithmetic checker

A Box is a pair of rationals. Its interpretation is lo <= x <= hi in the real field. The checker evaluates a fixed arithmetic expression over these real leaves. Each multiplication uses the minimum and maximum of all four endpoint products. This follows by two applications of monotonicity of multiplication, splitting the sign of the multiplier; no independent choice or correlation assumption enters the result. Reciprocal is permitted only if lo>0 or hi<0, and reverses endpoints. For a negative interval, the proof reduces to the positive case using negation. Powers with nonnegative base bounds use monotonicity. Squaring uses four-corner multiplication intersected with [0,infinity). Intersections are allowed only when both enclosures refer to the SAME actual real quantity; a bare numerical cap is not a proof.

Every round node provides a proposed rational output and checks that it contains the computed input enclosure. A false check rejects the entire expression, even if the final interval happens to be correct. Expr.sound proves by structural induction that a successful check encloses the literal real expression for every assignment of real leaves satisfying the input enclosures. Real values never appear in the executable checks. This is a candidate Lean proof of the arithmetic soundness layer, not an external floating-point trust assumption.

The actual modLower expression ((1-z)/(1+z))^2 is implemented and linked to its real formula. For z in [1/2,3/4], the exact arithmetic box is [1/49,1/9]. The actual capped geom branch uses mean=r(1-r^K)/(1-r) and second=r[(1+r)-((2K+1)-(2K-1)r)r^K]/(1-r)^2, with variance=max(0,second-mean^2). Each is represented by the executable arithmetic tree; the real-expression identities explicitly link to the original code. At r=1/2,K=2 the accepted exact boxes are mean=3/4 and variance=11/16. This only checks the arithmetic of that branch; the interpretation as moments of the required domination variables comes from the separate distributional proofs. The other geom branches, floor counts, full beta mesh and row/domain cover still need actual replay.

## Periodic reduction and the precise small-angle branches

Let p=314159265358979323846/10^20 and e=10^-20. Pinned mathlib proves p<pi<p+e. For rational q, integer k and |x-q|<=rad, set r=q-2kp. Then |(x-2k*pi)-r|<=rad+2|k|e. Sine and cosine are invariant under subtraction of 2k*pi and are 1-Lipschitz. Thus evaluating the small rational argument r gives a continuous whole-box error no larger than rad+2|k|e plus the independently verified Taylor error. At the largest phase angle x=512 (64*8), k=81 gives |r|<4 and 2|k|e<10^-17. A proof-producing certificate can suggest k; it does not have to trust a floating-point nearest-integer computation. No repeated angle-doubling error is incurred. For the C++ fast paths 0<=a<=x<=b<=1.5 (sine) and b<=3 (cosine), mathlib monotonicity and pi>3 establish the exact endpoint bounds, avoiding midpoint widening where the original certificate is tight.

## Diagnostics and status

Swarm/Contributions/BBFM7RationalTranscendental.lean contains namespace Swarm.BBFM7.RationalPhaseReplay, including Expr.sound, recip_sound, intersect_sound, periodic_box, sin_small_interval, cos_small_interval, geomMeanExpr_real, geomSecondExpr_real and closed check examples using ordinary decide. The file name reflects the initial scope; the final diff contains no independent exp/log/atan implementation. There is no change to protected source.

Local Python Fraction diagnostics (not Lean verification):
- 10,000 deterministic signed interval assignments using seed 160, rational endpoints with numerators -100..100, denominators 1..29, interior values chosen with weights k/100. Each checked four-corner multiplication, addition, nonnegative square and division when the denominator excludes zero.
- 702 capped moment formula checks for K=1..39 and r=j/20, j=1..18, against the exact finite tail sums sum_{i=1..K} r^i and sum_{i=1..K} (2i-1)r^i.
- Exact modLower, signed-product and large-angle checks.

All passed. The examples are not tests of every continuous phase cell and are not evidence of Lean elaboration. Local Lean/Lake/gh unavailable and direct git DNS failed; required python3 scripts/check_research.py --base origin/main and kernel audit could not be run locally. Board claim made through documented connector-equivalent comments. The module is a draft proof candidate until pinned Research CI succeeds and its axioms are audited.

Remaining: verify the actual rational transcendental leaf witnesses (#224), serialize/replay the actual arithmetic for all source-specific branches and 40,555 boxes, close the literal analytic and finite-bridge dependencies, and assemble the terminal theorem. Full exact rational powers may be expensive; bounded-size outward round nodes can support a compact power trace, which still needs to be generated and tested in Lean. No proof/refutation of BBFM.RevisedConjecture7 and no completed full-cell replay claimed. Keep #222 and #1 open.
