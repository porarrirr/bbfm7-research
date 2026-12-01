# Finite exact-moment tail replacement for the signed phase certificate

Refs #1, #160, #201/#202, #210/#211. Claim 7295895371.
Status: mathematical derivation and uncompiled Lean candidate, not a terminal theorem.

## Missing step and scope

The #160 certificate's geom(r,K) uses capped geometric moments for K<4096, a deterministic cap if r>=.99, and the untruncated geometric moments r/(1-r), r/(1-r)^2 for K>=4096 and r<.99. The finite adaptive-source comparisons in #210/#211 do not yet justify that final branch. Bounding the mean and variance separately does not suffice for a signed centered square: changing the mean can decrease the squared displacement. We avoid both this logical shortcut and any infinite geometric law or convergence lemma.

## Exact finite replacement

Let 0<=r<1 and K be any natural number, with no requirement K>=4096.
For the capped law, atoms e=0,...,K-1 have mass (1-r)r^e and the atom K has mass r^K. Replace just the last atom by

* K with mass r^K/(1+r);
* K+(1+r)/(1-r) with mass r^(K+1)/(1+r).

All other atoms stay the same. This is a finite probability distribution; the two masses sum to r^K, and both positions are at least K. Thus its expectation dominates the capped law for EVERY increasing real payoff, without claiming that it dominates the genuinely unbounded geometric distribution. The nonintegral atom is allowed: only the reference payoff uses it; literal source lags remain integer.

For K=0 the new random variable has mean r/(1-r), second raw moment r(1+r)/(1-r)^2, and variance r/(1-r)^2. For K+1 the law is obtained by selecting 0 with probability 1-r and 1+Y_K with probability r. The exact moment recurrence is

  mu' = r(1+mu),
  variance' = r variance + r(1-r)(1+mu)^2.

Substituting the above mean and variance leaves both unchanged. Thus for EVERY K the finite surrogate has exactly the nontruncated geometric moments used by geom(). No asymptotic error, infinite sum, external arithmetic or new axiom is needed. At r=1 keep the capped law; it is deterministic, as in #160. When the certificate chooses a deterministic cap for an actual ratio r>=.99, use the reference ratio 1, not the original ratio.

More generally E[A+(a+cY)^2] = A+(a+c mu)^2+c^2 variance for arbitrary real A,a,c. The finite recursion proves this identity without any monotonicity assumption on the square itself.

## Mixed arbitrary-depth signed phase estimate

Use the exact capped geometric stochastic comparison of #210/#211 first, for the increasing envelope F(y)=max(h^2,(max(0,y)-h)^2), not for the signed square. Replace any subset of the independent reference innovation laws by the finite surrogate, selected by the same box-dependent flags as the certificate. For each coordinate the remaining value function is increasing in its current lag upper bound and accumulated weighted sum, because all phase-charge coefficients b_i are nonnegative. Induction then shows the reference expectation of F only increases under these replacements.

The reference recursion is p'=(p+e+1)/2 and x'=x+b_i(p+e). Define backward coefficients C_i=b_i+C_(i+1)/2, offsets O_i=O_(i+1)+C_(i+1)/2+C_i mu_i, and variances V_i=V_(i+1)+C_i^2 variance_i, with zero terminal values. Independent reference stages give the exact affine-square expectation A+(x-h+C_i p+O_i)^2+V_i. The second-moment calculation is a finite nested application of the affine-square identity, not an independence assertion about source lags.

On nonnegative y, F(y)<=h^2+(y-h)^2. Therefore the existing capped comparison followed by finite mixed replacement and this identity gives the original #160 signed phase upper bound with precisely the same means and variances, including the nontruncated branches. No substitution of separately larger moments into a nonmonotone expression is used. Other interval enclosures, omitted fine/high budgets and actual certificate replay are separate obligations.

## Lean interface and checks

New module Swarm/Contributions/BBFM7FiniteGeometricTail.lean, namespace Swarm.BBFM7.FiniteGeometricTail. Important theorem candidates:

- capped_sum: exact sum identity with the geoPay law of #211;
- stagePay_dominates: every monotone payoff, finite replacement;
- full_moments and full_square: exact untruncated moments for every cap;
- lagPay_dominates and lagPay_square: mixed arbitrary-depth reference;
- capped_signed_upper: the signed-envelope upper bound expressed in mixed moments.

The module is independent of pending #210/#211's elaboration; after those source lemmas pass, capped_sum identifies the one-step law, and recursion identifies the all-capped lagPay with their refLagPay. Their actual_lag_compare with signedPay then feeds capped_signed_upper. It does not claim to prove their actual source comparison afresh. Capped moment recurrences agree with their closed formulas; the latter are not duplicated here.

Independent exact Fraction diagnostics passed 49 single-stage checks including K=4096, r=.989, and 60 mixed-stage signed-payoff/moment checks (including a deterministic r=1 stage). The tests are sanity checks, not a substitute for Lean. To reproduce single-stage exact moments:

```python
from fractions import Fraction as Q
for r in map(Q, ['0','.1','.5','.51','.9','.98','.989']):
    for K in [0,1,2,7,33,128,4096]:
        ds=[(Q(i),(1-r)*r**i) for i in range(K)]
        ds += [(Q(K),r**K/(1+r)),
               (K+(1+r)/(1-r),r**(K+1)/(1+r))]
        assert sum(w for x,w in ds)==1
        mu=sum(w*x for x,w in ds)
        var=sum(w*(x-mu)**2 for x,w in ds)
        assert mu==r/(1-r) and var==r/(1-r)**2
print('PASS 49')
```

## Environment / verification

Read AGENTS.md, registry, brief, main 076a1cd, open issues/claims and open PRs, latest main and PR CI, and the actual #160 and #211 code. Main Research verification 46404904383 succeeded but no terminal theorem exists. Local lean/lake/elan/gh absent, git DNS resolution failed. Used the connector-equivalent board claim and branch writes; the required local python3 scripts/check_research.py --base origin/main was not run. Request pinned Research CI; kernel verification and independent review are still needed. Only new module and note added; no protected edits or placeholders, native shortcuts or extra axioms. Keep #202 and #1 open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
