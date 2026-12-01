# Central certificate interval coverage without derivatives

Root #1; task #178; related #162 section 7, #182, #184 and #188.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
This is a kernel-verified proof of the fine-mean overlap condition, not a completed central certificate or terminal proof.

## 1. Exact dyadic secant

Write p(x)=x/(1+x) and g(a,b)=a/b-1 for a>=b>0. Then
p(a)-p(b)=(a-b)/((1+a)(1+b)) <= g(a,b)/4 since
(1+a)(1+b)>=(1+b)^2>=4b. Also g(a^2,b^2)>=2g(a,b),
by the square of g(a,b).

Let F_s(z)=sum_{i<s} 2 floor(m/2^i) 2^i p(z^(2^i)).
This is the actual all-zero-lag fine mean in #162, not a fitted mean.
For every m,s and every z>=z'>0,

    0 <= F_s(z)-F_s(z') <= (m/2) g(z^(2^s),z'^(2^s)).

Proof by induction on s: it is true for the empty sum. The added
scale at s has coefficient 2 floor(m/2^s) 2^s <= 2m, so it
costs at most (m/2) g(a,b), where a=z^(2^s), b=z'^(2^s).
Together with the inductive estimate the cost is at most
m g(a,b) <= (m/2) g(a^2,b^2). Monotonicity of each term proves
the lower bound. This is uniform even when z,z' are irrational roots.

There is also an exact split at every cutoff s and further depth t:

    F_(s+t)(m,z) = F_s(m,z) + W F_t(floor(m/W), z^W), W=2^s,

by the identity floor(m/(W*2^i))=floor(floor(m/W)/2^i).
The Lean candidate is fineMean_split. No approximation to a fine mean
or derivative is needed.

## 2. Apply to actual certificate intervals

Set W=2^s, M=floor(m/W), y=z^W, y'=z'^W. Divide the secant by W.
Because m/W<M+1, the normalized change is at most
(M+1)(y-y')/(2y') for decreasing tilts. For certificate center shifts
c=xi_M-gamma and c'=xi'_M-gamma', the actual centers are
K=F_s(z)+W c, K'=F_s(z')+W c'. Hence

    |K-K'| <= W (|c-c'| + (M+1)(y-y')/(2y')).

The exact integer overlap test used in the #162 reproducer is therefore
sufficient, with no calculus assumption:

    8 |c-c'| n' + 4 (M+1)(n-n') <= (h8+h8') n'

where y=n/4096, y'=n'/4096, h8=8h, h8'=8h'.
It implies the actual distance is <=W(h+h'), hence the intervals
[K-hW,K+hW] and [K'-h'W,K'+h'W] overlap. The finite-chain proof
chain_covers applies even if centers or endpoints are not monotone:
if x is at or above the previous left endpoint, apply induction;
otherwise the preceding overlap puts x in the new interval.
It covers every real index between the final left endpoint and the
initial right endpoint, and in particular every integer index there.

## 3. A rational alternative to the final log test

At M>=256, the single exact integer test for a proposed y=n/q,

    n M^32 <= q (M-4)^32,

implies y <= (1-4/M)^32 <= exp(-128/M) by 1+x<=exp(x).
With W=2^s and M=floor(m/W), M W<=m gives
y<=exp(-128 W/m), and thus z=y^(1/W)<=exp(-128/m) by strict
monotonicity of positive integer powers. Combined with the exact
coarse split and the existing shoulder comparison this is sufficient
for the endpoint argument of #162. This is an optional alternative,
not a claim that the original logarithm check is invalid.

The following independent exact Fraction diagnostic checked the
rational power comparison on the 256 final tilt proposals given by
the reproducer's floating proposal formula. The actual inequalities
are checked exactly, but the floating choice of proposed numerator is
not a certified replay of the original accepted chains.

```python
from fractions import Fraction as F
from math import exp, floor
from random import Random
slack = []
for M in range(256,512):
    n = max(1536, floor(4096*exp(-132/M)))
    d = F(M-4,M)**32-F(n,4096)
    assert d > 0
    slack.append((d,M,n))
print("PASS",len(slack),"min",float(min(slack)[0]),min(slack)[1:])

rng = Random(137)
count = 0
for s in range(1,8):
    W = 2**s
    for _ in range(100):
        m = rng.randrange(256*W,512*W)
        b = F(rng.randrange(50,101),100)
        a = F(rng.randrange(int(b*100),101),100)
        def mu(z):
            return sum(2*(m//2**i)*2**i*z**(2**i)/(1+z**(2**i))
                       for i in range(s))
        assert 0 <= mu(a)-mu(b) <= F(m,2)*((a/b)**W-1)
        count += 1
print("PASS exact fine mean secant diagnostics",count)
```

Executed: 256 proposed endpoints PASS, minimum slack approximately
0.005353657629390476 at M=507,n=3157. 700 exact fine-mean cases PASS.
The proof above, not these tests, establishes the all-depth secant.

## 4. Verification boundary

Local lean/lake/elan/gh are absent, git ls-remote fails DNS. The
Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The #162 23508 proposed certificates still
need full kernel replay; no assertion that the finite arrays or
actual source curvature are verified by this PR. #178 and root #1
must stay open. Existing Lean and protected files untouched.
