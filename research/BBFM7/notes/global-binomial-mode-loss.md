# Exact all-index biased-binomial mode loss

Root #1, task #191, dependencies #172/#167. This is a candidate Lean discharge of a missing analytic inequality in #172, not a proof of the source-level region or terminal conjecture. The branch is based on the CI-successful #172 head 052f1a5449173319d0b26597f54d452c6b295bc9 (Research run 46466403134). The existing interior score/envelope are not changed. Source path laws and lag moments are separate #176/#180/#186; central certificate and overlap work are #182/#184/#188.

## Exact proof

For K>0, 0<p<1, define B(t)=choose(K,t)p^t(1-p)^(K-t) on the support, zero elsewhere (integer t). Write q=1-p, s=(K+1)p, A=Kpq, a=floor(s), M=B(a). The two one-trial identities (all integer j) are

    (n+1)p b_n(j)=(j+1)b_(n+1)(j+1),
    (n+1)q b_n(j)=(n+1-j)b_(n+1)(j).

For j=-1 the first has zero multiplier on the right; for j outside the support the zero binomial convention supplies the other cases. Subtracting the appropriately scaled identities proves

    (j+1)q B(j+1)=(K-j)p B(j).

For j>=a, rearrange this to
    (j+1)q [B(j)-B(j+1)]=(j+1-s)B(j).
The right side is nonnegative and the denominator is >=A. Thus B(j+1)<=B(j). Inductively B(j)<=M and
    A[B(j)-B(j+1)]<=M(j+1-s).

For j<=a, the other rearrangement gives
    (K+1-j)p [B(j)-B(j-1)]=(s-j)B(j).
The denominator is >=A again. Hence B(j-1)<=B(j) and
    A[B(j)-B(j-1)]<=M(s-j).

Unlike an interior ratio proof, this never divides by the binomial mass. It is valid even beyond the support. The squared potential Q(t)=(t-s+1/2)^2 has exact increments Q(j+1)-Q(j)=2(j+1-s) and Q(j-1)-Q(j)=2(s-j). Starting from zero loss at the mode and summing each direction gives

    B(t)<=M,
    2A(M-B(t))<=M Q(t)

for **every integer t**. This proves the global mode-loss assumed by the score_envelope theorem in #172, with no asymptotic approximation, numerical grid or mode premise. In particular, induction works across a tied pair of modes without any strict-ratio assumption.

Apply the two trial identities twice (including exterior indices) with t=j+1 and B=b_(n+2). For T=(n+2)(n+1)p^2 q^2, A=(n+2)pq, v=1-2p and u=t-((n+1)p+1/2),

    T [2 b_n(j)-b_n(j-1)-b_n(j+1)] = B(t)(A+v^2/4-u^2).

The three multipliers are t(t-1)q^2, 2t(n+2-t)pq, and (n+2-t)(n+1-t)p^2; cancellation gives the quadratic. The preceding mode-loss uses t-s+1/2=u+v. Combining it with the verified signed score_envelope of #172 gives, for all integer j and 0<p<=1/2, A>=4,

    T [2 b_n(j)-b_n(j-1)-b_n(j+1)]
        >= M [A-3u^2/2-vu-v^2/2].

The sign change is important: on negative score, B<=M is the appropriate inequality, while on positive score it is the lower mode-loss. Summing this inequality with arbitrary nonnegative finite residual weights proves the signed transport without restricting residual positions to the binomial support. In #172, the residual position is j=k-R on a good actual dyadic path. This eliminates the previously unproved global binomial mode-loss and endpoint issues in that step; it does **not** discharge the extraction, source moment, or scalar budgets on the actual path law.

## Candidate Lean declarations

In Swarm/Contributions/BBFM7GlobalBinomialModeLoss.lean:
- up, down, adjacent: literal biased binomial identities
- mode_loss, floor_mode_loss: global maximum and loss, no assumed mode property
- exact_score_all: zero-extended score
- global_signed_score: literal signed lower envelope
- finite_transport: actual finite weighted convolution inequality

## Independently executed exact diagnostics

Python 3, no float operations, no external coefficient claims. Actual output:
PASS exact rational identities, global mode, score, signed envelope: [74160, 24720, 24720, 10462]

Reproducer (diagnostic only; the infinite proof is the induction above):

```python
from fractions import Fraction as F
from math import comb
checks=[0,0,0,0]
def mass(n,p,j):
    return F(comb(n,j))*p**j*(1-p)**(n-j) if 0<=j<=n else F(0)
for n in range(0,80):
 for p in [F(1,128),F(1,9),F(1,4),F(1,2),F(8,9),F(127,128)]:
  K=n+2; A=K*p*(1-p); s=(K+1)*p
  a=s.numerator//s.denominator; M=mass(K,p,a)
  T=K*(n+1)*p*p*(1-p)**2
  for j in range(-5,n+7):
   x=mass(n,p,j); z=mass(n+1,p,j); y=mass(K,p,j+1)
   assert (n+1)*p*x==(j+1)*mass(n+1,p,j+1)
   assert (n+1)*(1-p)*x==(n+1-j)*z
   assert (j+1)*(1-p)*y==(K-j)*p*mass(K,p,j)
   checks[0]+=3
   B=mass(K,p,j)
   assert M>=B>=M*(1-(F(j)-s+F(1,2))**2/(2*A))
   checks[1]+=1
   u=j+1-((n+1)*p+F(1,2)); v=1-2*p
   score=T*(2*x-mass(n,p,j-1)-mass(n,p,j+1))
   assert score==y*(A+v*v/4-u*u)
   checks[2]+=1
   if A>=4 and p<=F(1,2):
    assert score>=M*(A-F(3,2)*u*u-v*u-v*v/2)
    checks[3]+=1
print('PASS exact rational identities, global mode, score, signed envelope:',checks)
```

## Verification and handoff

Local lean, lake, gh and direct git DNS unavailable. Connector-equivalent board/branch operations were used; the required pinned local check could not run. The new Lean file is a proof candidate, not yet kernel-certified. Run python3 scripts/check_research.py --base origin/main on the PR checkout and inspect the four axiom printouts. No placeholders, new axioms, native proof shortcuts, target edits, or protected source modifications. The next source-level goal is the actual conditional variance and mean transport of #172 using the joint lag bounds and scalar budgets. Do not close #191 until kernel checks pass, or #1 until the exact audited terminal statement is integrated.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3244 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
