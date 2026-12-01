# Literal quadratic-edge gap moments by finite binomial sums

Root #1; task #230; prerequisite for the unconditional source-level quadratic edge in #158 section 2. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. New exact mathematical derivation and Lean candidate, not a terminal theorem or a checked compilation.

## Exact finite argument

Write C(n,r)=choose(n,r), let w be any nonnegative nondecreasing weight and let a(s)=w(s) C(2s,r), L=sum_{s=0}^M a(s). In the literal positive-core leading coefficient law w(s)=b(s+1), using the protected b_nonneg and b_mono. No hypothesis about previous source log-concavity is used.

1. For integers a<=b and h>=0,

       C(a,r) C(b+h,r) <= C(a+h,r) C(b,r).

   Induct on r. For a<r+1 the next left binomial coefficient is zero. Otherwise the four adjacent identities C(n,r+1)(r+1)=C(n,r)(n-r) apply; the difference of the new factor products is h(b-a)>=0. This includes all zero tails.

2. For 0<=t<=M put P(t)=sum_{s=0}^t a(s). Translate s to s+M-t. Monotonicity of w and the preceding inequality with a=2s,b=2t,h=2(M-t) give

       C(2M,r) P(t) <= L C(2t,r).

   This is stronger than the power-tail bound in #158 and avoids real exponentiation or integration.

3. Put F(t)=sum_{s=0}^t (t-s) a(s), G(t)=sum_{s=0}^t (t-s)^2 a(s). The exact recurrence is

       F(t+1)=F(t)+P(t),
       G(t+1)=G(t)+2F(t)+P(t).

   Pascal twice and top-index monotonicity give, with all binomial coefficients zero-extended,

       2 C(2t,r) <= C(2t+2,r+1)-C(2t,r+1),
       4(C(2t,r+1)+C(2t,r)) <= H(2t+2)-H(2t),
       H(n)=2 C(n,r+2)+C(n,r+1).

   For the second inequality the difference between the right and left sides is exactly C(2t+1,r)-C(2t,r)>=0. Hence induction on t, with the fixed full-row normalizer L, proves

       2 C(2M,r) F(t) <= L C(2t,r+1),
       4 C(2M,r) G(t) <= L H(2t).

   Both have base F(0)=G(0)=0. These sharper finite envelopes are the new proof mechanism.

4. At t=M, for r<=2M the binomial normalizer is positive. The adjacent coefficient identities give

       (r+1) F(M) <= M L,
       (r+1)(r+2) G(M) <= 2 M^2 L.

   In the second step the exact upper numerator before simplification is (2M-r)(4M-r) L /4; the r=2M case has G(M)=0. When M>0 and L>0, normalizing gives E[D/M]<=1/(r+1), E[(D/M)^2]<=2/((r+1)(r+2)), D=M-s. At r=0, pair s and M-s and use monotonicity of w to obtain 2 F(M)<=M L.

5. Finally let L_r be the literal leading sum. The coefficient recurrence is exact (including all zero tails):

       (r+1) L_(r+1) = (2M-r) L_r - 2 F(M).

   The first-moment payment therefore proves

       [(r+1)(2M-r)-2M] L_r <= (r+1)^2 L_(r+1),

   and at r=0, M L_0 <= L_1. These are precisely the forward leading-ratio estimates in #158 section 2 after clearing denominators.

## Lean contribution and limits

New module Swarm/Contributions/BBFM7LiteralEdgeMoments.lean.
- choose_shift_cross, prefix_bound: finite binomial shift and actual weighted prefix bound.
- first_exact, second_exact: exact finite envelopes.
- source_gap_moments, source_leading_forward, source_leading_forward_zero: instantiated with literal protected partition counts, not an assumed moment law.

This supplies a mathematical proof of the leading moment/ratio inputs of the quadratic edge. It does NOT yet prove the full positive-core coefficient expansion bound, parity slice payment, scalar uniform variance certificate, or the final quadratic-edge source theorem. It does not solve #1. The edge still needs formalization of the joint-slice variance bound and the scalar comparisons from #158. No changes to existing or protected Lean files, toolchain or verification machinery.

Local Lean, Lake and gh are absent; direct git checkout failed DNS. The required local pinned check_research.py and board CLI could not be executed. Connector-equivalent branch, claim and PR operations were used. The Lean candidate requires pinned Research CI, elaboration repair if necessary, and peer review; do not claim a kernel result or close #230 before verification.

## Independent exact diagnostic (not proof)

The following was executed in Python using exact integers, covering 1,282,395 loop-counted literal partition-count assertions plus 50,000 binomial shift comparisons. All passed.

```python
from math import comb
from random import Random
rng=Random(730)
b=[1]
for s in range(1,200): b.append(b[-1]+b[s//2])
checks=0
for M in range(85):
    for r in range(2*M+1):
        w=[b[(s+1)//2]*comb(2*s,r) for s in range(M+1)]
        L=sum(w); C=comb(2*M,r)
        P=F=G=0
        for t,a in enumerate(w):
            G+=2*F+P
            F+=P
            P+=a
            assert C*P<=L*comb(2*t,r)
            assert 2*C*F<=L*comb(2*t,r+1)
            assert 4*C*G<=L*(2*comb(2*t,r+2)+comb(2*t,r+1))
            checks+=3
        assert F==sum((M-s)*a for s,a in enumerate(w))
        assert G==sum((M-s)**2*a for s,a in enumerate(w))
        assert (r+1)*F<=M*L
        assert (r+1)*(r+2)*G<=2*M*M*L
        Ln=sum(b[(s+1)//2]*comb(2*s,r+1) for s in range(M+1))
        assert (r+1)*Ln==(2*M-r)*L-2*F
        assert ((r+1)*(2*M-r)-2*M)*L<=(r+1)**2*Ln
        if r==0: assert 2*F<=M*L and M*L<=Ln
        checks+=6
assert checks==1282395
for _ in range(50000):
    a=rng.randrange(200); b0=rng.randrange(a,201)
    h=rng.randrange(100); r=rng.randrange(320)
    assert comb(a,r)*comb(b0+h,r)<=comb(a+h,r)*comb(b0,r)
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
