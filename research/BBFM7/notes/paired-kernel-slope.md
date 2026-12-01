# Paired-kernel lower ratio and a uniform low-index slope region

Root: #1. Dependencies: #75 (marked-pair two-level decomposition, pinned
62d0d2614fdbf78bfdd52e5023e8144d8c8abc75), #85 (growth estimates,
pinned 0dc65b45a963ce23f69d37bf53c19d747100241b).
Both dependencies are imported at their pinned heads in this branch.
Neither is assumed to have passed CI. They are separate concurrent work;
this branch does not claim authorship of those files.

## New all-index lower envelope

Let M=2m, A=jump(m-1)*numB(2*(m-1)), and
B=(1+X)^M*numB(m)(X^2). Subscripts denote ordinary coefficients.

Define L_d(P) to mean (d-j)P_j <= (j+2)P_(j+1) for every j>=0.
For polynomials with nonnegative coefficients this property is preserved
by convolution with ANY nonnegative polynomial Q, without a support,
shape, log-concavity, or PC hypothesis on Q. Indeed, for 0<=i<=j,
the summand P_(j-i) Q_i satisfies
    (d-j) P_(j-i) Q_i
      <= (d-(j-i)) P_(j-i) Q_i
      <= (j-i+2) P_(j+1-i) Q_i
      <= (j+2) P_(j+1-i) Q_i.
Sum over i and add the extra nonnegative summand at i=j+1.
Nonnegative sums preserve L_d as well.

By the exact two-level decomposition in #75, A=Y*G, Y=1+X^2,
and G is a sum of K_(2r,m-1-2r)*liftBlock(m/2,r) over 2r<m.
Each active K has the same degree M-2. The marked-pair Euler
identity and domination from #75 give L_(M-2)(K). The convolution
lemma therefore gives L_(M-2)(A), i.e.

    (M-t-1) A_(t-1) <= (t+1) A_t,  t>=1.

This is a bound for the literal geometric summand, at ALL indices,
without any PC induction assumption. Unlike the lag estimate in #85,
it does not become vacuous at fixed small t.

Lean candidate: Swarm.BBFM7.PairedKernelSlope.geometric_lower_adjacent.

## Remaining envelopes from the source structure

Under the standard smaller-source doubled-PC induction used in #85,
all positive-index source blocks F_j (1<=j<=m) satisfy Growth(M):
    t F_j[t] <= (M+t-1) F_j[t-1].
This is the growth refinement lemma of #85 and its positive uniform
factor argument. Since B=F_m, its upper ratio is immediate.
The binomial mask gives the lower ratio
    (M-t+1) B_(t-1) <= t B_t.
For A=sum_(j<m) F_j it remains to combine the exceptional zero block
with F_1. Exactly F_0+F_1=2(1+X+X^2)Q(X^2), where
Q=prod_(1<=i<m) uniform(jumpLength(i)). Q has nonnegative coefficients
and Growth(m-1) by the ordinary uniform product growth lemma.
At t=2u+2, the pair's adjacent coefficients are 2Q_u and
2(Q_(u+1)+Q_u). Hence its weighted ratio is at most
2(m-1+u)+2(u+1)=M+4u <= M+2t.
At t=2u+1, the pair's adjacent coefficients are
2(Q_u+Q_(u-1)) and 2Q_u (put Q_(-1)=0). Its weighted ratio is at most t.
Summing the positive block bounds and this pair yields

    t A_t <= (M+2t) A_(t-1).

Thus with positive coefficients, alpha_t=A_t/A_(t-1) and
beta_t=B_t/B_(t-1), the available bounds are

    M-t-1 <= (t+1)alpha_t,   t alpha_t <= M+2t,
    M-t+1 <= t beta_t <= M+t-1.

## Quantitative slope theorem, including fixed indices

Assume k>=1, M>=128(k+2), M^2>=512(k+2)^3, and the above
four bounds at t=k,k+1. Write a=alpha_k, a'=alpha_(k+1),
b=beta_k, b'=beta_(k+1). The usual smaller-source induction gives
PC(M-1) for B, so
    b'(b+M-2) <= Mb-1,
equivalently (b-1)^2 <= (b-b')(b+M-2).

Both signs of the mixed error are controlled without losing
the factors t(t+1):
    |t(t+1)(beta_t-alpha_t)| <= M+3t(t+1).
For the positive sign, the upper bound before simplification is
(t+1)(M+t-1)-t(M-t-1)=M+2t^2+t-1.
For the negative sign it is (t+1)(3t-1).

Also (k+1)a >= (15/16)M. Since k(b-1)>=M-2k+1>=(63/64)M
and k(b+M-2)<=M(k+1), PC implies b-b'>=0 and
k(k+1)(b-b') >= (15/16)M.

Let E=k(k+1)(b-a), F=(k+1)(k+2)(b'-a').
Then
    2EF <= 2(M+3k(k+1))(M+3(k+1)(k+2))
        = 2M^2+12M(k+1)^2+18k(k+1)^2(k+2)
        <= (2/3+12/128+18/512) M^2(k+2)
        < (4/5)M^2(k+2).
The final inequality uses k+2>=3 and the two region conditions.
But
    ((k+1)a)*(k(k+1)(b-b'))*(k+2)
      >= (15/16)^2 M^2(k+2) > (4/5)M^2(k+2).
Cancel the positive factor k(k+1)^2(k+2). The resulting inequality is

    2(b-a)(b'-a') <= a(b-b').

Multiplying by A_(k-1) A_k B_(k-1) B_k gives exactly the terminal
slope inequality, not a different sufficient sign condition.

Lean candidate: Swarm.BBFM7.SlopeEdgeBudget.slope_region.
This proves a mathematical implication for a whole unbounded
region, conditional on the existing smaller-source doubled-PC induction.
It includes every fixed positive k for sufficiently large M, and
k up to order M^(2/3). In contrast with #85's k>=512 region there
is no lower cutoff. The middle slope range and residual PC/variation
are still open. The initial scalar and lower-envelope files have now been connected
in the candidate source assembly below.

## Exact independent check

Executed the following truncated recurrence scan (Python, integer
arithmetic only). Truncating at degree K+1 is exact because every
polynomial factor has nonnegative exponents. P[m] is numB(2m).
This is a finite consistency check, not a proof.

```python
from math import comb
K=32
P=[[1]+[0]*(K+1)]
counts=[0,0,0,0]
for m in range(1,8193):
    n=2*m
    L=2*(m&-m)
    prev,half=P[-1],P[m//2]
    A=[sum(prev[k-2*j] for j in range(min(L-1,k//2)+1))
       for k in range(K+2)]
    C=[comb(n,k) for k in range(K+2)]
    B=[sum(C[k-2*j]*half[j] for j in range(k//2+1))
       for k in range(K+2)]
    P.append([a+b for a,b in zip(A,B)])
    for k in range(1,K+2):
        assert (n-k-1)*A[k-1]<=(k+1)*A[k]
        counts[0]+=1
        if m>=50:
            assert k*A[k]<=(n+2*k)*A[k-1]
            assert (n-k+1)*B[k-1]<=k*B[k]<=(n+k-1)*B[k-1]
            counts[1]+=1
            counts[2]+=1
            if k<=K and n>=128*(k+2) and n*n>=512*(k+2)**3:
                z=A[k-1]*B[k]-B[k-1]*A[k]
                zn=A[k]*B[k+1]-B[k]*A[k+1]
                rhs=A[k]**2*(B[k]**2-B[k-1]*B[k+1])
                assert 2*z*zn<=rhs
                counts[3]+=1
print('PASS',counts)
```

Observed: PASS [270336, 268719, 268719, 224188].

## Verification and next step

The local runtime has no lean, lake, or gh executable and DNS for direct
GitHub git transport fails. Hence the required research-check command
cannot be run locally. GitHub connector is used for board and branch
operations. Do not merge or mark the root solved on this basis.
Run `python3 scripts/check_research.py --base origin/main` on the branch
after dependency review. Repair any Lean elaboration failures and check the source assembly.
Then seek a different mixed-term bound for k of order M or larger,
and attack the independent residual variation obstruction.

## Source-level Lean wiring

Additional candidate modules:
- BBFM7SourceEdgeSlope.lean: firstPair_upper and geometric_upper.
  The first two actual source blocks are grouped before applying the
  upper envelope. All remaining positive blocks satisfy Growth(M)
  using #85. No power-concavity claim for the zero block is made.
- BBFM7SourceEdgeAssembly.lean: slope_region_triples clears the
  positive denominators by an exact polynomial identity.
  source_slope_region states the literal geometric/smoothing
  mixed-term inequality for m>=50, 1<=k<=center(2m),
  128(k+2)<=2m and 512(k+2)^3<=(2m)^2, conditional on
  PC(2i-1,numB(i)) for 6<=i<=m. The shape/positivity and smoothing
  PC dependencies are the existing main theorems.

This is a new candidate source-level assembly, rather than merely a
generic sufficient condition. The parallel paired-kernel-slope-budget
note independently found the same lower-envelope mechanism and a
similar scalar region (with 1024 in the cubic condition). The
distinct deliverable here is the pinned-dependency source wiring
and the sharper scalar constants. No CI or Lean verification is
claimed. Do not treat these files as established kernel results
until the research check has passed.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
