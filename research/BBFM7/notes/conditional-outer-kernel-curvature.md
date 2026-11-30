# All-interior mixed-slope curvature of the actual conditional outer kernels

Root #1. Stacked on the verified PR #105 head
`3c5554930c84434e416e120d9f04f24dc0f4d6c6`
(Research verification run 46429095367 succeeded).
This is an unconditional mathematical estimate for a component of the
remaining mixed-slope obstruction, **not** a proof or refutation of the
registered conjecture. New Lean code is a candidate until CI verifies it.

## 1. Exact source slices

Use the actual source_twoLevel, smoothing_twoLevel, geometric_twoLevel
of BBFM7MarkedPairSource, not a surrogate numerator. Write n=2m,
h=floor(m/2), D_r=sourceBlock(h,r), q_u=numB(m)[u], Z=(1+X)^2,
Y=1+X^2. For each lower coefficient index u, put

    K_u = sum_{0<=r<=h, 2r<m} D_r[u] kernel(2r,m-1-2r)
    a_u(t) = K_u[t]+K_u[t-2]
    b_u(t) = q_u choose(n,t).

Here all indices outside support are zero-padded. In particular no
positive q_u or a_u(t) assumption is needed for the integer inequalities.
The actual geometric/smoothing summands A,B of #105 are exactly

    A[k] = sum_u a_u(k-2u)
    B[k] = sum_u b_u(k-2u).

These follow by expanding the verified two-level identities. In the
geometric part the outer kernel includes Y; omitting this factor would
not establish the correct statement.

## 2. Result

For every m>=50, every u, and every interior outer index 1<=t<n,

    2(n+1) (a_u(t-1)b_u(t)-b_u(t-1)a_u(t))
             (b_u(t+1)a_u(t)-a_u(t+1)b_u(t))
        <= n a_u(t)^2 (b_u(t)^2-b_u(t-1)b_u(t+1)).     (S)

This is the literal mixed-slope expression of #105 on each fixed lower
coefficient slice, with slack n/(n+1). It holds for arbitrary nonnegative
weights D_r[u] in K_u, so all their mixing at the SAME lower index is
already included. It requires neither LC of individual D_r nor PC of
the lower source. The boundary indices t=0,n are trivial with zero
padding and the support property.

## 3. Proof of (S)

For any such K=K_u, the kernel_ratio_sandwich of #105 and nonnegative
summation give, for all integers i,

    (n-2-i) K[i] <= (i+2) K[i+1]
    (i+1) K[i+1] <= (n-1-i) K[i].

At negative indices this extends by zero padding, including i=-1.
Set a,b,c,d,e=K[t-3],K[t-2],K[t-1],K[t],K[t+1], S=b+d>=0 and

    x=(n+1-t)(a+c)-t S,
    y=(n-t) S-(t+1)(c+e).

The binomial adjacent relations imply

    (n+1-t) (a_u(t-1)b_u(t)-b_u(t-1)a_u(t)) = b_u(t) x,
    (t+1) (b_u(t+1)a_u(t)-a_u(t+1)b_u(t)) = b_u(t) y,
    (n+1-t)(t+1)(b_u(t)^2-b_u(t-1)b_u(t+1)) = (n+1)b_u(t)^2.

Thus 2xy<=n S^2 suffices for (S), without division by any coefficient.

First take 1<=t<=n/2. The four adjacent sandwich pairs imply

    (n-t-1)x <= (n+t+1)S,
    (t+2)y <= (n+t+2)S,
    (n-t+2)(-x) <= (2n+2-t)S,
    (t-1)(-y) <= (2n+1-t)S.

For example (n-t-1)(a+c)<=(t+1)S and
(t+2)(c+e)>=(n-t-2)S follow immediately from the two lower
ratio bounds at the appropriate shifted indices. The other two use
the upper ratio bounds.

If xy<=0 the conclusion is trivial. For x,y>=0 and t<=10,
the first two bounds yield 4x<=5S and 5y<=2nS: indeed
4(n+t+1)<=5(n-t-1), 5(n+t+2)<=2n(t+2), since n>=100.
Their product proves 2xy<=nS^2. For t>=11, use instead
2x<=7S and 7y<=nS, since 2t<=n and n>=100 imply
2(n+t+1)<=7(n-t-1), 7(n+t+2)<=n(t+2).
Again their product proves the desired bound.

If x,y<0, we must have 4t>n. Otherwise the sandwich gives
c>=3b and a<=b, and directly

    x = [(n-t)c-td]+[(n-t+2)a-(t-2)b]+c-a-2b >= 0,

a contradiction. For 4t>n, the last two bounds give -x<=4S and
-y<=9S, since 2n+2-t<=4(n-t+2) and 2n+1-t<=9(t-1).
Thus 2xy<=72S^2<=nS^2.

For n/2<t<n replace t by n-t and reverse (a,b,c,d,e).
The sandwich hypotheses are invariant under that reversal, and
(x,y) becomes (-y,-x), so the same proof works at every interior
index. The algebraic binomial identities then prove (S).

## 4. Lean candidate

`Swarm/Contributions/BBFM7PosteriorKernelCurvature.lean` contains:
- envelope_budget, filled_kernel_budget, filled_kernel_budget_full:
  the exact signed integer estimates above;
- binomial_budget: clearing the positive binomial-index factors;
- sliceCore_sandwich: summation of the existing kernel theorem,
  with the left zero-padding cases;
- source_slice_budget: the actual lower-block weighted slice, with the
  precise parameter of (S).

This stack imports the verified marked-pair source module of #105.
The Lean endpoint is deliberately the slice inequality and not the
terminal statement. The analytic identification of the sum of shifted
slices with A and B uses the existing polynomial identities; the new
file does not claim an additional Lean theorem about their coefficient
convolution.

## 5. Independent exact consistency check

An executed integer-only computation for every m=50..72, all lower
indices u in the support and all 1<=t<2m, checked 861,255 instances of
(S). At every m the sum of the shifted slice arrays was checked against
both exact recurrence summands A,B. The check is independent of Lean
and is not an all-parameter proof. The all-parameter result above is
the algebraic argument.

A self-contained reproducer (no third-party packages):

```python
from math import comb
P=[[1]]
checks=0
for m in range(1,73):
    n=2*m;h=m//2;prev=P[-1];Q=P[h];L=2*(m&-m)
    N=n+2*(len(Q)-1)+1
    def conv(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]+=x*y
        return out
    def lift(a):
        out=[0]*(2*len(a)-1);out[::2]=a
        return out
    def jump(j):
        return lift([1]*(2*((j+1)&-(j+1))))
    def binom(n):
        return [comb(n,t) for t in range(n+1)]
    A=conv(prev,jump(m-1))
    B=conv(binom(n),lift(Q))
    assert len(A)==len(B)==N
    P.append([x+y for x,y in zip(A,B)])
    if m<50:continue
    tail=[1];D=[]
    for r in range(h,-1,-1):
        D.append(conv(conv(tail,binom(2*r)),lift(P[r//2])))
        if r:tail=conv(tail,jump(r-1))
    D=D[::-1]
    assert [sum(z) for z in zip(*D)]==Q
    K=[[0]*(n+1) for _ in range(h+1)];T=[0]*(n+1)
    for j in range(m-1,-1,-1):
        T=[a+b for a,b in zip(T,conv(binom(2*j),lift(binom(m-j))))]
        if j%2==0:K[j//2]=T[:]
    cs=binom(n);aa=[0]*N;bb=[0]*N
    for u,q in enumerate(Q):
        a=[sum(D[r][u]*K[r][t] for r in range(h+1)) for t in range(n+1)]
        b=[q*c for c in cs]
        for t in range(n+1):aa[2*u+t]+=a[t];bb[2*u+t]+=b[t]
        for t in range(1,n):
            x=a[t-1]*b[t]-b[t-1]*a[t]
            y=b[t+1]*a[t]-a[t+1]*b[t]
            d=b[t]**2-b[t-1]*b[t+1]
            assert 2*(n+1)*x*y<=n*a[t]**2*d
            checks+=1
    assert aa==A and bb==B
assert checks==861255
print(checks)
```

## 6. Remaining mathematical obstacle (do not mistake slice curvature for the sum)

The shift k-2u varies with u. Squaring or multiplying the shifted
slice sums introduces cross terms between DIFFERENT lower coefficient
indices. These terms are not paid by (S) on each u. In particular
mixtures of shifted binomial coefficients can have much less
curvature than the individual binomials. The fixed-u bound alone
cannot be inserted into the terminal induction.

The next necessary step is to prove a joint transport/curvature bound
for the actual lower-block weight change between u and u+1, using
lower-source PC and the source-dependent prefix ratios (cf. #94),
or to develop a different direct full-source estimate. The reverse
negative-variation obstruction is also still open. No terminal
proof/refutation is claimed.

Local Lean, Lake, elan and gh were unavailable and direct git transport
failed DNS. The branch is stacked on #105 to reuse its verified code.
The initial claim branch was superseded by this v2 stack.
Run `python3 scripts/check_research.py --base origin/main` in a
toolchain-enabled checkout after reviewing the dependency stack; keep
root #1 open unless the exact audited terminal theorem exists.
