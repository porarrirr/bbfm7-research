# Full-sum parameter budget and relaxed residual induction

Refs #1, #27, #35; related PRs #30, #43, #47, #49. Candidate Lean code, not yet kernel-verified. No terminal theorem is claimed.

## Algebra

For a triple (a,b,c) write

    L_p = b+(p-1)a
    U_p = b((p+1)b-a)
    D_p = U_p-cL_p = p(b²-ac)-(b-a)(c-b).

For a second triple use (A,B,C). The full defect of their sum satisfies the exact identity

    D_p(sum) L_p(F) L_p(G)
      = (L_p(F)+L_p(G)) (D_p(F)L_p(G)+D_p(G)L_p(F))
        - p²(p-1)(aB-Ab)².

Unlike the identity for the mixed term alone, this allows all individual curvature slack to pay for the disagreement of left ratios. The parameter change identity is

    D_p(F)L_q(F) = D_q(F)L_p(F)+(p-q)b(b-a)².

In particular, for positive b,B and nonnegative a,A, PC(q) and PC(r) on the two triples imply PC(p) on their sum whenever the following left-only criterion holds:

    L_p(sum) [U_q(F)L_r(G)+U_r(G)L_q(F)]
        <= U_p(sum)L_q(F)L_r(G).

This follows by multiplying the two upper bounds on c and C by positive denominators and adding. If an individual triple is ordinarily concave, use local parameter 1 instead of its global parameter.

The candidate module BBFM7CrossBudget also gives an unconditional strict mixed margin at the zero-extended left boundary for m>=49: F_0=b(2m), F_1<= (2m-1)F_0, G_0=b(m+1), G_1=(2m+1)G_0. At p=2m the cross defect is therefore >= 2 F_0 G_0.

## Relaxed induction

For source n=2t, use PC(2n-2) on the source and PC(2n-3) on the residual, rather than PC(n-1), PC(n-2). At n=2m+2 the half source PC at 2m still fits the minimal dyadic mask of length 2m+1; hence G has PC(2m). The natural geometric parameter is 4m-3 if the prior second residual has PC(4m-4). Uniform convolution raises that by one. The target residual parameter is 4m+1. The source recovery theorem works at arbitrary p>=1, using Bernoulli closure off center and exact central concavity at the two exceptional indices.

BBFM7LooseInduction.conjecture_of_loose_steps exposes the finite bases, geometric bound and sum budget as explicit hypotheses. The exact adaptive budget with only the two global component parameters is NOT universally true: see computation below. Thus this is an intermediate algebraic reduction, not a viable completed induction as stated. To repair it use a stronger local component PC bound, or the actual full-defect identity, on the exceptional range. In particular no one should treat LooseStep as already established.

## Exact computation

The following independent Python recurrence was run through n=384. It uses carry-free integer packing, with digit capacity exceeding the sum of the coefficients of both source summands. F and G are the exact corrected geometric and smoothing residual terms, R their sum, T the exact second quotient. All values in the tests are integers.

```python
from math import comb
from sys import argv
limit = int(argv[1]) if len(argv) > 1 else 384
rows = [[1]]
counts = [0, 0]
failures = {}

def check(tag, n, k, value):
    if value < 0:
        failures.setdefault(tag, []).append((n, k))

def defect(p, a, b, c):
    return p*(b*b-a*c)-(b-a)*(c-b)

def triple(v, k):
    return (v[k-1] if k else 0, v[k], v[k+1] if k+1 < len(v) else 0)

def budget(p, q, r, a, b, A, B):
    d = b+(q-1)*a
    e = B+(r-1)*A
    u = b*((q+1)*b-a)
    v = B*((r+1)*B-A)
    return ((b+B)*((p+1)*(b+B)-(a+A))*d*e
            - (b+B+(p-1)*(a+A))*(u*e+v*d))

for m in range(1, limit//2+1):
    n = 2*m
    L = 2*(m & -m)
    prev, half = rows[-1], rows[m//2]
    w = ((sum(prev)*L+(sum(half)<<n)).bit_length()+7)//8
    N = max(len(prev)+2*(L-1), 2*len(half)-1+n)
    def pack(xs, stride=1):
        a = bytearray((stride*(len(xs)-1)+1)*w)
        for i,x in enumerate(xs):
            a[i*stride*w:i*stride*w+w] = x.to_bytes(w,'little')
        return int.from_bytes(a,'little')
    def unpack(x):
        a = x.to_bytes(N*w,'little')
        return [int.from_bytes(a[i:i+w],'little') for i in range(0,len(a),w)]
    f = unpack(pack(prev)*pack([1]*L,2))
    g = unpack(pack(half,2)*pack([comb(n,i) for i in range(n+1)]))
    source = [x+y for x,y in zip(f,g)]
    rows.append(source)
    assert f == f[::-1] and g == g[::-1]
    c0 = N//2
    amp = sum(f[::2])-sum(f[1::2])
    F,G=[],[]
    x=y=0
    for k in range(N):
        x = f[k]-x-(amp*(-1)**c0 if k==c0 else 0)
        y = g[k]-y
        F.append(x); G.append(y)
    assert F.pop()==G.pop()==0 and F==F[::-1] and G==G[::-1]
    R=[x+y for x,y in zip(F,G)]
    T=[]
    x=0
    for y in R:
        x=y-x; T.append(x)
    assert T.pop()==0 and T==T[::-1]
    if n<100: continue
    for k in range(c0):
        a,b,c=triple(F,k); A,B,C=triple(G,k)
        assert a>=0 and b>0 and A>=0 and B>0
        p,q,r=2*n-3,2*n-7,n-2
        ql=1 if a+c<=2*b else q
        rl=1 if A+C<=2*B else r
        check('geometric PC',n,k,defect(q,a,b,c))
        check('smoothing PC',n,k,defect(r,A,B,C))
        check('sum PC',n,k,defect(p,a+A,b+B,c+C))
        check('adaptive budget',n,k,budget(p,ql,rl,a,b,A,B))
        check('fixed budget',n,k,budget(p,q,r,a,b,A,B))
        check('second residual PC',n,k,defect(2*n-4,*triple(T,k)))
        counts[0]+=1
    for k in range(c0+1):
        a,b,c=triple(source,k)
        check('source LC',n,k,b*b-a*c)
        check('source PC',n,k,defect(2*n-2,a,b,c))
        counts[1]+=1
print('limit',limit,'counts',counts)
for tag, xs in failures.items():
    print(tag,len(xs),'first',xs[0],'last',xs[-1])
```

Output:

```
limit 384 counts [120423, 120566]
fixed budget 404 first (128, 328) last (256, 1023)
adaptive budget 28 first (256, 740) last (256, 767)
```

Thus all actual source/residual/second-residual PC and source LC inequalities tested were satisfied, while the fixed sufficient bound is too weak at 404 positions and the adaptive sufficient bound is too weak at 28 positions, all n=256,k=740..767. These are not counterexamples to BBFM7. A second exact run, using the following additional checks in the residual loop, found zero failures of either the sharper local smoothing PC premise or its local adaptive budget across the same 120423 triples:

```python
rr=n//2 if k>=n else r
check('local smoothing PC',n,k,defect(rr,A,B,C))
check('local smoothing adaptive budget',n,k,
      budget(p,ql,1 if A+C<=2*B else rr,a,b,A,B))
```

This is now stated as an explicit alternative conditional reduction in `BBFM7LocalSmoothingBudget.conjecture_of_bodySteps`. The new local smoothing estimate is not claimed as a general convolution result and has not yet been proved at arbitrary n. Its restriction k>=n is essential: the global smoothing parameter n/2 is false at the left boundary.

## Verification and next

No local Lean, lake, elan or gh; GitHub DNS unavailable. The branch was advanced to main a40611a3968f053a93bd51d6e6c03085c4e9489f after maintenance PR #39. The full prescribed local check could not be run. Static forbidden-token checks passed; the code still requires Research CI and kernel replay. Exact remaining work: obtain stronger local smoothing curvature or direct full-defect estimates at the exceptional dyadic transition, and establish second-residual PC by a genuine induction. Do not merge without passing verification and review.


## Obstruction to generic local smoothing closure

The body estimate cannot be proved from symmetric unimodality, the correct support degree, and even the stronger input PC(n/2-1) and source first-ratio bound alone. Take m=49, n=100, d=226 (twice the center at the half index 50). Define a finite reflected profile P by a_j=choose(49+min(j,226-j),49) for 0<=j<=226, zero otherwise. Its coefficients are positive on support, symmetric and unimodal, with a_0=1, a_1=50. PC(49) holds on the increasing side by the negative-binomial equality, at zero by the first-ratio equality, at the center by ordinary concavity, and on the other side by reflection. Nonetheless Q=(1+x)^99 P(x^2) has at k=100 the exact triple

    180674449088737196213526272751759206571757086133447
    289862598094430841685300842995442370083299782618569
    463008337823983890576211987442818963321013733589931

and D_50 is

    -577992118624884629959547804185569267075859068765288128903677401564319693909141353561459639976795964

This is an obstruction to a generic proof of BodySmoothingPC, not a counterexample for the actual numB. The candidate Lean certificate is Swarm.BBFM7.BodyObstruction.body_counterexample in commit a497593735a3aa4a40d11c9dbf9ef87727d3a4c7, pending kernel verification. It uses finite list certificates, the existing packed-polynomial bridge for the mask, and exact finite convolution. A direct independent computation is:

```python
from math import comb
p = [comb(49 + min(j, 226-j),49) for j in range(227)]
def D(t,a,b,c): return t*(b*b-a*c)-(b-a)*(c-b)
assert all(D(49,a,b,c)>=0 for a,b,c in zip([0]+p,p,p[1:]+[0]))
def q(k):
    return sum(comb(99,k-2*j)*p[j] for j in range(227)
               if 0<=k-2*j<=99)
assert D(50,q(99),q(100),q(101)) < 0
```

Thus an eventual proof must exploit additional source-specific restrictions (for example a quantitative comparison with a lower-dimensional coefficient profile away from the edge), or bypass the local-PC premise by the exact full-defect estimate. No generic closure from the existing shape and PC hypotheses suffices.
