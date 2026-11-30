# Recursive dyadic interval core (issue #33)

## Result and scope

Write P_n = numB n, c_n = center n, q_i = jumpLength i,
J_i = jump i, and T_(m,j) = product of J_i for j <= i < m.
Use the exact unrolling

    P_(2m) = sum_{j=0}^m T_(m,j) (1+x)^(2j) P_j(x^2).

The same identity holds for P_(2m+1). Every summand has the
same center. Let U_l = 1+x+...+x^(l-1).

For each h and n define G_h(n), E_h(n) by the following **exact**
split, with m = floor(n/2):

    G_0(n) = P_n; E_0(n) = 0.
    G_(h+1)(n) =
       sum_{1 <= j < 2^h, j <= m} sourceBlock(m,j)
       + sum_{2^h <= j <= m} T_(m,j) (1+x)^(2j) G_h(j)(x^2).
    E_(h+1)(n) =
       T_(m,0)
       + sum_{2^h <= j <= m} T_(m,j) (1+x)^(2j) E_h(j)(x^2).

Then P_n = G_h(n) + E_h(n), and both parts have nonnegative
coefficients. The omitted polynomial consists exactly of unrolling
paths that reach j=0 before a sufficiently long dyadic jump or the
depth cutoff. It is not an arbitrary signed perturbation.

**New structural claim**: if 2^h <= n, G_h(n) is a finite sum of
U_l Q with l >= 2^h, where Q has nonnegative symmetric unimodal
coefficients and explicit degree d satisfying d+l-1 = 2c_n.
This is a statement about the exact source, not an approximation.

Consequently, writing D_2 P(k) = 2 P[k] - P[k-1] - P[k+1],

    D_2 G_h(n)(c_n+s) >= 0    whenever 2 |s| <= 2^h.

For the greatest dyadic scale 2^h <= n this covers a band of
radius at least floor(n/4), up to integer rounding, for the core.
The previous sqrt-scale binomial band argument is not used.

## Proof

Define the cone W(L,D) as finite sums of U_l Q with l >= L,
l > 0, Q symmetric unimodal of degree d and d+l=D+1.
The sliding-window derivative identity gives

    D_2 (U_l Q)(k) = Delta Q(k-l+1) - Delta Q(k+1).

The two arguments straddle the center if D-L <= 2k <= D+L.
Thus each term has nonnegative curvature there.

For any j>=1 and any finite set I of jump indices,
the transformation

    F(P) = (product_{i in I} J_i) (1+x)^(2j) P(x^2)

takes W(L,D) to W(2L, 2D+2j+2 sum_{i in I}(q_i-1)).
Indeed on one cone summand reserve exactly ONE Bernoulli
factor. The identity (1+x)U_l(x^2)=U_(2l) gives

    F(U_l Q) = U_(2l) [
      (1+x)^(2j-1) Q(x^2) product_{i in I} J_i
    ].

The bracket before the sparse jumps is odd-degree symmetric
unimodal by binomial_comp_square_shape. Multiplying by each
even-step geometric jump preserves odd-degree unimodality,
by polynomial_odd_geometric_lower_mono and reflection. Thus
the remaining bracket has the needed shape even with arbitrarily
many jumps. Unlike pairing every jump individually, this
argument only consumes ONE ordinary Bernoulli factor per level.

Induct on h. At h=0, use U_1 P_n and the established shape of
P_n (P_1=1). At h+1 let a=2^h-1. If 1<=j<2^h, then a is
in the tail Ico(j,m), since 2^(h+1)<=n implies 2^h<=m.
The tail contains J_a, where q_a>=2^(h+1). Pair ONE Bernoulli
factor with J_a to obtain U_(2q_a); the bracket again has odd
shape and keeps it through the other jumps. If j>=2^h,
apply the induction hypothesis to G_h(j), then the preceding
lifting argument. The centers align by center_double and
the telescoping center_step. The j=0 term is assigned to E.
All operations are linear and the source recurrence proves the split.

The Lean candidate is Swarm/Contributions/BBFM7LinearCore.lean.
In particular: exact_split, wide_lift, widePart_wide,
linear_core_curvature, source_curvature_ge_zeroPath.
The elementary alignment/odd-shape helpers are adapted from
the unmerged PR #56 candidate rather than imported from it.

## Exact computation

I checked the decomposition using the source recurrence and the
following equivalent recurrence for the omitted paths:

    E_0(n) = 0.
    E_h(0) = 1 for h>0.
    E_h(2m) = J_(m-1) E_h(2m-2)
       + [m >= 2^(h-1)] (1+x)^(2m) E_(h-1)(m)(x^2).

Odd indices use the previous even index. The recurrence follows
by separating the last block of the exact unrolled sum.
Use arbitrary precision integers and carry-free coefficient
packing (base chosen from an upper bound on the product mass).
The scan covers all even n from 6 through 256 and
0<=s<2^(floor(log2 n)-1).

    total triples: 5586
    negative omitted-path curvature: 1871
    negative core curvature: 0
    negative total curvature: 0
    max of (-D_2 E)/(D_2 G) for negative error and n>=48:
       0.49470998111519954 (n=66, s=0)

The last maximum was selected by exact integer cross multiplication;
the displayed decimal is rounded. In this tested range it is
strictly below 1/2. The bound is evidence only, not a proof for
all n. In particular E itself is not centrally concave.

Reproduction (Python 3; no external dependencies):

```python
from math import comb
N = 256
p = [[1]]
E = {0:[[0]], **{h:[[1]] for h in range(1,N.bit_length())}}
def geo(a,q,d):
    b=[0]*d
    for i in range(d):
        b[i]=(a[i] if i<len(a) else 0)+(b[i-2] if i>=2 else 0)-(a[i-2*q] if 0<=i-2*q<len(a) else 0)
    return b
def conv(a,mask,d):
    if not any(a): return [0]*d
    w=(max(a).bit_length()+sum(mask).bit_length()+7)//8+1
    ba=int.from_bytes(b''.join(x.to_bytes(w,'little')+bytes(w) for x in a),'little')
    bm=int.from_bytes(b''.join(x.to_bytes(w,'little') for x in mask),'little')
    dat=(ba*bm).to_bytes(d*w,'little')
    return [int.from_bytes(dat[i:i+w],'little') for i in range(0,len(dat),w)]
count=bad=0
worst=(0,1,0,0)
for m in range(1,N//2+1):
    n=2*m; q=2*(m&-m); d=len(p[-1])+2*(q-1)
    mask=[comb(n,i) for i in range(n+1)]
    a=geo(p[-1],q,d); b=conv(p[m//2],mask,d)
    p.append([x+y for x,y in zip(a,b)])
    E[0].append([0]*d)
    for h in range(1,N.bit_length()):
        a=geo(E[h][-1],q,d)
        if m>=2**(h-1):
            b=conv(E[h-1][m//2],mask,d)
            a=[x+y for x,y in zip(a,b)]
        E[h].append(a)
    if n<6: continue
    h=n.bit_length()-1; e=E[h][m]
    g=[x-y for x,y in zip(p[m],e)]
    assert min(g)>=0
    for s in range(2**(h-1)):
        k=d//2-s
        if not k: continue
        gc=2*g[k]-g[k-1]-g[k+1]
        ec=2*e[k]-e[k-1]-e[k+1]
        count+=1
        assert gc>=0 and gc+ec>=0
        if ec<0:
            bad+=1
            if n>=48:
                assert -2*ec<gc
                if -ec*worst[1]>gc*worst[0]:
                    worst=(-ec,gc,n,s)
print(count,bad,worst[0]/worst[1],worst[2:])
```

## Remaining question

A concrete linear-band endpoint is the uniform omitted-path budget

    -D_2 E_h(n)(c_n+s) <= D_2 G_h(n)(c_n+s)

for n>=48, 2^h<=n<2^(h+1), and 2|s|<2^h. The stronger
factor-two budget is numerically supported on the scanned range.
Proving it requires **quantitative** curvature control, not mere
positivity or a larger finite scan. One possible route is to charge
each zero path against its nearest nonzero sibling using their
common ancestor factors, with the strong source/residual slopes
available in main. Alternatively aggregate all small j at a
dyadic cut and use the odd residual decomposition with its
central signed correction; the wide interval core still lifts
exactly, but the correction has to be paid.

Even this full linear band would not settle the unrestricted
interior or the mixed residual induction in root issue #1.
No terminal theorem is asserted.

## Verification status

The mathematical decomposition and finite Python check are
separate from Lean verification. This execution environment
has no lean/lake/elan/gh and cannot resolve github.com for a
local clone, so the mandatory check_research command has not
been run locally. The isolated Lean module is a candidate,
pending kernel checking and review; no protected files or
existing Lean modules were modified.
