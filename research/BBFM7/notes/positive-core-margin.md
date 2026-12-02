# Positive double quotient and pointwise suppression of the exceptional block

Issue: #1 (BBFM7). Independent route, not a proof or refutation of the target.
Lean code is a candidate awaiting kernel checking; the arithmetic experiment
below was executed with GMP.

## Exact decomposition

Write (P_m=\mathrm{numB}(2m)) and
[
T_n=\prod_{j\ge1}(1+X^{2^j})^{\lfloor n/2^j\rfloor}.
]
(The finite range in Lean is (1\le j\le n).)
This is the literal summand for the partition consisting entirely of ones.
In contrast to a center-monomial correction, this polynomial is nonnegative
and has only even powers. Every other partition of an even integer has at
least two available unit slots. Set
[
V_0=0,\qquad
V_{m+1}=J_m V_m+(1+X)^{2m}\mathrm{numB}(m+1)(X^2).
]
The source recurrence and (T_{2m+2}=J_mT_{2m}) imply
[
P_m=T_{2m}+(1+X)^2 V_m.
]
Both summands are nonnegative; in particular the double quotient (V_m)
does not require signed division, a variation inequality or a residual
positivity theorem. Its support for (m\ge2) is the full interval
(0,\ldots,2c(2m)-2): the last summand is positive throughout this interval
by the existing binomial-comp-square shape and positivity lemmas. The
decomposition bounds the upper end since every coefficient of both
summands is nonnegative.

## Uniform coefficientwise error bound

Let (p) be any binary partition of (n), and (a_j) its multiplicity of
(2^j). Put
[
R_p=\prod_{j\ge1}(1+X^{2^j})^{a_j},\quad
H_p=\prod_{j\ge1}(1+X^{2^j})^{\lfloor n/2^j\rfloor-a_j}.
]
The multiplicity bound gives (T_n=R_p H_p). The weight identity gives
(d=n-a_0=\sum_{j\ge1}2^j a_j). The actual summand is
(h_p=(1+X)^d H_p).
For every positive integer (s), (1+X^s\preceq(1+X)^s) in the
coefficientwise order. Multiplication of nonnegative polynomials preserves
that order. Thus (R_p\preceq(1+X)^d), hence (T_n\preceq h_p).
Summing over the actual source partitions proves the all-index inequality
[
\boxed{b(n)[X^k]T_n\le [X^k]\mathrm{numB}(n)\quad(n,k\ge0).}
]
Here (b(n)=[X^0]\mathrm{numB}(n)) is the binary partition count. There is
no asymptotic error, no central-region restriction, and no LC assumption.

Furthermore (b(2m+2)=b(2m)+b(m+1)), monotonicity and odd/even equality
give
[
b(n)\ge(\lfloor n/4\rfloor+1)b(\lfloor n/4\rfloor).
]
Iterating yields (b(n)\ge(q+1)^d) for all natural (q,d,n)
with (4^d q\le n). In particular the relative error of discarding
(T_n) tends to zero faster than any fixed inverse polynomial in (n),
uniformly over all coefficients. This does not depend on a saddle
approximation or on where the coefficient lies.

## A quantitative sufficient criterion for the target

For a zero-extended sequence (f), let (\Delta f_k=f_k^2-f_{k-1}f_{k+1}).
Say it has relative margin (M\ge1) if (M\Delta f_k\ge f_k^2)
for every integer (k). If its positive support is an interval, the
margin implies ordinary LC, which gives
(ad\le bc) for four consecutive entries (a,b,c,d). For interior
positive (b,c) this follows by multiplying (ac\le b^2) and
(bd\le c^2), then canceling (bc); if an endpoint is zero it is
immediate. Therefore for Bernoulli smoothing (g_k=f_k+f_{k-1}),
[
\Delta g_k=(b^2-ac)+(c^2-bd)+(bc-ad),
\qquad 2M\Delta g_k\ge2(b^2+c^2)\ge(b+c)^2.
]
Two factors give margin (4M).

Let (F=(1+X)^2V_m), (T=T_{2m}), (P=F+T), (B=b(2m)).
Pointwise domination gives ((B-1)P_j\le BF_j).
If (F_k^2\le M'\Delta F_k) and (B\ge2M'\), then
[
M'(B-1)^2P_{k-1}P_{k+1}
\le (M'-1)B^2 F_k^2
\le M'(B-1)^2P_k^2.
]
The second inequality uses
(M'(B-1)^2-(M'-1)B^2=B(B-2M')+M'\ge0).
Cancel the positive scalar. In consequence a relative margin (M) for
the positive core and (b(2m)\ge8M) suffice for LC of the original source.

At every even (k) the error is easier still: (T_{k-1}=T_{k+1}=0),
so ordinary LC of (F) alone suffices. For odd (k), the exact necessary
and sufficient budget is
[
\Delta F_k\ge F_{k-1}T_{k+1}+F_{k+1}T_{k-1}+T_{k-1}T_{k+1}.
]
This is the remaining source-specific curvature question; the error
bound is uniform rather than a localized center estimate.

The two candidate Lean modules contain the decomposition, domination,
partition-count growth, margin closure, perturbation lemma, support
and the conditional source transfer. They do not assert the conjecture.

## Exact numerical experiment

Executed the source recurrence using nonnegative integer polynomial
packing (GMP), through even n=256. Let (D=\deg P_m). Checked n=100,
102,...,256 and (1\le k<D/2), a total of 44,088 lower-half interior
positions. For the odd-degree quotient (Q=(1+X)V_m) and the even-degree
core (V_m):

* no ordinary LC violations;
* no violations of ( (2n+2)\Delta f_k\ge(f_k-f_{k-1})(f_{k+1}-f_k));
* no violations of ( (D+1)^2\Delta V_k\ge V_k^2);
* 93 violations of the stronger (n^2\Delta V_k\ge V_k^2);
* no odd-index violations of the exact perturbation budget; in fact
  multiplying its right side by (2n) still gave no violation.

All coefficients also satisfy (b(n)T_k\le P_k) in this range. Checked
both packed identities (P=T+(1+X)Q), (Q=(1+X)V) exactly. The maximum
observed (V_k^2/\Delta V_k) was approximately 80123.3. Maximum observed
ratio of the odd-index perturbation to the smoothed gap was about
0.000113885. The latter ratios are for scale only; the reported zero
violation counts were comparisons of exact integers.

Reproduction (Python reference, slower than the GMP packed experiment):

```python
from math import comb

def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i+j] += x*y
    return out

def add(a,b):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a): c[i]+=x
    for i,x in enumerate(b): c[i]+=x
    return c

def dilate(a):
    b=[0]*(2*len(a)-1)
    b[::2]=a
    return b

P=[[1]]
T=[1]
Q=[0]
V=[0]
counts=dict(tested=0, badQ=0,badV=0,badQpc=0,badVpc=0,
            badVdegree=0,badVn2=0,badBudget=0,badDom=0)
for m in range(1,129):
    n=2*m
    L=2*(m&-m)
    J=dilate([1]*L)
    H=dilate(P[m//2])
    def block(r):
        return mul([comb(r,k) for k in range(r+1)],H)
    p=add(mul(P[-1],J),block(n))
    P.append(p)
    T=mul(T,J)
    Q=add(mul(Q,J),block(n-1))
    V=add(mul(V,J),block(n-2))
    if n<100: continue
    # Strip zero padding before comparing polynomials.
    def trim(a):
        while len(a)>1 and a[-1]==0: a.pop()
        return a
    assert trim(add(T,mul([1,1],Q)))==trim(p[:])
    assert trim(mul([1,1],V))==trim(Q[:])
    a=p[:]; q=Q+[0]*len(a); v=V+[0]*len(a); t=T+[0]*len(a)
    assert all(a[0]*t[k]<=a[k] for k in range(len(a)))
    for k in range(1,len(a)//2):
        counts["tested"]+=1
        for f,name in [(q,"Q"),(v,"V")]:
            x,y,z=f[k-1:k+2]
            gap=y*y-x*z
            counts["bad"+name]+=gap<0
            counts["bad"+name+"pc"]+=(2*n+2)*gap<(y-x)*(z-y)
            if name=="V":
                counts["badVdegree"]+=len(a)**2*gap<y*y
                counts["badVn2"]+=n*n*gap<y*y
        if k%2:
            l=q[k-1]+(q[k-2] if k>=2 else 0)
            b=q[k]+q[k-1]
            r=q[k+1]+q[k]
            budget=l*t[k+1]+r*t[k-1]+t[k-1]*t[k+1]
            gap=b*b-l*r
            counts["badBudget"]+=gap<budget
            counts["badDom"]+=gap<2*n*budget
print(counts)
```

## Remaining mathematical work

1. Prove a polynomial relative margin for (V_m), especially in the
   growing central-width region and across the dyadic jumps. The
   experimental (M=(D+1)^2) is a proposed sufficient invariant, not a
   theorem. The stronger (n^2) choice is already ruled out.
2. The partition-count bound absorbs any fixed polynomial margin
   eventually, but the cutoff from the crude bound is large. Use the
   exact odd-index budget or an improved partition-count estimate to
   avoid an impractical finite bridge.
3. It may be profitable to keep the last binomial block and recursively
   propagate the relative margin rather than proving LC separately
   for the ordinary signed residuals. The sparse-jump step still needs
   a genuine source-sensitive argument: arbitrary even dilation does
   not preserve LC.

In this verification branch the two Lean modules were repaired for the
pinned Lean 4.34.0-rc2 toolchain and kernel-checked successfully:
`python3 scripts/check_research.py --base origin/main` completed the
full build (3244 jobs), replayed all contribution modules with
`leanchecker`, and reported `BBFM7: open`. The branch uses only new
contribution modules and this note. This certifies the decomposition,
uniform domination, support interval, and conditional margin reduction;
it does not certify the still-open relative-margin hypothesis.
