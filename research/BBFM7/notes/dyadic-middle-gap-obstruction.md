# Middle-region obstruction to a monotone reverse gap

Status: exact external computation, not a Lean proof or refutation of BBFM7.

Base: `076a1cd75734ec8b7b2f9411fd373035d2ce6d27`. See #1, #104, #105.
Write P_r = numB(2r) and C_r = (1+X)*residual(2r). For indices strictly
below the center, C_r and P_r agree by the existing off-center coefficient
identity. Use the literal envelope and gap in BBFM7ReverseBernoulli.lean,
with p=4r+2 and zero back value at index 0.

A tempting sufficient condition for the negative-variation budget is that
g_0 >= 0 and all successive differences of g up to k are nonnegative.
Indeed, writing d_j = g_j-g_{j-1}, with g_{-1}=d_{-1}=0, gives
max(0,d_{j-1}-d_j) <= d_{j-1}. Summing shows
V_k <= g_{k-1} <= g_k (with the obvious zero-index convention).
However, the monotonicity assumption is false even in the genuine middle,
with the preceding doubled-PC induction premise satisfied numerically.

Exact witness: r=128, source n=256, next induction m=129, k=863,
center=1024, p=514. Both k and k+1 are strictly below center.
k+2^floor(log2 r)=991<1024, so the witness is outside the linear central
band in #104, and r<32*(k+2)^3 as required by the reverse middle
obstruction of #105. The gap satisfies

    0 < g_863 < g_862,
    999939/1000000 <= g_863/g_862 < 999940/1000000.

Nevertheless V_863 <= g_863 still holds: the certified upper bound
on V_863/g_863 is less than 0.005130. The original LC inequality is
strict there, and the full support satisfies the preceding PC inequality
at parameter 511. Thus this is a failure of a proposed simplification,
not a counterexample to either remaining obstruction or to BBFM7.

Reproduce using only Python standard-library integer and rational arithmetic.
The recurrence is numB_even_recurrence together with the exact jump
and odd-parameter identities (P_0=1). No floating arithmetic is used in
the assertions.

```python
from math import comb
from fractions import Fraction
from functools import lru_cache

@lru_cache(None)
def row(r):
    if r == 0:
        return [1]
    prev, half = row(r-1), row(r//2)
    L = 2*(r & -r)
    n = 2*r
    d = n+2*(len(half)-1)
    assert d == len(prev)-1+2*(L-1)
    a = [0]*(d+1)
    for j,v in enumerate(prev):
        for t in range(L):
            a[j+2*t] += v
    binom = [comb(n,j) for j in range(n+1)]
    for i,v in enumerate(half):
        for j,b in enumerate(binom):
            a[2*i+j] += v*b
    return a

def envelope(p,x,y):
    return Fraction(x*y, x+y)+Fraction(x*y*(x-y)**2,(p-2)*(x+y)**3)

r,k=128,863
P=row(r)
c=(len(P)-1)//2
p=4*r+2
assert c==1024 and k+1<c
assert k+(1<<(r.bit_length()-1))<c
assert r<32*(k+2)**3 and 2*r<16*(k+2)**3
assert P==P[::-1]
g=lambda j: P[j]-envelope(p,P[j],P[j+1])-envelope(p,P[j-1],P[j])
a,b=g(k-1),g(k)
assert 0<b<a
assert Fraction(999939,1000000)<=b/a<Fraction(999940,1000000)

# Let E_j=floor(S*envelope_j) and D_j=S*C_j-E_j-E_{j-1}.
# D_j-2 <= S*g_j <= D_j; hence S*Delta^2 g_j >= Delta^2 D_j-4.
# Accumulating the positive parts gives an upper bound U on S*V_k.
S=2**32
D0=D1=U=oldE=0
for j in range(k+1):
    E=(S*envelope(p,P[j],P[j+1])).__floor__()
    D=S*P[j]-oldE-E
    U+=max(0,4-(D-2*D1+D0))
    D0,D1,oldE=D1,D,E
assert D1>2 and U<=D1-2
assert Fraction(U,D1-2)<Fraction(5130,1000000)
assert P[k]**2>P[k-1]*P[k+1]
Q=[0]+P+[0]
assert all(511*(y*y-x*z)>=(y-x)*(z-y)
           for x,y,z in zip(Q,Q[1:],Q[2:]))
print("exact witness confirmed")
```

An independent GMP integer scan of the recurrence through r=544 (n=1088)
found no violations of original LC, doubled-PC, the mixed-slope bound or
the interval-certified variation budget on 1,213,752 tested strict
lower-half interior positions for r=49..544 (the variation check also
includes k=0). This is bounded computational evidence only, not a new
Lean-certified range or an all-parameter argument.

Next: directly control accumulated negative second variation across dyadic
shoulders rather than assuming monotonicity, and prove the middle mixed-slope
determinant. The two hypotheses in the actual #105 endpoint remain open.
The research check could not be run locally because lean, lake, elan, and
gh are absent, and GitHub DNS is unavailable in the execution container.
Repository operations used the GitHub connector. No protected files or
Lean source were modified. Run `python3 scripts/check_research.py --base origin/main`
in a checkout with the pinned toolchain before merging.
