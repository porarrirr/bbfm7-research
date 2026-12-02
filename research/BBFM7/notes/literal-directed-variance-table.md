# Literal directed variance-displacement table on the actual joint law

Root #1, task #314, claim 7304610097. Pinned #428 head
c0ca583fc24ce19ef49a11f2b0d385543a95800d (Research 46596175283 failed);
its verified common base is #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
(Research 46587606637 success). No existing or protected files changed.
This is a distinct route from #424: keep the literal #422 checker,
including its sharper D table, rather than change D to 1 or 1/N.
No combination or integration of other agent branches is attempted.

## 1. Exact normalized variance transport, with no independent lags

Write n=m*lambda, t_i=lambda*2^i, L_i the actual conditioned lag,
M_i=floor(m/2^i), p(t)=1/(1+exp(t)), v(t)=p(t)*(1-p(t)).
The verified marginal bound of #292 and literal support give

    A_i = E[L_i] >= 0,
    A_i*t_i <= M_i*t_i <= n,
    p(t_i)*A_i <= 3/2.

These are statements under the SAME finite jointExpect measure. In
particular neither the lag vector nor its coordinates are replaced
by independent random variables. The actual signed variance change
is exactly

    lambda^2*E[varShift] =
      sum_i t_i^2*(4*v(2*t_i)-2*v(t_i))*A_i.

For any s>0, by linearity and discarding only negative terms, it is
bounded after division by s by the sum of

    K(n,s,t) =
      t^2*max(0,4*v(2*t)-2*v(t))
        *min(n/(s*t), (3/2)/(p(t)*s)).

This single formula handles the finite bands (s=1) AND the unbounded
band (s=n). It bounds a signed expectation; it does not require
controlling the absolute variance displacement.

## 2. Both infinite-depth tails are analytic

For t>=0, v(2t)<=v(t)<=p(t). Thus

    K(n,s,t) <= 3*t^2/s.

The pivot u=lambda*2^pivot is in (1/2,1]. The omitted fine indices
have t_i below u/4096. Their finite geometric sum is bounded by

    sum_omitted 3*t_i^2/s
      <= u^2/(4096^2*s) <= 1/(4096^2*s).

This is strictly less than the existing #422 10^-5/s pad, with no
exponential enclosure required at the missing fine levels.

At all omitted coarse indices t>=64. Put y=exp(-t). Then y<=1/8
(by exp(t)>=1+t), v(t)=y/(1+y)^2>=y/4 and v(2t)<=y^2.
Consequently 4*v(2t)<=4*y^2<=y/2<=2*v(t).
The positive part vanishes IDENTICALLY. No tail truncation or limit.

## 3. The exact existing table, including the unbounded case

For a table row r, #428's RowSound encloses t by [tl,tu], p(t)
from below by pl>=0, and t^2*max(0,4*v(2t)-2*v(t)) from above by vd.

Choose W,L as follows:

    finite [N0,U]: s=1, W=U, L=1
    unbounded [N0,infinity): s=n, W=1, L=N0.

In both cases n/s<=W, L<=s. Therefore

    K(n,s,t) <= vd*min(W/tl, (3/2)/(pl*L))   if pl>0
              <= vd*W/tl                    otherwise.

The two cap terms are alternative upper bounds; the minimum is safe.
Apply the original directed up. The resulting row payment and pad
are exactly the D let-expression in DirectedScalarReplay.margin
(including the pl=0 case). No new statistic is introduced. The
fine and coarse tails above work for arbitrary finite actual depth,
even when initial relative rows are absent.

The module defines literalD by the verbatim original expression,
proves its equality to the normalized tableD, and attempts
actual_literal_D. Using the literal #428 lower variance inequality
n*vl<=lambda^2*V, set B=N0 for finite cells and B=1 for the
unbounded band. Then s*B<=n. Since D>=0, normalization yields

    E[varShift/V] =
      ((lambda^2/s)*E[varShift]) * s/(lambda^2*V)
      <= D*s/(lambda^2*V) <= D/(vl*B).

This is precisely the hD input of #427's
hlow_margin_from_scalar_certificate, with the #422 base
expression's normN. The endpoint actual_hD_from_literal_table
has only the cell containment, tilt and positive vl guard
(not an assumed variance/moment inequality).

## 4. Independent exact diagnostics and reproducer

All 512 cells' D expressions were independently recomputed by
Python Fraction and compared to the normalized formula. The exact
range of D*L was

    min = 9955581892276791349/20000000000000000000
    max = 90748093910119361/125000000000000000

so 49/100 < D*L < 73/100 in every cell. In particular substituting
D=1 (or 1/N0 on the unbounded band) would increase the original
payment; the #424 route must be treated as a separate scalar replay.
At each cell's two endpoints and midpoint, and three sampled
count values, 4608 aggregate and 87552 row-wise upper bounds
passed. A tighter independent exp enclosure was used for K,
not floating-point evaluation. These are exact arithmetic diagnostics
of the D transport only, NOT proof of all continuous boxes, NOT
full curvature replay, and NOT Lean kernel acceptance. The
continuous proof is Sections 1-3 and the Lean candidate.

Reproduce with Python 3 (standard library only):

~~~python
from fractions import Fraction as F
from functools import lru_cache
Q=10**20
def down(x): return F((x*Q).__floor__(),Q)
def up(x): return -down(-x)
def ceil(a,b): return (a+b-1)//b
@lru_cache(None)
def eb(x,q=Q,k=32):
    if x<0 or x>2**k: return F(0),F(1)
    a,b=x.numerator,x.denominator*2**k
    l,h=q*(b-a)//b,ceil(q*b,b+a)
    for _ in range(k): l,h=l*l//q,ceil(h*h,q)
    return F(l,q),F(h,q)
def row(a,b,j):
    w=F(2**j,4096); tl,tu=a*w,b*w
    yl,yh=eb(tu)[0],eb(tl)[1]
    pl=down(yl/(1+yl)); vl=down(pl*(1-pl))
    p2h=up(yh*yh/(1+yh*yh))
    x=min(F(1,2),p2h)
    v2h=min(F(1,4),up(x*(1-x)))
    return tl,pl,up(tu*tu*max(F(0),4*v2h-2*vl))
def pay(r,N,U,normalized):
    tl,pl,vd=r
    W,L=(F(1),N) if U is None else (U,F(1))
    c=W/tl
    if pl>0:
        cap=F(3,2)/(pl*L) if normalized else (
            F(3,2)/(pl*N) if U is None else F(3,2)/pl)
        c=min(c,cap)
    return up(vd*c)
def ku(t,n,s):
    yl,yh=eb(t,10**50,64)
    pl=yl/(1+yl); p2=yh*yh/(1+yh*yh)
    C=t*t*max(F(0),4*p2*(1-p2)-2*pl*(1-pl))
    c=n/(s*t)
    if pl>0: c=min(c,F(3,2)/(pl*s))
    return C*c
assert F(1,4096**2)<F(1,10**5)
ds=[]; checks=rows=0
for N,U in [(F(128),F(144)),(F(144),F(208)),
            (F(208),F(400)),(F(400),None)]:
    L=N if U is None else F(1)
    for i in range(128):
        a,b=F(128+i,256),F(129+i,256)
        rs=[row(a,b,j) for j in range(19)]
        pays=[pay(r,N,U,False) for r in rs]
        assert pays==[pay(r,N,U,True) for r in rs]
        D=sum(pays)+F(1,10**5)/L
        ds.append(D*L)
        for u in (a,(a+b)/2,b):
            for n in ((N,2*N,10*N) if U is None else (N,(N+U)/2,U)):
                s=n if U is None else F(1)
                ks=[ku(u*F(2**j,4096),n,s) for j in range(19)]
                assert all(x<=y for x,y in zip(ks,pays))
                assert sum(ks)+F(1,4096**2)/s<=D
                rows+=19; checks+=1
print(len(ds),checks,rows,min(ds),max(ds))
~~~

## 5. Verification boundary and handoff

Local lean/lake/gh are not installed; direct git ls-remote fails DNS.
The mandatory check_research.py, Lean compilation, kernel replay and
axiom audit could not run locally. The new Lean code is an uncompiled
proof candidate, and #428 inherits known CI failures. Require exact-head
Research CI and independent review. The reported 512-cell count is
the D-specific arithmetic diagnostic, not acceptance of cellAccepted.

Next: after verifying #428 and this module, instantiate #427's hD
using actual_hD_from_literal_table with its concrete cell. This leaves
the actual signed mean-deficit budgets, selected angular/slab and
outward quadrature transports, full scalar replay and final margin.
Neither hlow_margin nor the terminal conjecture is discharged.
Keep #314 and #1 open.
