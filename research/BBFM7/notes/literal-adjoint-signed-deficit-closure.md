# Literal signed-deficit endpoint for every small-tilt cell

Refs #1, #314, #422, #428–#434; claim 7304553668. Pinned
#431 e2ff5a87ea99ef52822f945e6b7d400f1c307a0a (Research 46600725315
failed), common verified #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6.
The row soundness module BBFM7LiteralRowTransport is copied verbatim
from #428 c0ca583fc24ce19ef49a11f2b0d385543a95800d (blob
f457aa9c61eea8330207ffb8353a161185dc6577; #428 Research 46596175283
failed). This is a pinned dependency, not a modification to an existing
module. No existing/protected file or main branch is modified.

During this independent attempt #433 appeared. Its centered carry
and coarse logistic telescope overlap with our first two modules.
Do not count those as two independent mathematical advances. The
complementary delta here is the uniform ratio guard and the full
literal pivot/relative-window/capacity/row/rounding instantiation
through all four cuts and all 512 parameter cells, with no remaining
source-deficit assumption in the statement of actual_deficit_all_cells.
The new proof scripts are candidates, not checked Lean theorems.

## A. Exact adjoint and actual window

Write t_i=lambda*2^i, p_i=1/(1+exp(t_i)), L_i the actual lag,
e_i=excessOf m m L i, and a_i=2*t_i*(p_i-p_(i+1)).
The actual scaled mean deficit is X=sum a_i L_i. The actual
conditional cutoff gives L_0=e_0 and
L_(i+1)<=L_i/2+1/2+e_(i+1). No independence is used.

For any nonnegative weights A_i and finite horizon n,
c_i=sum_(j=i)^(n-1) A_j/2^(j-i), so c_i=A_i+c_(i+1)/2.
Subtract one from each lag. Then the interior carry inequality is
Y_(i+1)<=Y_i/2+e_(i+1). At the first index Y_0<=P/2+e_0,
with P the actual preceding lag (zero at the root).
Multiplication by c_i and telescoping prove
sum A_i L_i <= sum A_i + sum c_i e_i + c_0 P/2.
The sharper constant 1/2 sum c_i is valid as well on the literal
window; the above bound deliberately matches the unchanged checker.
For the exact source weights the adjoint has the closed form
c_i=2*t_i*(p_i-p_n). This is a dyadic logistic telescope, not a
Gaussian or independent-lag approximation.

For pivot h with u=lambda*2^h in (1/2,1], define
s=max(0,h-12), pad=max(0,12-h), n_c=cut+13, d=n_c-pad.
Then s+d=h+cut+1. Every selected row j>=pad is physical i=h+j-12,
and earlier relative rows have zero lag and excess. Because s*pad=0,
the padded carry recurrence is valid even at the first physical row.
The actual coefficients obey a_(s+i)<=row(a,b,pad+i).ac by the
pinned row_sound. The backward coefficients on these outward weights
are exactly the unchanged coeff in terms and uterms; their constant
is uinitial, and c_0/2 is exactly the carry coefficient in finePay.
Thus the actual source pointwise inequality required by the none
branch hdom holds with explicit actualFine and actualCoarse functions,
and not an assumed coupling.

## B. Fine and coarse obligations

The logistic derivative is -p(1-p), whose absolute value is at most
1/4. Hence a_i<=t_i^2/2. If s>0, t_s=u/4096<=1/4096.
The exact finite square sum is
sum_(i<s) t_i^2=(t_s^2-lambda^2)/3.
Consequently sum_(i<s) a_i<=1/(6*4096^2). On fine levels
p_i>=1/3 (exp(-t)>=1-t>=1/2); the already verified marginal
second moment of p_i L_i gives ||L_i||_2<=sqrt(27)<8.
This also applies to the actual preceding lag when s>0.
The directed row has ac<=tu^2/2+1/Q, Q=10^20, because the
actual min includes tu/4. With b<=1 and at most 17 selected rows,
sum ac/2^(j+1) <= (2^17-1)/(4*4096^2)+(1-2^-17)/Q
<1/512+1/Q. This proves both the literal fixed 1/40 and
variable finePay residual on the same joint law.

For a supported source path, L_i*t_i<=N=m*lambda. Therefore
sum_(i=s)^(s+h-1) a_i L_i <= 2*N*(p_s-p_(s+h)).
This identity telescopes the actual positive logistic drop. At the
first omitted high level i=h_pivot+7 the scale is 128*u>64.
For N<=400 the whole arbitrarily deep suffix is bounded by
800 exp(-64)<=800/2^64=25/576460752303423488<10^-8.
The in-table omitted rows obey a_i L_i<=r.ac*U/r.tl by literal
capacity, so the sum is <= sumQ up(r.ac*U/r.tl).
This proves the finite hcoarse and hence hdom with no coarse moment.
For U=none the same exact partition feeds #431's separate
actual_highPay_budget mean/L2 estimates, not an assumed hH or hH1.

## C. Uniform strict ratio guard and real cell instantiation

The selected relative row j never exceeds 16. For 0<=b<=1 its
upper stride x=b*2^j/4096 lies in [0,16]. We use a uniform
directed integer lower bound, not 128 unverified ratio decisions:
if x=a/b is a nonnegative rational <=16 then a<=16*b and the
integer lower seed Q*(b*2^32-a)/(b*2^32) is at least
floor(Q*(2^32-16)/2^32). Natural division and squaring preserve
the order of the first coordinate through all 32 squarings.
One small closed kernel decision attempts the integer lower bound
10^12 on the resulting scaled integer at x=16. Thus expBox(x).1
>=10^-8 for every x in [0,16]. The lower endpoint is <=1 by
the existing soundness theorem. Consequently pl=down(y/(1+y))
>=10^-9 and <=1/2, vl=down(pl*(1-pl))>=10^-10 and <=1/4.
The actual directed rho=up(1-2*vl) belongs to [0,1).
This also covers padded rows even when they do not correspond to
any actual lag. No guard on unused coarse rows is asserted.

The exact dyadic geometry gives physical time
lambda*2^(pivot+j-12)=u*2^j/4096 when pivot+j>=12.
From N>=128 and u<=1 the actual log depth is at least pivot+7,
so all coarse rows and the chosen window exist. The actual capacity
levelRow i m=m/2^i is <=floor(U/r.tl) in a finite band and <=m
in the none branch. All ratio and ac/pl/tl/tu comparisons follow
from the actual row formulas via row_sound. sqrtDown N0>0 follows
from sqrtRound_sound, because N0>=128 and the rounding step is 10^-20.

BBFM7LiteralDeficitClosure.actual_cell_dominator instantiates
#429 actual_finite_dominator_budget or #431 actual_unbounded_dominator_budget
with these actual witnesses. Its statement has only parameter
containment, not hdom, hres, hF, hH, hH1, moments, guard, or
comparison-law assumptions. This is the concrete source-level endpoint
rather than a conditional carry theorem.

## D. Componentwise minimum and all parameters

The four cut outputs are combined with exactly the executable
componentwise min in margin. A fixed actual moment is bounded by
every cut, so it is bounded by the min; no common optimizing cut is
assumed. deficitMin is definitionally that fold. The dyadic pivot
always exists by finite doubling; 128 adjacent closed boxes cover
[1/2,1], and the four count bands [128,144], [144,208], [208,400],
[400,infinity) cover the whole count range.

Let sigma=1 in the finite band and sqrt(Nactual) in the none band.
actual_deficit_all_cells asserts, for every real 0<lambda<=1/8,
Nactual=m*lambda>=128, a containing literal cell with
E[((X-4)/sigma)^2]<=A^2,
E[(X-4)_+/sigma]<=An,
E[((X-4)_+/sigma)^2]<=Ap^2,
where A,An,Ap are precisely the three outputs used by margin.
The expectation is the actual conditioned jointExpect in every term.
These are the source moment inputs for #427/#434; they are not the
signed Fourier integral or its positivity. With the literal lower
reference variance lambda^2 V>=Nactual*vl from #428, the first
inequality gives E[((X-4)/(lambda*sqrt V))^2] <=
A^2/(vl*N0) in finite bands and A^2/vl in the none band. The
normalization is exactly the normN in the existing checker.

## E. Reproducible exact diagnostics

Executed Python Fraction/integer diagnostics locally (not Lean):
2,176 selected row guards over 128 pivots; 512 pivot/cut choices;
14,336 supported padded lag paths at pivots 3,7,11,12,13,18,30;
840 exact logistic adjoint identities on finite rational z sequences.
Every assertion passed. Max carry coefficient =
401519114145561660759/3276800000000000000000000;
max fine residual =
1204654998686684982277/1228800000000000000000000 <1/40.
Minimum selected directed exp lower =
5626758567943/50000000000000000000 >10^-8;
maximum rho =12499997186621349237/12500000000000000000 <1.
These are diagnostics of the algebra, row formulas and pointwise
support bounds, not a full margin replay or kernel verification.

~~~python
from fractions import Fraction as F
from random import Random
Q=10**20
def down(x): return F((x*Q).__floor__(),Q)
def up(x): return -down(-x)
def expbox(x):
    if not 0<=x<=2**32: return F(0),F(1)
    a,b=x.numerator,x.denominator; d=b*2**32
    l=Q*(d-a)//d; h=(Q*d+d+a-1)//(d+a)
    for _ in range(32):
        l=l*l//Q; h=(h*h+Q-1)//Q
    return F(l,Q),F(h,Q)
def row(a,b,j):
    tl=a*F(2**j,4096); tu=b*F(2**j,4096)
    yl=expbox(tu)[0]; yh=expbox(tl)[1]
    pl=down(yl/(1+yl)); ph=up(yh/(1+yh))
    p2l=down(yl*yl/(1+yl*yl))
    vl=down(pl*(1-pl)); rho=up(1-2*vl)
    ac=max(F(0),up(2*tu*min(ph-p2l,
      yh*(1-yl)/((1+yl)*(1+yl*yl)),tu/4)))
    return ac,rho,tl,tu
rng=Random(714314); checks=guards=0
maxcarry=F(0); minlo=F(1); maxrho=F(0); maxres=F(0)
for i in range(128):
    a,b=F(128+i,256),F(129+i,256)
    rows=[row(a,b,j) for j in range(19)]
    for j in range(17):
        A,rho,tl,tu=rows[j]
        assert 0<=rho<1 and 0<=A<=tu*tu/2+F(1,Q)
        assert F(1,10**8)<=expbox(tu)[0]
        minlo=min(minlo,expbox(tu)[0])
        maxrho=max(maxrho,rho); guards+=1
    for cut in range(1,5):
        n=cut+13; A=[r[0] for r in rows[:n]]
        c=[sum((A[j]/2**(j-q) for j in range(q,n)),F(0))
           for q in range(n)]
        adj=[F(0)]*(n+1)
        for q in reversed(range(n)):
            adj[q]=A[q]+adj[q+1]/2
        assert c==adj[:-1]
        cp=adj[0]/2
        assert cp==sum((A[j]/2**(j+1) for j in range(n)),F(0))
        assert cp<=F(1,512)+F(1,Q)
        res=F(4,3*4096**2)+8*cp; assert res<F(1,40)
        maxcarry=max(maxcarry,cp); maxres=max(maxres,res)
        for pivot in (3,7,11,12,13,18,30):
            m=256*2**pivot; D=m.bit_length()
            s=max(0,pivot-12); pad=max(0,12-pivot); d=n-pad
            assert s+d==pivot+cut+1 and pivot+7<=D
            for _ in range(4):
                L=[]; E=[]
                for k in range(D):
                    M=m//2**k
                    low=0 if k==0 else M-(m//2**(k-1)-L[-1])//2
                    l=rng.randrange(low,M+1)
                    L.append(l); E.append(l-low)
                P=L[s-1] if s else 0
                ep=[0]*pad+E[s:s+d]; lp=[0]*pad+L[s:s+d]
                lhs=sum((a*l for a,l in zip(A,lp)),F(0))
                centered=sum((a*(l-1) for a,l in zip(A,lp)),F(0))
                rhs=sum((q*e for q,e in zip(c,ep)),F(0))+cp*P
                assert centered<=rhs and lhs<=sum(A)+rhs
                assert lhs<=sum((q*e for q,e in zip(c,ep)),F(0))+sum(c)/2+cp*P
                checks+=1
exact=0
for z in (F(1,2),F(2,3),F(7,8),F(999,1000)):
    for D in range(1,10):
        f=[z**(2**i)/(1+z**(2**i)) for i in range(D+1)]
        A=[2*2**i*(f[i]-f[i+1]) for i in range(D)]
        for i in range(D):
            for n in range(D-i+1):
                assert sum((A[i+j]/2**j for j in range(n)),F(0))==2*2**i*(f[i]-f[i+n])
                exact+=1
        for s in range(D):
            for h in range(D-s+1):
                assert sum((f[i]-f[i+1] for i in range(s,s+h)),F(0))==f[s]-f[s+h]
assert F(800,2**64)<F(1,10**8)
print(guards,checks,exact,maxcarry,maxres,minlo,maxrho)
~~~

## F. Verification boundary

The local environment has no lean, lake, or gh, and git ls-remote
fails DNS. Therefore mandatory check_research.py --base origin/main,
kernel replay, and axiom audit could not be executed locally. No
new theorem is claimed compiled or accepted. Inherited #431 and
#428 exact-head CI failed. These scripts require exact-head Research
CI and peer review, including all inherited failures. #433 provides
an independent overlapping derivation; use only verified modules
when integrating, and retain the unique actual cell construction
from this branch if it passes.

Remaining for the original hlow_margin: (i) kernel verification of
this actual moment endpoint and #432's D transport, (ii) actual
angular and selected-layer recovery witnesses plus directed
quadrature/slab and Gaussian tail transport (including #434),
(iii) actual kernel acceptance of every #422 margin cell, (iv)
the final literal signed integral and source LC conclusion. No
claim of hlow_margin discharge, full curvature, or terminal
Swarm.Results.BBFM7.proof. Keep #314 and #1 open.
