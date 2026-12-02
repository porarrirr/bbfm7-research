# Concrete angular witnesses and literal integral transport

Root #1, task #314, claim 7304757785. Branch based on #428 exact
c0ca583fc24ce19ef49a11f2b0d385543a95800d. The five imported analytic
modules are exact blob copies from #427
9482c7d7837f5177917e9f728f9803e4b1eb8354. The four imported directed
quadrature/cross modules (including the two #418 dependencies) are
exact blob copies from #434 ea184f02de11c62ccf7b7690369e9135aaf9f411.
No dependency branches are merged and no existing/protected files are
modified. Relative to these dependencies the new research is four
Lean modules and this note, not an integration/CI-repair claim.

## 1. Physical angular table

Write n=m*lambda, t_i=lambda*2^i, M_i=floor(m/2^i), and let
u=lambda*2^pivot in (1/2,1]. The checker drops every relative row j<9.
Its only potentially selected rows are j=9,...,18. They correspond
bijectively to actual indices i=pivot-3+(j-9). Since pivot>=3 and
depth>=pivot+7, each such index exists, even when the early fine
relative rows are absent. Thus the angular table needs NO fine-tail
error or stochastic comparison for missing rows. Set all other real
o_i,g_i to zero.

The exact #422 group uses o=down(2*vl*sinc(beta*tu/2)^2) and
g=down(4*v2l*sinc(beta*tu)^2) (beta=0 for the Gaussian), and skips
beta*tu>2. RowSound and monotonicity/nonnegativity of sinc7 on [0,2]
give nonnegative o,g bounded by the real original/merged angular
coefficients, with no supplied physical row premise.

The exact integer floor satisfies

    M_i*t_i >= n-t_i
    n*tl*(1-tu/N0) <= M_i*t_i^2
    M_i >= N0/tu-1 > 0

because tl<=t_i<=tu<=64 and N0>=128. All directions matter:
the capacity upper bound M_i<=n/t_i would not justify lower damping.

For delta>0, define raw(delta) as the sum of the literal
down(tl*min(o,g)*(1-tu/N0)/delta) over the selected group list.
The finite sum comparison gives

    n*raw(delta)*delta <= 2*lambda^2*groupBase.

Using lambda^2 V<=n*vu proves the *actual* damp inequality

    damp*V + q*(9/32)/lambda^2 <= groupBase

for the unchanged damp with delta=2 and q=0 or 2. The finite
Gaussian amin uses delta=1, not twice the rounded delta=2 term.
The none-band amin uses down(2*damp). Both give
(amin/2)*V<=groupBase and hence the existing 16/25 reserve guard.

## 2. Exact single-layer witnesses and a rounding gap

At each retained group the actual normalized lag fraction has upper
bound min(1,(3/2)/(p(t_i)*M_i)). Since pl<=p(t_i) and
M_i>=N0/tu-1>0, this is <= the exact checker frac, including pl=0.
No independence of actual lags is used.

Let

    x = tl*max(0,o-g)*(1-tu/N0)/(2*vu).

The checker calls reward for power 1 and power 2 separately, setting
e_power=down(power*x). Its admissible real AngularCell.extra is

    C_power=e_power/power <= x.

Therefore C_power*V<=M_i*(2^i)^2*max(0,o_i-g_i)/2.
It is not generally valid to reuse C_1 when the checker computes
the power-2 reward: down(2*x) may EXCEED 2*down(x), which would
make the claimed exponential upper envelope too small. The exact
integer difference is either zero or one grid unit. We avoid it
entirely by using C_2=e_2/2. This is a soundness correction, not
a new scalar margin or threshold.

Every row candidate and the initial J have actual AngularOK witnesses.
For the initial J use j=0, extra=0, frac=1. The literal fold chooses
the minimum of previous and new payments; the witness is carried
along inductively, with a separate witness for each moment/power.
For beta=0 and amin>=16/25 the same construction gives GaussianOK.

## 3. The real envelope, not just its integral

#427 uses evenMoment (a real secant/tail expression) in its actual
integral theorem. #434 proves the directed rational moment bounds
the integral. Two upper bounds on the same integral do not imply
that either bounds the other. We explicitly compare the expressions.

For the finite arc, the two squared-frequency secant weights are
exactly rational by mass/secantMass, nonnegative by
secant_mass_bounds. expBox_sound then bounds each term and up
bounds their sum. For the tail, the real recurrence has the exact
same positive coefficient and boundary term as the directed fold.
At a=0 its full integral is exact; at a>0 the initial min of
full integral and the Mills upper bound is compared termwise.
Induction gives evenMoment<=moment. The needed sqrtDown>0 is
supplied by #434's positive grid lower bound, not by a false
assertion that every positive rational d has a positive rounded root.

With that comparison, directed_reward_witness and
directed_gaussian_witness need no angular or quadrature hypothesis.
The individual actual arc endpoint candidates are:
literal_fourth_arc, literal_pair_arc, literal_cross_arc,
literal_middle_arc, literal_gaussian_tail, literal_gaussian_lattice.

For the signed cross term the actual #427 integral is bounded for
EVERY positive Young T, using the power-2 witness C_2. Let J be the
literal base moment and K the literal squared reward. The real
squarePayment<=K and evenMoment<=J. Apply #434's directed_cross_sound
to obtain exactly up(min(An*J,Ap*sqrtUp(J*K))), also if Ap,J,K vanish.
The code treats bx=0 separately and otherwise divides the actual
cross integral by bx. No assumption of independent actual lags,
mixed integral positivity, or a fixed Young witness is introduced.

## 4. Exact handoff to the final cell theorem

#435 actual_deficit_all_cells (head
8cbb8e58b366978b44584014a0cdedc0f24b0ca3) returns all three real
signed-displacement moment bounds for the exact selected cell and
componentwise minimum. Set normN=N0 in finite bands, 1 for none;
scale=1 or sqrt(n), respectively. With n*vl<=lambda^2 V:

    D0=D/(vl*normN)                        (#432)
    A0^2=A^2/(vl*normN)                    (#435)
    b4=B4/(24*vl^2*N0)
    b3^2/2=B3^2/(72*vl^3*N0)
    bx=B3/(6*vl^2*N0)                      (finite)
    bx=B3/(6*vl^2*sqrtDown(N0))             (none)

The actual Taylor max-group costs must be matched to these expressions
using #428 (not an independent-bit model). The none scale is sqrt(n),
not sqrt(N0). The lower and upper normalized frequency enclosures are
smin=sqrtDown(N0*vl), smax=sqrtUp(U*vu) when U is finite. #434 provides
9/29 moving slab geometry, including empty clamped middle intervals.
The endpoints here give the literal directed reward on each actual
slab, including the one full low arc at beta=9/32. Independently take
the minimum of the slab sum and the full-arc bound, as the checker
does; do not require the same minimizing row or partition.
The reference lattice multiplier 1/(12V) is <=1/(768*N0*vl)
because lambda<=1/8. #421 supplies the literal high-tail payments.
The remaining terminal step is to extract the exact positive base
and margin guards from all accepted cells, sum these payments, and
apply #427/#410 with the actual normalized signed moments. This note
does not assert that this final Lean theorem or all cell acceptance
has been completed.

## 5. Reproducible exact arithmetic diagnostic

Executed locally with Python 3 Fraction, no float arithmetic:

    cells 512 group evaluations 113120 physical-base sample checks 59904
    rounding discrepancies 18681 eligible power-two discrepancies 12836
    min damp 2943363515174805029/20000000000000000000
    min amin 64442819654456823149/100000000000000000000

All 512 closed cells' *angular* guards, and 59,904 physical-base
comparisons at midpoint and pivot depths 3,20,60 passed. The
113,120 row comparisons use a tighter directed exp interval at the
sampled midpoint; there are 12,836 eligible power-two candidates
with strict down(2*x)>2*down(x). These are exact rational diagnostic
checks, NOT proof of continuous coverage (Sections 1-3 supply the
analytic argument), NOT full scalar margin replay, NOT kernel acceptance.

Reproducer:

~~~python
from fractions import Fraction as F
from functools import lru_cache
Q=10**20
def down(x): return F((x*Q).__floor__(),Q)
def up(x): return -down(-x)
def ceil(a,b): return (a+b-1)//b
@lru_cache(None)
def eb(x,q=Q,k=32):
    if x<0 or x>2**k:return F(0),F(1)
    a,b=x.numerator,x.denominator*2**k
    l,h=q*(b-a)//b,ceil(q*b,b+a)
    for _ in range(k):l,h=l*l//q,ceil(h*h,q)
    return F(l,q),F(h,q)
def prob(x):return x/(1+x)
def v(p):return p*(1-p)
def sinc(x):return 1-x*x/6+x**4/120-x**6/5040
@lru_cache(None)
def row(a,b,j):
    w=F(2**j,4096);tl,tu=a*w,b*w
    yl,yh=eb(tu)[0],eb(tl)[1]
    pl=down(prob(yl)); ph=up(prob(yh))
    p2l=down(prob(yl*yl))
    vl=down(v(pl)); vh=min(F(1,4),up(v(min(F(1,2),ph))))
    v2l=down(v(p2l))
    return j,tl,tu,pl,vl,vh,v2l
@lru_cache(None)
def group_rows(a,b,beta):
    out=[]
    for j in range(9,19):
        _,tl,tu,pl,vl,vh,v2l=row(a,b,j)
        if beta is not None and beta*tu>2: continue
        o=down(2*vl) if beta is None else down(2*vl*sinc(beta*tu/2)**2)
        g=down(4*v2l) if beta is None else down(4*v2l*sinc(beta*tu)**2)
        out.append((j,tl,tu,pl,o,g))
    return out
@lru_cache(None)
def vu(a,b):return sum(up(2*r[2]*r[5]) for r in (row(a,b,j) for j in range(19)))+F(1,8192)+F(1,10**8)
B=F(9,32)
slabs=[B]+[F(i,16) for i in range(33) if F(i,16)>B]
cutoffs=[(min(B,B*F(i+1,8)),2) for i in range(9)]+[(F(5,16) if s==B else min(F(2),s+F(1,16)),0) for s in slabs]
checks=groups=rounddiff=validdiff=0; min_d=None; min_amin=None; cells=0
for N,U in [(F(128),F(144)),(F(144),F(208)),(F(208),F(400)),(F(400),None)]:
    for i in range(128):
        a,b=F(128+i,256),F(129+i,256)
        V=vu(a,b)
        def raw(gs,delta):return sum(down(tl*min(o,g)*(1-tu/N)/delta) for j,tl,tu,pl,o,g in gs)
        g0=group_rows(a,b,None)
        d0=down(raw(g0,2)/V)
        amin=down(2*d0) if U is None else down(raw(g0,1)/V)
        assert amin>=F(16,25)
        min_amin=amin if min_amin is None else min(min_amin,amin)
        u=(a+b)/2
        for beta,q in cutoffs+[(None,0)]:
            gs=group_rows(a,b,beta)
            d=amin/2 if beta is None else down((raw(gs,2)-F(9*q,32)/N)/V)
            assert d>0
            min_d=d if min_d is None else min(min_d,d)
            for j,tl,tu,pl,o,g in gs:
                assert 0<tl<=u*F(2**j,4096)<=tu<=64 and 0<=pl and o>=0 and g>=0
                t=u*F(2**j,4096)
                yl=eb(t,10**50,64)[0]
                pl2=prob(yl); vl2=v(pl2); v22=v(prob(yl*yl))
                bet=F(0) if beta is None else beta
                assert bet*t<=2 and o<=2*vl2*sinc(bet*t/2)**2 and g<=4*v22*sinc(bet*t)**2
                diff=max(F(0),o-g)
                frac=F(1) if pl==0 else min(F(1),up(F(3,2)/(pl*(N/tu-1))))
                x=tl*diff*(1-tu/N)/(2*V)
                e1,e2=down(x),down(2*x)
                assert 0<=e1<=x and 0<=e2/2<=x and 0<=frac<=1
                rounddiff+=e2>2*e1
                validdiff+=e2>2*e1 and diff>0 and e2>0 and frac<1
                groups+=1
            for p in (3,20,60):
                lam=u/2**p
                m=(N/lam).__ceil__()
                n=m*lam
                assert m.bit_length()>=p+7
                if U is not None:assert n<=U
                actualbase=F(0)
                for j,tl,tu,pl,o,g in gs:
                    k=p-3+(j-9); M=m//2**k; t=lam*2**k
                    assert M>0 and t==u*F(2**j,4096)
                    assert n*tl*(1-tu/N)<=M*t*t
                    assert N/tu-1<=M
                    actualbase+=M*t*t*min(o,g)/2
                    diff=max(F(0),o-g)
                    x=tl*diff*(1-tu/N)/(2*V)
                    e2=down(2*x)
                    assert e2/2*n*V<=M*t*t*diff/2
                    f=F(1) if pl==0 else min(F(1),up(F(3,2)/(pl*(N/tu-1))))
                    assert (F(1) if pl==0 else min(F(1),F(3,2)/(pl*M)))<=f
                assert d*n*V+F(9*q,32)<=actualbase
                checks+=1
        cells+=1
print('cells',cells,'group evaluations',groups,'physical-base sample checks',checks)
print('rounding discrepancies',rounddiff,'eligible power-two discrepancies',validdiff)
print('min damp',min_d,'min amin',min_amin)
~~~

## 6. Verification boundary

Local lean, lake and gh absent; git ls-remote fails DNS. Mandatory
check_research.py, kernel replay and axiom audit could not run locally.
All newly authored Lean scripts are uncompiled proof candidates. The
exact #422 Research run 46594209207, job 142459182482, fails in
DirectedExp.lean (noncomputable scaled, linarith at 105, and fatal
tactic-linter errors at 130/193/200), before successful cell replay.
Do not treat the reported diagnostic counts as accepted cells.
#427/#428 inherited failures, #434 and #435 exact heads in progress
when inspected. Exact-head CI and peer review needed. No full hlow_margin
or root proof is claimed. Keep #314 and #1 open.
