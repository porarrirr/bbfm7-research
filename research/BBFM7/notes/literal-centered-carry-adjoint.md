# Literal centered carry adjoint and capacity telescope

Root #1, task #314; claim 7304547175. Pinned #431
e2ff5a87ea99ef52822f945e6b7d400f1c307a0a. Its exact-head Research
46600725315 has failed as of this submission. Common verified #410
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (46587606637);
#416 and #418 also had successful exact-head checks. This branch
adds only three new Lean files and this note relative to #431.
No integration into main or modification of protected sources.

## 1. Centered adjoint, with the actual directed coefficients

The actual lag recurrence gives L_(j+1)<=L_j/2+1/2+E_j, including
zero-padded absent fine rows. Set L_0=P, the literal predecessor,
zero if no predecessor. For n selected rows, A_j>=0, define
C_j=sum_(k=j)^(n-1) A_k/2^(k-j). Then C_n=0 and
C_j=A_j+C_(j+1)/2. Write B_j=L_j-1. For each j,
  A_j B_(j+1)+C_(j+1) B_(j+1)/2
    = C_j B_(j+1) <= C_j B_j/2+C_j E_j.
The finite telescoping sum gives
  sum A_j (L_(j+1)-1) <= C_0(P-1)/2+sum C_j E_j.
This is stronger than the original checker by C_0/2.
Dropping that nonnegative saving yields exactly the original score,
with predecessor payment C_0 P/2, no modified evaluator.

BBFM7LiteralCarryAdjoint: centered_prefix, adjoint_bound,
actual_window_step, coeff_range, C_uterms, C_terms, prevWeight_eq,
selected_loss_bound, actual_none_hdom, actual_finite_hdom.
The exact row list length is cut+13, cut in 1..4. Missing fine
rows carry zero actual lag and excess. The full scaledLoss is
partitioned into the omitted fine, selected, and omitted coarse
pieces. Both executable coefficient projections and initial score
are identified, not assumed equal to an abstract envelope.

## 2. Exact physical logistic potential and deterministic tail

For t_i=lambda*2^i and p(t)=1/(1+exp(t)), the actual loss coefficient
a_i=2*t_i*(p(t_i)-p(t_(i+1))). Consequently
  sum_(j=0)^(h-1) a_(s+j)/2^j
    = 2*t_s*(p(t_s)-p(t_(s+h))).
This exact identity is independent of m and no infinite series enters.

On every supported actual path, t_i*L_i<=N=m*lambda by the capacity.
Since p is antitone,
  a_i*L_i <= 2*N*(p(t_i)-p(t_(i+1))).
Thus for any finite h,
  sum_(j<h) a_(s+j)*L_(s+j)
    <=2*N*(p(t_s)-p(t_(s+h))) <=2*N*exp(-t_s).
This is a direct source-level bound, not a marginal-probability
bound, geometric-tail heuristic, or an independent-lag assumption.
For the finite-band beyond-table tail, t_s>=64 and N<=400 imply
  2*N*exp(-t_s)<=800*(3/8)^64<1/10^8.
Every preceding coarse row uses a_i<=row.ac and
L_i<=N/t_i<=U/row.tl, so the finite checker pays it with exactly
up(row.ac*U/row.tl). The original finite initial score is sufficient.

BBFM7LiteralCarryResidual: literal_loss_formula,
exact_logistic_adjoint, actual_tail_telescope, actual_tail_64,
actual_row_cap, finite_coarse_payment, actual_finite_hdom_from_rows.

## 3. Fine residual with no moment or carry-sum premise

The upper logistic secant follows from p'=-v, v<=1/4 and the
mean value theorem: p(x)-p(y)<=(y-x)/4. Hence a_i<=t_i^2/2.
The exact finite square sum is sum_(i<s)t_i^2=(t_s^2-lambda^2)/3.
If t_s<=1/4096, the fine coefficient sum is <=1/(6*4096^2).
Also p(t)>=1/2-t/4>=1/3 at every fine level and at the actual
predecessor. The #292 marginal second moment pays each norm by 8
under the same jointExpect law. The fine prefix has norm
<=4/(3*4096^2), and the predecessor has norm <=8.

The evaluator's row.ac has the tu/4 term in its min. Upward
rounding adds at most 1/Q, Q=10^20. Therefore for b<=1,
  A_j <= (2^j/4096)^2/2+1/Q,
  Cprev=sum_(j<n) A_j/2^(j+1)
    <= (2^n-1)/(4*4096^2)+(1-2^-n)/Q
    <1/512+1/Q, since n<=17.
The finite residual is consequently <1/40. The none branch
uses exactly the original variable finePay rather than a fixed
constant. The existing same-law fine_sum_norm and actual_finePay_budget
are applied to the actual functions, not a new comparison law.

BBFM7LiteralCarryResidual: logistic_upper, fine_coeff_le,
fine_square_sum, actual_fine_coeff_sum, predecessor_norm,
actual_fine_residual_payment, row_ac_upper, prevWeight_uniform,
actual_finite_residual_payment, actual_finite_dominator_with_carry.
The latter candidate removes hdom and hres from #429's actual
finite endpoint. It keeps deterministic table row/cap/ratio/index
witnesses, which #428 is intended to supply.

BBFM7LiteralCarryNoneEndpoint: coarseLoss_eq_table_tail,
actual_coarseLoss_payment, actual_unbounded_dominator_with_carry.
These identify the actual coarse remainder with the exact coarse
row list plus the beyond-table suffix. The wrapper invokes #431's
actual_highPay_budget for both first and L2 moments, and removes
hdom, hF, hH, hH1 from its endpoint. No new stochastic premise.
These are proof candidates, not verified endpoints.

## 4. Exact diagnostics (not a Lean replay)

Independently reproduced the exact row.ac computation from #422's
natural-integer expBounds, rational down/up, and all 128 pivot boxes:
2,432 row bounds, 512 distinct pivot/cut choices, 7,936 backward
adjoint recurrences. These are *not* the 512 full Fourier margins
(the latter also involve N bands). All pass. Largest outward
fine residual in the exact diagnostic:
  1204654998686684982277/1228800000000000000000000 < 1/40
(approximately .000980350748; agrees with #429).
Enumerated 15,918 supported lag paths (count includes three choices
of rational z), m=1..25, z in {1/2,7/8,31/32}, lambda=1/8 for
algebraic diagnostics. Checked 273,240 centered window inequalities
(including fictitious fine padding) and 225,486 capacity-tail
inequalities, all exact Fraction. The z choices are algebraic
diagnostics, not exp(-lambda) numerical approximations or a proof
for the continuous tilt range. The analytic proof uses real exp.
Reproducer: run the following as Python 3; it uses only the standard
library.

```python
from fractions import Fraction as F
Q=10**20
def down(x): return F(x*Q//1,Q)
def up(x): return -down(-x)
def expbox(x):
    assert 0<=x<=2**32
    a,b=x.numerator,x.denominator*2**32
    l=Q*(b-a)//b; u=(Q*b+b+a-1)//(b+a)
    for _ in range(32): l,u=l*l//Q,(u*u+Q-1)//Q
    return F(l,Q),F(u,Q)
def ac(a,b,j):
    w=F(2**j,4096); tl,tu=a*w,b*w
    yl=expbox(tu)[0]; yh=expbox(tl)[1]
    ph=up(yh/(1+yh)); p2l=down(yl*yl/(1+yl*yl))
    return max(0,up(2*tu*min(ph-p2l,yh*(1-yl)/((1+yl)*(1+yl*yl)),tu/4)))
rows=cuts=adjtests=0; worst=F(0)
for k in range(128):
    a,b=F(128+k,256),F(129+k,256)
    aa=[ac(a,b,j) for j in range(19)]
    for j,w in enumerate(aa):
        assert 0<=w<=F(2**j,4096)**2/2+F(1,Q)
        rows+=1
    for cut in range(1,5):
        n=cut+13; c=[sum(aa[k]/2**(k-j) for k in range(j,n)) for j in range(n)]+[F(0)]
        for j in range(n):
            assert c[j]==aa[j]+c[j+1]/2
            adjtests+=1
        prev=sum(aa[j]/2**(j+1) for j in range(n))
        assert prev==c[0]/2
        residual=F(4,3*4096**2)+8*prev
        assert prev<F(1,512)+F(1,Q) and residual<F(1,40)
        worst=max(worst,residual); cuts+=1
def paths(m):
    def rec(M,a):
        if not M:
            yield ();return
        for l in range(M-a,M+1):
            for p in rec(M//2,(M-l)//2): yield (l,)+p
    yield from rec(m,m)
path_count=tailtests=windowtests=0
for m in range(1,26):
    D=m.bit_length(); lam=F(1,8)
    for z in [F(1,2),F(7,8),F(31,32)]:
        ts=[lam*2**j for j in range(D+1)]
        ps=[z**(2**j)/(1+z**(2**j)) for j in range(D+1)]
        aa=[2*ts[j]*(ps[j]-ps[j+1]) for j in range(D)]
        for s in range(D):
            for h in range(D-s+1):
                assert sum(aa[s+j]/2**j for j in range(h))==2*ts[s]*(ps[s]-ps[s+h])
        for l in paths(m):
            path_count+=1
            e=[l[0]]+[l[j]-(m//2**j-(m//2**(j-1)-l[j-1])//2) for j in range(1,D)]
            assert min(e)>=0
            for s in range(D):
                for n in range(1,D-s+1):
                    c=[sum(aa[s+k]/2**(k-j) for k in range(j,n)) for j in range(n)]
                    P=l[s-1] if s else 0
                    assert sum(aa[s+j]*(l[s+j]-1) for j in range(n)) <= c[0]*(P-1)/2+sum(c[j]*e[s+j] for j in range(n))
                    windowtests+=1
                    assert sum(aa[s+j]*l[s+j] for j in range(n))<=2*m*lam*(ps[s]-ps[s+n])
                    tailtests+=1
            for pad in range(1,4):
                w=[F(1,1000)]*pad+aa
                ee=[0]*pad+e; ll=[0]*pad+list(l); n=len(w)
                c=[sum(w[k]/2**(k-j) for k in range(j,n)) for j in range(n)]
                assert sum(w[j]*(ll[j]-1) for j in range(n))<=-c[0]/2+sum(c[j]*ee[j] for j in range(n))
                windowtests+=1
print(rows,cuts,adjtests,worst)
print(path_count,windowtests,tailtests)
assert 800*F(3,8)**64<F(1,10**8)
```

## 5. Verification boundary and next step

No local Lean/Lake/gh executable; git ls-remote failed DNS. Required
check_research.py, kernel replay and axiom audit could not run.
All three modules are uncompiled candidates and depend on the
currently failed #431 stack. No claim of accepted Lean proof,
accepted 512 curvature cells, hlow_margin discharge, or terminal
log-concavity. The mathematical derivation above is independent of
the draft elaboration status. Remaining: instantiate deterministic
pivot/cell/row witnesses (#428), repair dependency and own exact-head
CI, connect the signed moments to the #427 integral assembly and
the #422 curvature replay. Keep #314/#1 open.
