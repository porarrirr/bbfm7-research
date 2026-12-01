# Continuous deterministic polar budgets at every dyadic depth

Root #1; task #228; claim 7307612948. Based on the exact Research-successful
#410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
(runs 46587606637 and 46608039804). This is independent of the currently
failed #462 factor/replay modules and of the competing stochastic-moment
and breakpoint claims #467/#469/#471/#473/#474. No existing source changed.

## Mathematical contribution

For the original numerator's actual row capacity M_i=floor(m/2^i),
let w=2^i, z in [0,1/3], N=m*z. Write
r(z,w)=z^(w-1)/(1+z^w)^2 and p(z,w)=(1-z^w)/(1+z^w).
The exact variance at tilted stride w is z*r(z,w). At angular cutoff 1/4,
let D(z,w)=1-z*r(z,w)*min(4,(w/4)^2).

The three actual costs from the reference variance and #462's
polar cubic and quartic formulas are respectively the sums over i of
M_i*w*z times

    V_i = 2*w*r(z,w)
    J_i = w^2*max(2*r(z,w)*p(z,w)/D(z,w),
                  8*r(z,2*w)*p(z,2*w)/D(z,2*w))
    Q_i = w^3*r(z,w)*z*r(z,w)/D(z,w).

These identities do not replace the literal capacities by a sampled
row or by independent weights. The independent copies actualJ and
actualQ are the #462 cubicBudget and quarticBudget at a=1/4 by
unfolding definitions (the failed #462 import is intentionally avoided).
The formal equality to those named declarations after #462 compiles
remains an integration step. The reference variance uses the actual
already verified refVariance declaration directly.

For every w>=1, z^w<=1/3, so v(z^w)<=3/16 and D>=1/4.
The ratio r is nonnegative and <=z^(w-1), and the signed phase ratio
p is in [0,1]. Thus each of V_i,J_i,Q_i is bounded by

    32 H_i, H_i = w^3*(1/3)^(w-1).

For i>=2, H_(i+1)=8*(1/3)^w*H_i<=H_i/2. The finite telescope
sum_(j<n) H_(6+j)+2 H_(6+n)<=2 H_6 proves, for ALL natural depths,

    sum_(i>=6, i<d) 32 H_i <= 64*64^3*(1/3)^63 < 10^-12.

No convergence assumption or infinite sum evaluation is needed. This
single analytic majorant pays all omitted variance/cubic/quartic
levels; it is even stronger than the factor-two pad used for quartic
in #462's marginData. On the retained six strides each ratio lies
between the outward-rounded l^(w-1)/(1+u^w)^2 and
u^(w-1)/(1+l^w)^2. The upper phase ratio is p(l,w) by cross
multiplication. The lower angular denominator is exactly
1-u*rhi*min(4,(w/4)^2), and its 224 closed finite positivity
guards include the merged w=64 stride. Thus all 32 *continuous* cells
have the deterministic costs bounded by the actual rounded J3 and
C4 rows and the uniform tail. The literal floor inequality M_i*w<=m
transports them to the source. For m>=2048 and the six retained strides,
M_i*w>=m-w>=m*(1-w/2048), giving the lower variance as well.

This resolves the deterministic cell-to-all-depth mathematical
step. It does NOT prove the stochastic weighted moments, polar
pointwise lower bound, integrated signed curvature, closed full
marginData acceptance, or the LC endpoint. The final adapters to the
sumQ/rounding of the entire marginData (rather than its constituent
rows) and #462's names remain; use the direction of downQ/upQ.

## New Lean candidates

- BBFM7PolarDyadicBudget: major_step, major_tail, deterministic_tail,
  ratio_cell, den_ge, row_major, refVariance_upper.
- BBFM7PolarDyadicCell: exact directed rows, positive_guards
  (ordinary kernel reduction attempt), cell_ratio_cast,
  row_cost_cell, continuous_angular_costs.
- BBFM7PolarDyadicSource: floor_upper/lower, actual_variance_eq,
  actual_cubic_eq, actual_quartic_eq, rounded_variance_lower/upper,
  literal_angular_budgets.

All are uncompiled proof candidates. The closed positivity decision
is NOT claimed accepted by Lean.

## Executed independent exact Fraction diagnostics

224 denominator guards, minimum 58633234106709203/60000000000000000;
160 cell points, 2880 retained-row comparisons, 1440 tail-row
comparisons, 1440 capacity-source comparisons, 6912 direct literal
identity comparisons, 288 lower-variance comparisons, all passed.
The analytic majorant divided by the pad is approximately
1.4658206938725155e-11 (only this displayed ratio is floating-point).
Finite diagnostics are not used to infer the universal theorem.

Reproducer:

```python
from fractions import Fraction as F
Q=10**16
PAD=F(1,10**12)
def down(x): return F(x.numerator*Q//x.denominator,Q)
def up(x): return -down(-x)
def r(z,w): return z**(w-1)/(1+z**w)**2
def p(z,w): return (1-z**w)/(1+z**w)
def D(z,w): return 1-z*r(z,w)*min(4,F(w,4)**2)
def rows(z,w):
    return (2*w*r(z,w),
      w*w*max(2*r(z,w)*p(z,w)/D(z,w),8*r(z,2*w)*p(z,2*w)/D(z,2*w)),
      w**3*r(z,w)*z*r(z,w)/D(z,w))
def cell(j,w):
    l,u=F(j,96),F(j+1,96)
    lo=down(l**(w-1)/(1+u**w)**2)
    hi=up(u**(w-1)/(1+l**w)**2)
    d=1-u*hi*min(4,F(w,4)**2)
    return lo,hi,d,p(l,w)
def budgets(j,w):
    l,u=F(j,96),F(j+1,96)
    _,h,d,p0=cell(j,w); _,h2,d2,p2=cell(j,2*w)
    return (2*w*h,up(w*w*max(2*h*p0/d,8*h2*p2/d2)),
      2*up(w**3*2*h*(u*h)/(4*d)))
assert 64*64**3*F(1,3)**63 < PAD
guards=[cell(j,2**i)[2] for j in range(32) for i in range(7)]
assert all(d>0 for d in guards)
print(len(guards),min(guards))
n_points=n_rows=n_tail=n_source=0
for j in range(32):
  bs=[budgets(j,2**i) for i in range(6)]
  ub=[sum(b[k] for b in bs)+PAD for k in range(3)]
  for t in [F(0),F(1,4),F(1,2),F(3,4),F(1)]:
    z=(j+t)/96
    actual=[rows(z,2**i) for i in range(9)]
    for i in range(6):
      assert all(x<=y for x,y in zip(actual[i],bs[i])); n_rows+=3
    for i in range(6,9):
      w=2**i
      assert all(x<=32*w**3*F(1,3)**(w-1) for x in actual[i]); n_tail+=3
    assert all(sum(a[k] for a in actual[6:])<=PAD for k in range(3))
    assert all(sum(a[k] for a in actual)<=ub[k] for k in range(3))
    for m in [2048,4097,65536]:
      source=[sum(F(m//(2**i)*2**i)*z*a[k] for i,a in enumerate(actual)) for k in range(3)]
      assert all(x<=m*z*y for x,y in zip(source,ub)); n_source+=3
    n_points+=1
print(n_points,n_rows,n_tail,n_source)
identity_count=lower_count=0
for j in range(32):
  vl=sum(2*w*cell(j,w)[0]*(1-F(w,2048)) for w in [1,2,4,8,16,32])
  for t in [F(0),F(1,2),F(1)]:
    z=(j+t)/96
    for m in [2048,4097,65536]:
      V=F(0)
      for i in range(8):
        w=2**i; a=m//w; u=z**w; p0=u/(1+u); v0=p0*(1-p0)
        p1=u*u/(1+u*u); v1=p1*(1-p1)
        d0=1-v0*min(4,F(w,4)**2); d1=1-v1*min(4,F(2*w,4)**2)
        literal=(2*a*w*w*v0, a*max(2*v0*(1-2*p0)*w**3/d0,v1*(1-2*p1)*(2*w)**3/d1), a*v0*v0*w**4/d0)
        assert literal==tuple(a*w*z*x for x in rows(z,w)); identity_count+=3
        V+=literal[0]
      assert m*z*vl<=V; lower_count+=1
print(identity_count,lower_count)
```

## Verification boundary

Lean/Lake/elan/gh are absent locally and direct git DNS failed.
The mandatory local check_research.py command and axiom audit could
not run; board CLI replaced by connector-equivalent protocol.
Do not merge before exact-head Research CI and review. No protected
source, registry, CI, or existing Lean module changed relative to
the pinned base. Keep #228 and #1 open. Next: repair any elaboration
failures, connect exact literal rounded sums and the recovered reserve
G, then combine with the signed-moment and Fourier-integral branches.
