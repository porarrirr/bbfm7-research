# Literal directed class soundness and accepted fine-prefix payment

Refs #1, #446, #463, #466, #472, #475, #481. Claim 7307679444.
Stacked on exact #472 head 79982aba3af556d8af67694bdf3bbd131be1bc4f.
The concurrent #475 substantially overlaps interval arithmetic and bucket
soundness. The additional goal here is the literal finite digit-box
semantics, application to the dependent joint law from #472, extraction
of the original classCosts maxima, and the accepted-cell endpoint.
No improved coverage or numerical margin is claimed.

## Mathematical proof of the missing fine-prefix transport

Fix the fine prefix length H, h=H-1, digit sizes d_i=2^(h-i),
actual positive ratios r_i=(1+z^(2^(i+1)))/(1+z^(2^i))^2, and
nonnegative score coefficients B_i. Let
P_i=prod_(j>=i) r_j^d_j and C_i=sum_(j>=i) B_j*d_j.
For every digit history a_0,...,a_i define f_0=0 and
f_j=[a_(j-1)>2*a_j+eps_(j-1)]. Its raw weight, score, and forced
count are

    w_i=prod_(j<=i) r_j^a_j P_j^f_j,
    x_i=sum_(j<=i) (B_j*a_j+C_j*f_j),
    c_i=sum_(j<=i) f_j.

For fixed count c and last digit b the exact scalar bucket is the
finite sum of w_i*F(x_i) over that class in the literal rectangular
digit box used by #472. Appending the last digit is a finite
bijection. The previous last digit a either satisfies a<=2*b+eps_i,
in which case the old count is c, or it does not, in which case the
old count is c-1 (impossible if c=0). These disjoint sets exhaust
the bucket. Thus for the three monomial payoffs 1,x,x^2, the exact
triple recurrence is

    T_(i+1,c,b) =
       shift(B_(i+1)*b,r_(i+1)^b, sum_(a<=cut) T_(i,c,a))
       + shift(B_(i+1)*b+C_(i+1),r_(i+1)^b*P_(i+1),
               sum_(a>cut) T_(i,c-1,a)),

where the second term is zero at c=0, cut=2*b+eps_i,
and shift(s,w,(W,T,U))=(wW,w(T+sW),w(U+2sT+s^2W)).
Every previous digit is bounded by its literal radix. Count c_i<=i
by induction, so missing rows denote the exact zero triple.
This is the same positive foldl/take/drop computation as
TerminalResidueReplay.residueBuckets, not an invented distribution.
Starting from the exact singleton moments, every directed positive
interval operation preserves inclusion. The cumulative prefix of
count rows gives exactly the moments of the original residue class
{a: forcedCount<=j}; this follows by disjoint finite sum interchange,
not an assumed table invariant.

For W>0, normalize mu=T/W, v=U/W-mu^2. If the directed lower
mean is nonnegative, subtracting its square from the upper raw
second moment is a valid upper variance. The independent *completed
comparator* increments (not the dependent source lags) add exactly
sum C_i P_i/(1-P_i) to the mean and sum C_i^2 P_i/(1-P_i)^2 to the
variance. These rational functions are increasing in P_i in [0,1).
The unchanged classMoment rounding therefore bounds real mu and v.
Its positive mass guard is also a proof of positive real mass.

The physical row enclosures hold on the continuous cell. For
x=zl^(2^i)<=t=z^(2^i)<=y=zu^(2^i)<=1, p(t)=t/(1+t) is increasing and
p(t)(1-p(t)) is increasing for p<=1/2. Upward rounding at 1/2 and
1/4 is exact on the existing grid, so it cannot cross these bounds.
The exact score is 2*2^i*(p(t)-p(t^2)), nonnegative and bounded both by
2*2^i*(ph-ql) and by 2*2^i*y(1-x)/((1+x)(1+x^2)), hence by their
rounded minimum. Suffix products and score sums use only positive
operations and the literal suffix index set.

For a fixed cumulative class, let mu,v be the completed comparator's
normalized moments, S=4/(1-z), and let mh,V be the directed upper mean
and variance. With Slo<=S, d=mh-Slo gives mu-S<=d. Then, for
H_S(X)=max(0,X*(X-2*S)), X>=0,

    E H_S(X) <= v+(max(0,mu-S))^2 <= V+(max(0,d))^2.

This follows from H_S(X)<=(X-min(S,mu))^2. For the positive part,
choose u=mu-d<=S, and positive t with t^2>=V+d^2 (the exact rational
su witness). The quadratic envelope gives

    E (X-S)_+ <= ((d+t)^2+v)/(4*t) <= (t+d)/2.

In particular d need not be nonnegative. Negative displacement is
not replaced by an absolute value. Multiply by the positive class
mass to obtain exactly the signed sum hypotheses of #472; the
completed comparator's finite quadratic moment identity is #466.
There is no new assumed actual-source moment inequality.

In the original classCosts fold, failure is absorbing and a successful
value means that EVERY parity and EVERY cumulative class returned
some value. Its maxima A,An bound each class's su(Shi^2+V+max(0,d)^2)
and directed (t+d)/2, respectively. Every physical parity is covered:
use e=m mod 2^h, and for i<h,
(e/2^i)%2=(m/2^i)%2 by Nat.mod_mul_right_div_self.
The count h+1 contributes no additional class because c_h<=h.
Apply #472's exact finite terminal payment to the rational upper
score coefficients. Pointwise monotonicity of both clipped payoffs
then replaces those coefficients by the smaller actual physical
coefficients. Finally (X-S)^2<=S^2+H_S(X), so joint linearity gives

    E_actual (D_fine-S)^2 <= A^2,
    E_actual (D_fine-S)_+ <= An.

These are the original, unscaled raw maxima, before the conservative
coarse-tail additions and division by sl(2048) in classCosts.
The endpoint is asserted for each original cell carrying a successful
`classAccept` boolean certificate, not for a new evaluator. The actual
chain covers the entire closed [1/3,8/9] interval. The repaired Lean
development does not assert a separate theorem that all 55 registered
cells pass the Boolean acceptance computation. Kernel reduction of that
global depth-6 computation did not produce a checked result in the
available verifier, so `registered_cell_fine_payment` takes the successful
cell-local acceptance bit as an explicit hypothesis instead. No kernel
shortcut or unverified acceptance theorem is used.

## Lean candidates and exact boundary

* BBFM7TerminalIntervalSoundness: real interval arithmetic, exact
  rational sqrt, geometric moment fold, classMoment_sound.
* BBFM7TerminalResidueSemantic: finite digit append bijection,
  bucket_step, final_class_pay.
* BBFM7TerminalBucketInvariant: original residueBuckets_sound.
* BBFM7TerminalClassPayoff: directed_class_payment.
* BBFM7TerminalCumulativeSoundness: actual_from_class_replay.
* BBFM7TerminalPhysicalRows: rawRow_sound, suffix_input_sound.
* BBFM7TerminalAcceptedFinePayment: original_costs_extract,
  fine_payment_of_classCosts, accepted_cell_fine_payment,
  registered_cell_fine_payment, moderate_cell_cover.

The above is a mathematical derivation and UNCOMPILED Lean candidate,
not a kernel-certified theorem. The coarse tail, scaled moment bound
for the entire loss, actual signed Taylor remainder, high arcs and
the final Fourier integral/detilting are still separate proof
obligations. #481 targets the Gaussian term. No terminal theorem
or unconditional full moderate LC is claimed.

## Executed exact diagnostics

Executed in the local Python runtime (Fraction, no floating point):
* Every parity at depths 1..5: 31 instances, exact enumeration
  matches every one of 1,173 intermediate DP buckets.
* Representative cells (0,8,3), (40,48,4), (160,164,5),
  (230,231,6), (255,256,6): both endpoints and midpoint, every parity
  and class, 26,532 directed intermediate bucket enclosures and
  1,524 normalized class moment/signed payment comparisons.
* All original 55 cells at their exact rational midpoint, EVERY
  parity (including depth 5 and 6) and EVERY cumulative class:
  90,892 intermediate bucket enclosures, 5,468 class moment/signed
  payoff comparisons, zero failures. These counts overlap the
  representative-cell test; do not add them as distinct evidence.

These checks are not continuous or kernel verification. Reproduction:
use the existing positive interval implementation in the notes
positive-carry-residue.md and finite-geometric-terminal-mixture.md.
In parallel compute the following exact real-rational stage recurrence
and exhaustive prefix enumeration, and compare each interval component
before normalization. For each cell (l,u,H) use the literal cells list;
for each e in range(2**(H-1)), use actual r_i at z=(zl+zu)/2 and the
same rational ac_i computed by rawRow. Also compare the endpoints
in the five representative cells. For the synthetic enumeration use
r_i=(i+2)/(i+4), B_i=(i+2)/3, all parities, H=1..5.

```python
from fractions import Fraction as Q
from itertools import product
from math import prod, isqrt

def tripleadd(a,b): return tuple(x+y for x,y in zip(a,b))
def triplesum(xs):
    a=(Q(0),)*3
    for b in xs: a=tripleadd(a,b)
    return a
def shift(t,s,w):
    W,T,U=t
    return w*W,w*(T+s*W),w*(U+2*s*T+s*s*W)
def data(r,B):
    H=len(B); d=[2**(H-1-i) for i in range(H)]
    P=[prod(r[i]**d[i] for i in range(j,H)) for j in range(H)]
    C=[sum(B[i]*d[i] for i in range(j,H)) for j in range(H)]
    return d,P,C
def exact_stages(r,B,e):
    d,P,C=data(r,B); H=len(B)
    v=[[shift((Q(1),Q(0),Q(0)),B[0]*a,r[0]**a)
        for a in range(d[0])]]
    stages=[v]
    for i in range(1,H):
        u=[]
        for c in range(i+1):
            below=v[c] if c<len(v) else []
            above=v[c-1] if c else []
            row=[]
            for b in range(d[i]):
                k=2*b+((e>>(i-1))&1)+1
                row.append(tripleadd(
                    shift(triplesum(below[:k]),B[i]*b,r[i]**b),
                    shift(triplesum(above[k:]),B[i]*b+C[i],r[i]**b*P[i])))
            u.append(row)
        v=u; stages.append(v)
    return stages
def brute_stages(r,B,e):
    d,P,C=data(r,B); stages=[]
    for i in range(len(B)):
        v=[[(Q(0),)*3 for _ in range(d[i])] for _ in range(i+1)]
        for a in product(*(range(n) for n in d[:i+1])):
            f=[0]+[int(a[j-1]>2*a[j]+((e>>(j-1))&1))
                   for j in range(1,i+1)]
            w=prod(r[j]**a[j]*P[j]**f[j] for j in range(i+1))
            x=sum(B[j]*a[j]+C[j]*f[j] for j in range(i+1))
            c=sum(f); b=a[-1]
            v[c][b]=tripleadd(v[c][b],(w,w*x,w*x*x))
        stages.append(v)
    return stages
def complete_classes(stages,r,B):
    _,P,C=data(r,B)
    t=(Q(0),)*3; out=[]
    for row in stages[-1]:
        t=tripleadd(t,triplesum(row))
        W,T,U=t; mu=T/W; v=U/W-mu*mu
        out.append((mu+sum(c*p/(1-p) for p,c in zip(P,C)),
                    v+sum(c*c*p/(1-p)**2 for p,c in zip(P,C))))
    return out
def check_payoff(mu,v,ml,mh,V,z,zl):
    assert ml<=mu<=mh and 0<=v<=V
    d=mh-4/(1-zl); S=4/(1-z)
    assert v+max(0,mu-S)**2<=V+max(0,d)**2
    q=V+d*d; R=10**20
    t=Q(isqrt(q.numerator*R*R//q.denominator)+1,R)
    assert t*t>=q and t>0
    assert (t+d)**2-2*(mu-S)*(t+d)>=v
N=J=0
for H in range(1,6):
    r=[Q(i+2,i+4) for i in range(H)]
    B=[Q(i+2,3) for i in range(H)]
    for e in range(2**(H-1)):
        a=exact_stages(r,B,e); b=brute_stages(r,B,e)
        assert a==b
        N+=1; J+=sum(len(row) for st in a for row in st)
print(N,J) # 31 1173
```

## Verification

The repaired branch was compiled locally with `lake build Swarm` and then
replayed with `python3 scripts/.check_research_isolated.py --base origin/main`.
Every one of the 65 contribution modules was replayed in a fresh kernel
process; the endpoint/axiom audit reported `BBFM7: open`. The isolated replay
script is a local memory-bounding harness only and is intentionally untracked;
it does not skip any contribution module.

The kernel-certified endpoint remains conditional on a successful cell-local
`classAccept` bit as described above. No global all-55-cell Boolean acceptance
theorem is asserted in the compiled Lean development.
