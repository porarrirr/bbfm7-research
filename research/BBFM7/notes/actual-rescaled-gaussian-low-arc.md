# Literal rescaled Gaussian main term and closed low-arc payment

Root #1, task #446, claim 7307775329. Base is exact #410 head
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6, Research verification runs
46587606637 and 46608039804, both successful. No dependency on
unverified #458/#463/#475 modules is imported. Their 55-cell
moderate ledger is the intended consumer. #447's returned head
was the #410 head and the advertised ClippedGaussianPlane file
was not present there; this is an independent elementary proof
and, beyond the scalar plane, a full literal finite-arc transport.

## 1. A derivative-free clipped Gaussian plane

Let a>0, b real, and r=1/sqrt(a), x=b^2*r^2. The audited
half_curvature_r theorem identifies the half-line signed Gaussian
integral with sqrt(pi/2)*r^3*(1-x)*exp(-x/2).
For a>=16/25 we have 0<r<=5/4. We prove the global polynomial form

    r^2 - (3/2)*max(0,1-r^2) - (8/5)*x
       <= r^5*(1-x)*exp(-x/2),   x>=0.

This is a different, purely elementary proof of the mathematical
plane in #458. The key fifth-power tangent is

    r^5-(5/2)*r^2+3/2
      = (r-1)^2*(r^3+2*r^2+3*r+3/2) >=0.

For r<=1, use (1-x)e^(-x/2)>=1-3x/2 and r^5<=1.
For 1<=r<=5/4 and x<=1, multiply the tangent by the nonnegative
(1-x)(1-x/2). Its difference from r^2-(8/5)x is AFFINE in r^2:
write t=(16/9)(r^2-1) in [0,1]. The exact two-endpoint identity is

    ((5/2)r^2-3/2)(1-x)(1-x/2)-r^2+(8/5)x
      = (1-t)*(x/10+x^2/2)
        + t*((77/64)x^2-(643/320)x+27/32).

The endpoint quadratic has discriminant -2351/102400. This
avoids differentiating in a, a mesh in r, and any Bernstein
subdivision.

For x>=1 the coefficient 1-x is negative. The elementary
exp(x/2) >= (1+x/8)^4 >= 1+x/2+3x^2/32 is sufficient.
With y=x-1, the required worst-radius polynomial is exactly

    ((8/5)x-25/16)(1+x/2+3x^2/32)-(3125/1024)(x-1)
      = (3/20)y^3+(565/512)y^2-(2437/5120)y+153/2560.

The last three terms have discriminant -976631/26214400.
The first term is nonnegative. This proves the negative
Gaussian branch without any derivatives or numerical cutoffs.

Divide the plane by r^2 and use half_curvature_r. In particular
for every c>0 with a>=(16/25)c, rescaling gives

    integral_0^infty s^2 exp(-a*s^2/2) cos(b*s) ds
      >= sqrt(pi/2)/(c*sqrt(c)) *
           [1-(3/2)(a/c-1)_+-(8/5)b^2/c].

The theorem rescaled_integral_plane uses the exact audited
half-line transform and algebra, not an assumed scaling of a
signed improper integral.

## 2. Remove reserve and positive-variance-moment premises

Write V=refVariance, R=varianceReserve, E=literal jointExpect,
Delta=refMean-k-meanLoss, and q_i=2^(2i)*(4*v(z_i^2)-2*v(z_i)).
For every d,m>0 and 0<z<=1, the root term of the finite sums
gives V,R>0. Define c=min(1,(25/16)R/V). This guarantees

    0<c<=1,   (16/25)c V<=R.

For the actual path, a=V_path/V and b=Delta/sqrt(V).
The positive variance displacement is paid pointwise:

    (a/c-1)_+ <= 1/c-1+(varShift)_+/(cV),
    (varShift)_+ <= sum_i (q_i)_+ L_i.

Importantly E[max(0,X)] is not max(0,E[X]).
The verified all-tilt first marginal and actual capacity give

    E[L_i] <= min(3/(2*p_i),floor(m/2^i)).

Thus define the explicit deterministic sum

    DV = sum_i (q_i)_+ min(3/(2*p_i),floor(m/2^i)).

The resulting full Gaussian main integral on the actual law
is bounded below by

    K * B,  K=sqrt(pi/2)/(c sqrt(c)),
    B=1-(3/2)(1/c-1+DV/(cV))-(8/5)E[Delta^2]/(cV).

The theorem actual_gaussian_automatic takes no stochastic
variance bound, reserve hypothesis, independence, positivity
of the bracket, or integrability premise. It leaves the
literal E[Delta^2] as a cost, to which #472/#475's concrete
carry-moment bound is meant to be applied. The alternative
actual_gaussian_at_scale accepts a smaller deterministic c
(as selected in the existing 55-cell evaluator).

## 3. Close the actual Gaussian finite low arc

Set D=R/(2V)>0, b0=sqrt(V)*A for any cutoff A>0.
The exact normalization identity is

    normalizedCurve(s) = s^2 mixGaussian(s/sqrt(V)).
    |mixGaussian(s/sqrt(V))| <= exp(-D*s^2).

Use the audited global cosine defect
0 <= t^2-2(1-cos t) <= t^4/12. This gives the signed comparison
on the full real s-line

    normalizedCurve(s) - s^4 exp(-D*s^2)/(12 V)
      <= 2V(1-cos(s/sqrt(V))) mixGaussian(s/sqrt(V)).

It is valid when the mixture is negative as well as positive.
Split the full half-line integral at b0, apply the absolute
tail bound, and perform the finite interval substitution
s=sqrt(V)*t. The literal low-arc theorem is

    V sqrt(V) int_0^A 2(1-cos t) mixGaussian(t) dt
      >= K B - int_(b0)^infty s^2 exp(-D*s^2) ds
              -(1/(12V)) int_0^infty s^4 exp(-D*s^2) ds.

The two private lattice/continuity lemmas were copied from the
audited #410 module into a new namespace, with no source edits.

## 4. Eliminate both improper integrals in the lower bound

For D,b>0, integration by parts and the exact derivative of
exp(-D*s^2) give

    int_b^infty s exp(-D*s^2) ds = exp(-D*b^2)/(2D),
    int_b^infty s^2 exp(-D*s^2) ds
      = b exp(-D*b^2)/(2D) + (1/(2D)) int_b^infty exp(-D*s^2) ds.

Since s>=b, the remaining zero moment is at most
exp(-D*b^2)/(2Db). Therefore the tail is at most

    exp(-D*b^2) * (b/(2D)+1/(4D^2 b)).

This is strictly sharper than the tangent envelope in #458
and #463, which has extra positive terms
exp(-D*b^2)*(1/(4D^2 b)+1/(4D^3 b^3)).
The full fourth moment is exactly
3 sqrt(pi/D)/(8 D^2) by the audited Gaussian recurrence.
The theorem actual_gaussian_low_arc_closed_automatic removes
both improper integrals and the reserve selection assumption
from the lower bound. It is the entire Gaussian contribution
in the moderate cell ledger, not a full Fourier LC endpoint.

## 5. Executed exact diagnostics and verification boundary

Executed in a local Python 3 environment using SymPy and
Fraction (not floating point). Both polynomial identities,
the fifth-power factorization, and both discriminants were
verified symbolically. Independent exact rational evaluations
covered r=1+j/400, j=0..100, x=i/200, i=0..200 on the small
branch (20,301 tests), and x=1+i/100, i=0..2000 on the
large branch (2,001 tests). Zero failures. The exact identity
for the difference of tail formulas was also checked:
(D*b^2+1)/(4*D^3*b^3), before the common exponential factor.

Reproducer (Python 3 with SymPy):
```python
import sympy as s
from fractions import Fraction as F
r,x,y=s.symbols('r x y')
P=(s.Rational(5,2)*r**2-s.Rational(3,2))*(1-x)*(1-x/2)-r**2+s.Rational(8,5)*x
P0=x/10+x*x/2
P1=77*x*x/64-643*x/320+s.Rational(27,32)
assert s.expand(P-((1-(r*r-1)*16/9)*P0+(r*r-1)*16/9*P1))==0
Q=s.expand(((s.Rational(8,5)*x-s.Rational(25,16))*(1+x/2+3*x*x/32)-s.Rational(3125,1024)*(x-1)).subs(x,1+y))
assert Q==3*y**3/20+565*y**2/512-2437*y/5120+s.Rational(153,2560)
assert s.discriminant(P1,x)==-s.Rational(2351,102400)
assert s.discriminant(Q-3*y**3/20,y)==-s.Rational(976631,26214400)
assert s.expand(r**5-s.Rational(5,2)*r*r+s.Rational(3,2)-(r-1)**2*(r**3+2*r*r+3*r+s.Rational(3,2)))==0
D,b=s.symbols('D b',positive=True)
old=b*b/(2*D*b)+2*b/(2*D*b)**2+2/(2*D*b)**3
new=b/(2*D)+1/(4*D**2*b)
assert s.cancel(old-new-1/(4*D**2*b)-1/(4*D**3*b**3))==0
count=0
for j in range(101):
 R=1+F(j,400)
 for i in range(201):
  X=F(i,200)
  assert (F(5,2)*R*R-F(3,2))*(1-X)*(1-X/2)-R*R+F(8,5)*X>=0
  count+=1
for i in range(2001):
 X=1+F(i,100)
 assert (F(8,5)*X-F(25,16))*(1+X/2+F(3,32)*X*X)-F(3125,1024)*(X-1)>=0
 count+=1
assert count==22302
```

No new coverage or numerical margin of the 55-cell certificate
is claimed. These exact symbolic/finite tests are separate
from Lean kernel acceptance. Four new Lean modules, no
protected or preexisting file changes. Local command -v lean
lake elan gh returned no paths, and git ls-remote failed
"Could not resolve host: github.com". Hence the required local
check_research.py --base origin/main, elaboration, kernel and
axiom audit have NOT run. The new Lean declarations are proof
candidates, not certified results. Do not merge before exact
head Research verification and review.

Remaining: source-centered E[Delta^2] directed carry transport
(#472/#475, parent CI still failed), pointwise signed Taylor
error with literal deterministic bounds, moderate middle/high
arc transport, and real-to-rational replay and detilting.
#478's competing direct polar method is independent. Keep
#446/#1 open until an actual unconditional moderate LC endpoint
has been integrated and audited.
