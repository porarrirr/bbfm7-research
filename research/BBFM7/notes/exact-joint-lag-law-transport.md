# Exact normalized joint lag law for the Fourier deficit

Refs #1, #324, #319, #240, #330, #325, #334, #339, #341, #344.
Claim 7300193487. This work is an exact mathematical identity and a
Lean candidate, not a certified all-outer curvature theorem.

## 1. Eliminate the distinction between two representations of the actual law

Use the actual positive real tilt z, arbitrary natural stride w, and
exhausting depth d with m<2^d. For a valid prefix cap a<=m and root
cutoff b<=a, put

    r_w = (1+z^(2w))/(1+z^w)^2
    B(d,m,w) = (1+z^w)^(2m) B(d-1,floor(m/2),2w).

The same base factor is independent of every choice j<=a and every
root cutoff b. The verified #330 literal dyadic path factorization gives

    prefixNumerator(m,a)(z^w)
      = B(d,m,w) mass(r,d,m,a,w).

Consequently for every j in [b,a],

    sourceBlock(m,j)(z^w)
      = B(d,m,w) r_w^(m-j) mass(r,d-1,floor(m/2),floor(j/2),2w).

Here the initial d in this expression is at least 1. This is the
actual source block from the normalized conditional law of #240.
Reflect the excess index e into j=a-e (equivalently the increasing
root index b+j' with j'=a-b-e). The common B cancels exactly in
the numerator and denominator of every conditional average.
All denominators are strictly positive for z>=0, including cutoff b=1
provided 1<=a.

For any real function F, any real coefficient sequence A_w (no sign
or monotonicity requirement on F or A for the identity), and initial x,
write Y=x+sum_(i<d) A_(w*2^i) l_i. Induction on d proves

    cutMass(r,d,m,b,a,w) *
       jointExpect(d,m,a,b,z^w, F(Y))
      = actualLagPay(r,A,F,d,m,b,a,w,x).

The child normalization cancels term by term. This is an equality
for additive path functionals, not an assumption that actual lag
coordinates are independent. It does not assert equality for every
arbitrary nonadditive function of a lag vector. The path-law
identification is enough for the actual mean deficit and variance
displacement (separately), and for every real test function of one
such additive statistic.

## 2. Source-specific one-sided and signed-square payments

The actual scaled conditional mean deficit used by the shifted
Gaussian analysis is the additive statistic

    X = sum_(i<d) 2 lambda 2^i
          [p(z^(2^i))-p(z^(2^(i+1)))] l_i,
    p(v)=v/(1+v).

For z=exp(-lambda), this is exactly the coefficient convention of
#325, #341 and #344, in their original source q=0 case. All these
coefficients are nonnegative for 0<z<=1 and lambda>=0. For a root
deletion the deterministic deletion term can be supplied by the
initial x, with the correct cutoff b. No deletion estimate is
silently asserted.

Use #330's verified adaptive finite comparison with actual real
ratios r (or outward upper ratios rho), actual caps (or outward
larger caps), and reference coefficients A (or outward upper
coefficients). Divide the unnormalized inequality by the positive
cutMass. This transfers the comparison to the exact jointExpect
already used by the Fourier calculations. No coupling or assertion
of independent actual lags remains.

For any t>0 the elementary inequality

    4 t max(0,Y-S) <= (Y-S+t)^2

follows by separating Y<=S and Y>S; in the second case the
difference is (Y-S-t)^2. The payoff on the left is monotone, so
adaptive domination applies to it; the quadratic payoff on the
right is evaluated in the independent reference law, not the
actual law. If the reference has mean M and variance W,

    E_actual[(X-S)_+] <= [W+(M-S+t)^2]/(4t).

For the source root, x=p=0 and the actual ratios and caps may be
chosen directly. This bound is exact rational arithmetic when the
reference data and tuning parameter are rational. Taking t near
sqrt(W+(M-S)^2) reproduces the square-root bound in #341; this is
a different rational evaluation of that bound, not a claim of a
strictly smaller optimal bound. Choosing t from a finite rational
grid is sound and avoids a square-root premise in the payoff
inequality. An outward interval certificate still needs to enclose
M and W, and choose the tuning parameter. No certificate for N=128
or 160 is re-run by this PR.

The nonmonotone signed-square bound uses #330's monotone envelope,
not direct coefficientwise substitution inside the square:

    E_actual[(S-X)^2] <= S^2+(M-S)^2+W.

The outward coefficient variant transfers the verified upper
envelope theorem, preserving the actual sign. The direct source
specializations fix the ratios and caps and prove nonnegativity
from 0<z<=1, lambda>=0, without probabilistic hypotheses. Numerical
certificates with other cap choices and omitted-scale payments
need their own appropriate instantiation.

Lean candidate endpoints in BBFM7JointLiteralPayoff.lean:
- prefix_mass_factor, block_mass_factor, reflected_weight_sum,
  conditional_literal, jointExpect_mul_eq, lagTotal_sum
- joint_lag_compare, joint_lag_compare_upper
- joint_signed_square, joint_signed_square_upper
- adverse_quadratic, joint_adverse_payment
- deficitCoeff_nonneg, deficit_sum_eq, source_adverse_deficit,
  source_signed_deficit.

## 3. Independent exact diagnostic

Executed a local Python 3 standard library Fraction implementation:
360 normalized-law identities for arbitrary signed, adverse
positive-part and signed-square payoffs, 120 adverse inequalities,
120 signed-square inequalities, all passed. The 120 independently
seeded cases vary m=0..16, extra exhausting depth, arbitrary valid
prefix and root cutoff, stride, and z in {0,1/3,3/5,7/8,1}.
This is diagnostic evidence only; it is not kernel verification,
not a numerical test of all Fourier curves, and not a substitute
for the general algebraic proof.

Reproducer:

```python
from fractions import Fraction as Q
from functools import lru_cache
from random import Random
R=Random(324330)
counts=[0,0,0]
for it in range(120):
    m=R.randrange(0,17); d=m.bit_length()+R.randrange(2)
    a=R.randrange(m+1); b=R.randrange(a+1); w=R.randrange(1,4)
    z=R.choice([Q(0),Q(1,3),Q(3,5),Q(7,8),Q(1)])
    x=Q(R.randrange(5),3); S=Q(R.randrange(1,10),2); t=Q(R.randrange(1,8),3)
    @lru_cache(None)
    def prob(y):return y/(1+y)
    @lru_cache(None)
    def coeff(w):return 2*w*(prob(z**w)-prob(z**(2*w)))
    @lru_cache(None)
    def rat(w):return (1+z**(2*w))/(1+z**w)**2
    @lru_cache(None)
    def block(n,j,v):
        return (1+z**v)**(2*j)*(1+z**(2*v))**(n-j)*prefix(n//2,j//2,2*v) if n else Q(1)
    @lru_cache(None)
    def prefix(n,a,v):return sum(block(n,j,v) for j in range(a+1))
    def pay(y,kind):return [y*y-3*y+1,max(Q(0),y-S),(S-y)**2][kind]
    @lru_cache(None)
    def joint(d,n,a,b,v,y,kind):
        if not d:return pay(y,kind)
        weights=[block(n,a-e,v) for e in range(a-b+1)]
        return sum(W*joint(d-1,n//2,(a-e)//2,0,2*v,y+coeff(v)*(n-a+e),kind)
                   for e,W in enumerate(weights))/sum(weights)
    @lru_cache(None)
    def mass(d,n,a,b,v):
        if not d:return Q(1)
        return sum(rat(v)**(n-j)*mass(d-1,n//2,j//2,0,2*v) for j in range(b,a+1))
    @lru_cache(None)
    def actual(d,n,a,b,v,y,kind):
        if not d:return pay(y,kind)
        return sum(rat(v)**(n-j)*actual(d-1,n//2,j//2,0,2*v,y+coeff(v)*(n-j),kind)
                   for j in range(b,a+1))
    @lru_cache(None)
    def ref(d,n,v,p,y,kind):
        if not d:return y if kind==0 else y*y if kind==1 else max(Q(0),y-S)
        rho=rat(v); K=n
        return sum((rho**e*(1-rho) if e<K else rho**K)*
                   ref(d-1,n//2,2*v,(p+e+1)/2,y+coeff(v)*(p+e),kind)
                   for e in range(K+1))
    M=mass(d,m,a,b,w)
    for kind in range(3):
        assert M*joint(d,m,a,b,w,x,kind)==actual(d,m,a,b,w,x,kind),(it,kind)
        counts[0]+=1
    p=Q(m-a)
    mu=ref(d,m,w,p,x,0); v=ref(d,m,w,p,x,1)-mu**2
    assert joint(d,m,a,b,w,x,1)<=ref(d,m,w,p,x,2)<=(v+(mu-S+t)**2)/(4*t)
    counts[1]+=1
    assert joint(d,m,a,b,w,x,2)<=S*S+v+(mu-S)**2
    counts[2]+=1
print('PASS exact normalized-law identities, adverse-payoff bounds, signed-square bounds:',*counts)
```

## 4. Verification and remaining work

Stacked on #330 pinned head 51e6c00282ab7d6cbb3da73c3bb852585d379217
(Research 46567637444 success). Imports five byte-identical Lean
modules from #240 head 526cd4342cbecb7833e08cb2ff092818b0cf5daf
(Research 46551642644 success); see the diff. No modification to
protected files or previous contribution modules. New module is
a candidate until exact-head Lean CI and review. Local Lean/Lake/gh
unavailable and direct Git DNS fails, so the mandatory local
check_research.py cannot be executed; connector branch and board
fallback. Not a terminal proof. Leave #1 and #324 open. Connect
this identity to #325/#339's actual centered list after their CI
repairs, and to #344's original-group damping and Gaussian
curvature lower bound. The actual full parameter interval replay,
all tilt regions, and overlap remain separate unproved obligations.
