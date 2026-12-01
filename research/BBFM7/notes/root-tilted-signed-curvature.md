# A single tilted-law signed curvature proof for the full large-tilt branch

Root #1; task #228; claim 7305485660. Follow-up to #444 (pinned
412a3c89342e72256ed50a099a1b107ae6e97dbf), with its common verified
#410 dependency. The elementary one-sided variance sign is also used
in #445; the high-arc prefix inequality is from #308/#443. This
contribution does not integrate the other branches or modify existing
modules. The new analytic mechanism differs from #445: no extracted
binomial, no good/bad path, and no split at z=1/6.

## Claim and evidence boundary

For the literal original polynomial P=numB(2m), write h_j=P[j]z^j/P(z),
N=mz, and let mu,V be the reference mean and variance of the actual
dyadic path expansion (the floor capacities, as in #410).
Assume m>=2048, 0<z<=1/3, N>=49, and integer k>=1 with k=mu-1.
The mathematical proof and exact outward rational replay below give

    C = pi*V^(3/2)*(2h_k-h_(k-1)-h_(k+1))
      >= 195220409414601/2000000000000000 > 9/100.

This covers ALL N in each of 64 closed z cells, not sampled rows.
There is one fixed low-arc cutoff a=1/4 and no strata. A separate
exploratory 128-cell adaptive calculation gave a larger margin, but
the smaller fixed-cutoff certificate is used here.

The preliminary approach of integrating #444's unweighted Taylor
comparison against a globally lower-bounded variance Gaussian failed
58 of 64 complement cells. The problem is the very pessimistic
deterministic lower variance reserve; halving one Taylor multiplier
does not fix it. The change below pays the Gaussian phase-square
deficit and the mixed Taylor error using exactly the SAME weighted
literal path law. It keeps the favorable variance sign instead of
replacing the Gaussian variance by a poor pathwise global minimum.

New Lean candidates root_disintegrate, tilted_child_marginal,
tilted_root_moments, actual_tiltMass_bound, actual_weighted_cauchy,
recovered_variance_cost, actual_cutoff_weight and
actual_signed_source_compare establish parts of this source-specific
mechanism. The outward arithmetic replay and remaining real-to-rational
moment/arc/integration transport have not been kernel-certified.
No full Lean curvature or terminal proof is claimed. Local
Lean/Lake/gh absent and direct GitHub DNS failed; mandatory local
check_research.py unavailable. Require exact-head Research CI and
peer review.

## 1. Reweight precisely the actual root, not the children

Use w_i=2^i, M_i=floor(m/w_i), z_i=z^w_i, p_i=z_i/(1+z_i),
v_i=p_i(1-p_i), r_i=1-2v_i, and actual lags L_i of #410.
The literal conditional root weights are W_i=excessWeight(m,m,0,z,i).
For every i, W_(i+1)<=r_0 W_i, including zero padding.
The conditional child law given L_0=i is exactly the existing joint
source law with row floor(m/2), prefix floor((m-i)/2), tilt z^2.

Fix a=1/4. Let q=1/(1-v_0*a^2), and let S=E[q^L_0].
Define E_q[f]=E[q^L_0*f]/S. The new root weights W_i*q^i
have consecutive ratio at most R=r_0*q<1. Conditional child
transitions remain exactly unchanged; this is a finite reweighting
of the actual law, not an independent geometric substitute.
The finite affine MGF inequality already proved in #410 gives

    1 <= S <= (1-r_0)/(1-r_0*q)
              = 2(1-v_0*a^2)/(2-a^2) <= 2/(2-a^2)=32/31.

For 0<=theta<=a, exp(v_0*theta^2)<=q by exp(x)<=1/(1-x).
Consequently the same q^L_0 dominates exp(2*v_0*(1-cos theta)*L_0)
and exp(v_0*theta^2*L_0).

## 2. Center the actual weighted root before paying the other levels

For a finite nonnegative sequence with step ratio <=R, the affine
tests i and i(i-1) give

    (1-R) E_q[L_0] <= R,
    (1-R) E_q[L_0^2] <= (1+R) E_q[L_0].

The second inequality is sharper for the centered quantity than
bounding its uncentered second moment separately. Let
t=1-2p_0 and A_0=2(p_0-p_1)L_0. Direct rational algebra gives
2(p_0-p_1)*r_0/(1-r_0)=t and r_0=(1+t^2)/2.
Because 0<=t<=1, t*(1+r_0)/r_0=t+2t/(1+t^2)<=2. Thus

    E_q[A_0] <= 2t/(2-a^2),
    E_q[(A_0-1)^2]
      <= 1+max(0,4/(2-a^2)-2)*2t/(2-a^2).

The latter follows by expanding the centered square, using the
factorial moment inequality, and preserving the linear cancellation.
Also E_q[L_0^2] <= R(1+R)/(1-R)^2, so

    ||p_0 L_0||_(2,q) <= sqrt(2)/((1-p_0)*(2-a^2)).

For i>=1, the actual conditional excess e_i has the unchanged
geometric-ratio bound r_i. Its conditional second moment is at
most r_i(1+r_i)/(1-r_i)^2, even under the reweighted law because
only the first marginal was changed. Hence
||p_i e_i||_(2,q) <= (1+z_i)/sqrt(2).
The source capacity and exact binary floor give
L_i <= (L_(i-1)+1)/2 + e_i. By same-law Minkowski,

    C_i := ||p_i L_i||_(2,q)
       <= (1+z_i)/sqrt(2)+p_i/2
          + [p_i/(2p_(i-1))] C_(i-1).

The ratio is x(1+x)/(2(1+x^2)) with x=z_(i-1), increasing on [0,1].
Capacity also gives C_i<=N*z^(w_i-1)/w_i. The root-centered bound
is combined with the other levels, not charged twice. On a cell
[l,Z], with N0=max(49,2048*l), let Croot be an upper bound on
||A_0-1||_(2,q) and C_i outward bounds from the recurrence above.
Then for delta=actual path mean-k,

    ||delta||_(2,q) <= Croot +
       sum_(i>=1) 2*(1-p_(i+1)/p_i)*min(w_i*C_i,N*Z^(w_i-1)).

Use the lower ratio l^w*(1+l^w)/(1+l^(2w)).
For strides 2,4,8,16,32, the square of this bound divided by N
has the form (A+B*N)^2/N between consecutive breakpoints
N=w*C_i/Z^(w-1). This is convex; after the final breakpoint it
decreases. Therefore its maximum on N>=N0 occurs among N0 and
the five eligible breakpoints. The bound is uniform on the
unbounded count half-line. The recurrence preserves C_i<=2
(for x<=1/3 the displayed recurrence with Cprev<=2 is <2).
The normalized tail at w>=64 is bounded by
4*sqrt(2*64*Z^63)<10^-12 by the interpolation
min(C_i,N Z^(w-1)/w)<=sqrt(C_i*N*Z^(w-1)/w);
successive dyadic square-root terms have ratio <=1/2.
The checker calls this final bound D, so E_q[delta^2]<=D^2*N.

## 3. Signed Gaussian and Taylor comparison with one envelope

For z_i<=1/3, elementary polynomial algebra gives 4v(z_i^2)<=2v(z_i).
Indeed (1+x^2)^2-2x(1+x)^2=1-2x-2x^2-2x^3+x^4>=1/27
for 0<=x<=1/3. Every actual merge therefore decreases the
variance: V_L<=V on every supported path (also #445).

For theta in [0,a], use the exact retained factor estimate of
#444 with root recovered reserve R_theta, deeper clipped group
minimum, and per-omission cap B=K*theta^2/2. Only strides 2 and
4 are needed for the deterministic deeper reserve; their original
and merged angular costs are each <=B by the choice of K.
The root itself is paid at its full original cost
2m*v_0*(1-cos theta), less the root loss
2v_0*(1-cos theta)L_0. The same angular reserve without the
root loss is <= V_L*theta^2/2 because each clipped angular cost
is bounded by the corresponding Bernoulli variance times
theta^2/2. Thus for a cell lower bound d>0 as below,

    retained(2) <= exp(-d V theta^2) q^L_0,
    exp(-V_L theta^2/2) <= exp(-d V theta^2) q^L_0.

Since V_L<=V, the cosine tangent gives

    cos(delta theta) exp(-V_L theta^2/2)
      >= exp(-V theta^2/2)
           - delta^2 theta^2/2 * exp(-V_L theta^2/2).

This is the essential signed step: do NOT use the absolute variance
difference or the worst lower variance reserve. Apply the existing
retained-two Taylor telescope to the actual shifted Gaussian
conditional on the path; the same envelope pays the additional
error U+T^2/2+|delta theta| T, where U,T are the concrete
fourthBudget/cubicBudget of the literal path. Consequently,
pointwise on the original numerator after actual averaging,

    phase(theta) >= exp(-V theta^2/2)
      - exp(-d V theta^2) S *
         [ E_q[delta^2] theta^2/2
            + U + T^2/2 + theta*T*sqrt(E_q[delta^2]) ].

This uses only weighted same-law Cauchy--Schwarz for |delta|.
No fourth moment of the lag or independence hypothesis is needed.
The new Lean source comparison uses the exact unnormalized weighted
cost on the actual polynomial, rather than an assumed scalar budget.

## 4. Continuous cell budgets and signed integration

For l<=z<=Z, the checker defines Vlo,Vhi bounds on v(z^w)/z,
and Wlo,Whi bounds on v(z^(2w))/z. They follow directly from
x/(1+x)^2 by bounding numerator and denominator separately.
For retained w<=32, floor(m/w)>=m/w-1 and m>=2048. Use
the resulting bounds vl*N<=V<=vu*N. The tail w>=64 for V/N
is <=4*64*(1/3)^63 < pad=10^-12. The literal group maximum
bounds give T<=J3*N*theta^3/6, U<=J4*N*theta^4/24.
Here the cubic factor uses the actual verified
v*(1-2*v), NOT a sharper signed cubic estimate; the fourth
uses v. The omitted w>=64 tail for either budget is at most
32*64^3*(1/3)^63 < pad (successive dyadic terms halve).
All interval bounds are outward.

Choose the cap K as the maximum upper per-bit weighted variance
of the root and the stride 1,2,4 original and merged alternatives.
Using 1-cos x >= x^2*(1-x^2/12)/2 at these strides and
theta<=a, the recovered reserve is >= N*G*theta^2/2 with

    G=2*Vlo_0*(1-a^2/12)
      +sum_(w=2,4) w*(1-w/2048)*
           min(2*Vlo_w*(1-(w*a)^2/12),
               4*Wlo_w*(1-(2*w*a)^2/12)).

Omitting two factors costs <=2B=K*theta^2. Thus
d=(G/2-K/N0)/vu, rounded down, works on the entire cell.
The normalized low-arc error, after s=sqrt(V)*theta and
2(1-cos theta)<=theta^2, is bounded by

    c2 I(d,4)+c4 I(d,6)+c6 I(d,8),
    c2 = S*D^2/(2*vl),
    c4 = S*(D*J3/(6 sqrt(N0))+J4/(24 N0))/vl^2,
    c6 = S*J3^2/(72 N0 vl^3),

where I(d,j)=integral_0^infinity s^j exp(-d*s^2) ds.
For the reference Gaussian, the lattice correction and lost tail
are at most I(1/2,4)/(12 vl N0)+TG(1/2,a sqrt(vl N0),2).
The full reference integral sqrt(pi/2)>5/4.

For theta between a and 1, the already verified #308 prefix
estimate family_uncut on the literal source (lo=q_deletion=0)
has bound (1+2M_ang)*(1-v_0*M_ang)^m, with
M_ang=9theta^2/10<=2(1-cos theta). It implies
|phase|<=exp(-(m v_0-2)*9theta^2/10).
Thus the middle error is bounded by TG(dh,a sqrt(vl N0),2)
with dh=(9/10)*(Vlo_0-2/N0)/vu, rounded down. For theta>=1
take M_ang=9/10; cos(theta)<=11/20 gives the valid root
bound 3 exp(-N/2), since v_0>=9z/16. From V<=5N and
2(1-cos theta)<=4, the scaled high-arc absolute payment is
<=1200*N^2*exp(-N/2) <=1200*49^2*(3/8)^24 <1/1000.
The last monotonicity follows from N/49<=exp((N-49)/49)
and 2/49<=1/2. This is also the #443 high-arc route.

TG(d,b,j) is the exact upper tangent envelope obtained by
putting s=b+u, discarding -d*u^2 and integrating the
binomial expansion of (b+u)^j against exp(-2*d*b*u).
The checker uses outward rational enclosures for exp and sqrt.
Finally exact Fourier inversion #410 gives the claimed C lower
bound. The original coefficient Turan inequality follows by
AM-GM and detilting, as in #397; no earlier-row LC or PC premise.

## 5. Standalone exact external reproduction (executed)

Every accepted scalar comparison uses Fraction / integer arithmetic.
Floating point appears ONLY in the final printed decimal.
No external numerical result is asserted as a Lean theorem.

```python
from fractions import Fraction as F
from math import isqrt, comb, factorial
from functools import lru_cache
Q=10**16; pad=F(1,10**12); M=2048; a=F(1,4)
def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sl(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
def v(x):return x/(1+x)**2
@lru_cache(None)
def ex(x):
 x=F(x);assert x>=0
 if x>=64:return hi(F(10,27)**min(100,int(x)))
 k=0
 while x>1:x/=2;k+=1
 s=t=F(1)
 for j in range(1,25):t*=x/j;s+=t
 s=hi(1/s)
 for _ in range(k):s=hi(s*s)
 return s
@lru_cache(None)
def I(d,r):
 assert d>0 and r%2==0
 s=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):s=hi(s*(j-1)/(2*d))
 return s
@lru_cache(None)
def TG(d,b,r):
 assert d>0 and b>0
 return hi(ex(d*b*b)*sum(comb(r,j)*factorial(j)*b**(r-j)/(2*d*b)**(j+1) for j in range(r+1)))
def cell(l,Z):
 n=max(F(49),M*l)
 rs=[]
 for w in [1,2,4,8,16,32]:
  x,y=l**w,Z**w
  rs.append(dict(w=w,Vlo=lo(l**(w-1)/(1+y)**2),Vhi=hi(Z**(w-1)/(1+x)**2),Wlo=lo(l**(2*w-1)/(1+y*y)**2),Whi=hi(Z**(2*w-1)/(1+x*x)**2)))
 vl=lo(sum(2*r['w']*r['Vlo']*(1-F(r['w'],M)) for r in rs))
 vu=hi(sum(2*r['w']*r['Vhi'] for r in rs)+pad)
 J3=J4=pad
 for r in rs:
  w=r['w']
  J3+=hi(w*w*max(2*r['Vhi']*(1-2*v(l**w)),8*r['Whi']*(1-2*v(l**(2*w)))))
  J4+=hi(w**3*max(2*r['Vhi'],16*r['Whi']))
 pL=l/(1+l);pU=Z/(1+Z)
 S=hi(2/(2-a*a))
 Croot=su(1+max(0,4/(2-a*a)-2)*(1-2*pL)*S)
 Cprev=su(F(2))/((1-pU)*(2-a*a));assert Cprev<=2
 terms=[]
 for r in rs[1:]:
  w=r['w'];y=Z**w;x=Z**(w//2)
  C=hi((1+y)*F(71,100)+y/(2*(1+y))+x*(1+x)/(2*(1+x*x))*Cprev)
  assert C<=2;Cprev=C
  rat=l**w*(1+l**w)/(1+l**(2*w))
  terms.append((2*(1-rat),w*C,Z**(w-1)))
 def Dsq(t):return (Croot+sum(A*min(b,t*c) for A,b,c in terms))**2/t
 D=hi(su(max(map(Dsq,[n]+[b/c for A,b,c in terms if b/c>=n])))+pad)
 selected=rs[:3]
 K=max([Z*rs[0]['Vhi']]+[max(r['w']**2*Z*r['Vhi'],4*r['w']**2*Z*r['Whi']) for r in selected])
 G=2*rs[0]['Vlo']*(1-a*a/12)
 for r in selected[1:]:
  w=r['w'];G+=w*(1-F(w,M))*min(2*r['Vlo']*(1-(w*a)**2/12),4*r['Wlo']*(1-(2*w*a)**2/12))
 d=lo((G/2-K/n)/vu);dh=lo(F(9,10)*(rs[0]['Vlo']-2/n)/vu)
 assert 0<vl<=vu<=5 and d>0 and dh>0
 c2=hi(S*D*D/(2*vl));c4=hi(S*(D*J3/(6*sl(n))+J4/(24*n))/vl**2);c6=hi(S*J3*J3/(72*vl**3*n))
 err=hi(c2*I(d,4)+c4*I(d,6)+c6*I(d,8))
 s0=a*sl(vl*n)
 tail=TG(dh,s0,2)+F(1,1000)
 ref=TG(F(1,2),s0,2)+I(F(1,2),4)/(12*vl*n)
 return lo(F(5,4)-err-tail-ref)
assert 32*64*F(1,3)**63<pad**2
assert 32*64**3*F(1,3)**63<pad
assert 4*64*F(1,3)**63<pad
assert 1200*49**2*F(3,8)**24<F(1,1000)
vals=[cell(F(j,192),F(j+1,192)) for j in range(64)]
assert min(vals)>F(9,100)
print(len(vals),min(vals),float(min(vals)),vals.index(min(vals)))
```

Executed output:

```
64 195220409414601/2000000000000000 0.0976102047073005 63
```

## 6. Next kernel obligations

Prove the weighted child L2 recurrence and the exact source
mean/variance/Taylor/group comparisons for all cells; implement
the rational directed sqrt, exp, tangent and breakpoint replay in
Lean, connect the new signed source comparison to the real
integral, and prove the closed 64-cell acceptance in the kernel.
The already existing exact Fourier detilting endpoint can then be
applied. The mathematical candidate removes both the large-tilt
binomial-mode envelope and the large-tilt good/bad Fourier
stratum path, but does not yet prove the Lean large-tilt endpoint.
Moderate and finite small tilt, central and finite base remain
independent. Keep #228 and #1 open.
