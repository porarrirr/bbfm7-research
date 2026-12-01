# Shift-one large tilt: discrete score and signed variance

Status: mathematical proof candidate for the complete large-tilt branch of
#397/#439, with exact independent rational replay. The new Lean modules
formalize component statements; their compilation, and the complete
source-level Lean endpoint, have NOT been verified. Base #410 at
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6. No changes to protected files.
No claim about the moderate or small tilt, central replay, or finite base.

## Target and new mechanism

For every m >= 2048, 0 < z <= 1/3, N=m*z >= 49, and integer k >= 1
with k=mu(z)-1, prove the strict Turan inequality for the original
P_m=numB(2m). This is the actual shift-one saddle in #397, not the
different saddle of #172. The interval 0<z<=1/6 needs NO Fourier
inversion or quadrature. The remaining interval uses a one-sided
Gaussian bound with no variance error and a finite-breakpoint
maximum, rather than a finite-row or count cutoff.

Use the actual finite path law from #410: w_i=2^i, M_i=floor(m/w_i),
j_i=M_i-L_i, j_(i+1)<=floor(j_i/2). The path polynomial is the product
of (1+X^w_i)^(2(M_i-L_i)) (1+X^(2w_i))^L_i. The tilted path weights
are proportional to product_i r_i^L_i, where p_i=z^w_i/(1+z^w_i),
v_i=p_i(1-p_i), and r_i=1-2v_i. The new DiscreteSourceLaw transports
an arbitrary additive payoff on the actual polynomial under precisely
this law; in particular it gives the exact normalized coefficient.
The proof cancels the child mass against its actual block likelihood.
There is no independent approximation of the lags.

Conditional on a path, the Bernoulli variables are independent. The
conditional excess E_i=L_i-minimum admissible lag has geometric
survival ratio <=r_i: conditional future completion weight is
antitone in the selected lag, so shifting its tail by h multiplies
its weight by at most r_i^h. Also L_i <= (L_(i-1)+1)/2+E_i and
L_0=E_0. This is the literal block ratio of #410 and the geometric
tail argument of #172. The actual path mean is mu-D where
D=sum_i 2w_i(p_i-p_(i+1))L_i>=0. The path variance is
V_L=V+sum_i w_i^2(4v_(i+1)-2v_i)L_i.

## 1. Binary merges have a definite variance sign

Write v(x)=x/(1+x)^2. For 0<=x<=1/3,
(1+x^2)^2-2x(1+x)^2
=1-2x-2x^2-2x^3+x^4 >= 1/27.
Consequently 4v(x^2)<=2v(x). Since all z^w_i<=1/3, this gives
V_L<=V on EVERY supported path. LargeTiltVarianceSign proves the
corresponding candidate Lean statements on actualBits and varShift.

This both bounds the residual variance in the discrete argument and
eliminates the absolute variance cost in the signed Fourier comparison:
cos(delta*theta) exp(-V_L theta^2/2)
>= exp(-V theta^2/2)
   - (delta*theta)^2/2 exp(-V_L theta^2/2).

## 2. Exact discrete score, 0<z<=1/6

Write p=p_0, a=1-2p, Rho=r_0, and A0=2(p_0-p_1)L_0.
Summing the survival-ratio inequality gives
E L_0^2 <= (1+Rho)/(1-Rho) E L_0.
Since 2(p_0-p_1)Rho/(1-Rho)=a, E A0<=a and
E A0^2 <= a(1+Rho)/Rho E A0. For s=1/2+p,
E(A0-s)^2 <= s^2+max(0,a(1+Rho)/Rho-2s)*a.
On a band [l,Z], use t=1-2p(l), rho=(1+t^2)/2,
s(Z) for the constant square and s(l) for the subtraction.
The coefficient t(1+rho)/rho=t+2t/(1+t^2) is increasing on [0,1].
Choose C so the resulting upper bound is <= C^2.

The geometric excess second moment gives
||p_i E_i||_2 <= (1+z^w_i)/sqrt(2).
Applying Minkowski to the lag recursion proves
||p_0 L_0||_2<=5/6, ||p_1 L_1||_2<=7/8,
||p_i L_i||_2<=3/4 for i>=2. For the induction use
p_i/(2p_(i-1))=x(1+x)/(2(1+x^2)),
x=z^w_(i-1), and 1/sqrt(2)<=71/100.
The deterministic capacity also gives
p_i L_i <= m*z^w_i/w_i.
Set c_1=7/8, c_i=3/4 for i>=2. Then
H0=||sum_(i>=1) 2w_i(p_i-p_(i+1))L_i||_2
<=2 sum_(w>=2 dyadic) min(w*c_i,N*Z^(w-1)).
Thus E D<=t+H0 and ||D-s||_2<=C+H0.

For w=2,4,8,16,32, the squared normalized bound is
(C+2 sum min(w*c_i,N*Z^(w-1)))^2/N.
On each interval between breakpoints this is
A^2/N+2AB+B^2*N, a convex function. It attains its maximum
at an endpoint; after the final breakpoint it decreases.
So checking N0 and the five possible breakpoints >=N0 proves the
bound for ALL N>=N0, not merely sampled N. The omitted tail in
H0/sqrt(N) is <=4 sqrt(64 Z^63)<1/1000, since each successive
dyadic square-root term has ratio <=1/2. Choose H to bound
(C+H0)/sqrt(N).

Extract n=2m-2ceil(f*m) unit Bernoulli variables on the good paths
L_0<=ceil(f*m). Bad probability beta<=exp(-alpha*N), where
alpha=2f/(1+Z)^2. Conditional on a good path, write the tilted
coefficient variable as Bin(n,p)+R (independent conditional on
this same path). This is the literal unit factor extraction
in DiscreteSourceLaw. The residual has variance at most V-n*v_0
by Section 1. An upper bound for this divided by N is
Vcap=2(f+1/2048)/(1+l)^2
 +sum_(w=2,4,8,16,32) 2w*Z^(w-1)/(1+l^w)^2+4*64*Z^63.

Let b_n(j) denote binomial mass, zero outside [0,n]. Set
B(t)=b_(n+2)(t), M=max B(t), A=(n+2)p(1-p),
T=(n+1)(n+2)p^2(1-p)^2, t=j+1,
u=t-((n+1)p+1/2).
The exact polynomial binomial identity is
T*(2b_n(j)-b_n(j-1)-b_n(j+1))
=B(t)*(A+a^2/4-u^2).
It holds also at j=-1,0,n,n+1 and all exterior indices by
zero padding. The interior algebra and score envelope are
independently verified in #172 (46466403134).

Here is the global envelope argument, including endpoints.
A mode is floor((n+3)p). Write x=t-(n+3)p and f0 for the
fractional part of (n+3)p. Along the ratios away from the mode,
each loss numerator is a consecutive distance to (n+3)p,
with sum (x^2+x+f0(1-f0))/2 <= (x+1/2)^2/2.
Each denominator is >=(n+3)p(1-p)>=A. Multiplying ratios
and using product(1-loss)>=1-sum(loss) proves
M*(1-(u+a)^2/(2A))<=B(t)<=M. It also holds beyond the
first zero, where the lower envelope stays nonpositive.
The signed score envelope of #172 yields, for A>=4,
T*Delta^2 b_n(j)>=M*(A-3u^2/2-a*u-a^2/2).

In the convolution take j=k-R. Its conditional mean of u
is exactly D-s because k=mu-1. Hence
E[1_G u^2]<=N*(Vcap+H^2) and
E[1_G u]<=max(0,t-s(l))+H*sqrt(N)+beta.
The latter follows from D>=0, E D<=t+H0 and s<=1.
The negative linear term -a E[1_G u] is bounded below by
the negative of this nonnegative upper bound.
A bad path contributes at worst -1 to the signed second difference.
Therefore the actual normalized source h_k satisfies
Delta h_k>=M*K/T-beta, where
K/N >= A_l*(1-b)-3/2*(Vcap+H^2)-H/sqrt(N0)
        -(max(0,t-s(l))+1/2+b)/N0,
A_l=2(1-f)/(1+Z)^2 and b>=exp(-alpha*N0).
We have A_l*N<=A<=2N and T<=4N^2.
Chebyshev puts at least 3/4 of B within radius 2sqrt(A);
this interval has <=4sqrt(A)+1 integers, hence M>=1/(6sqrt(A))
since A>=4. It follows beta*T/(M*N)<=36*N^(3/2)*beta.
For alpha*N0>=2 the last expression is at most
36*N0^(3/2)*exp(-alpha*N0) by the elementary exponential
tangent bound N/N0<=exp((N-N0)/N0).
Use the reciprocal of the positive 32nd-degree exponential
Taylor sum to bound this tail, with outward rational square roots.

Eight bands below give K/N minus tail >1/25. Thus
Delta h_k>=M/(100N). Moreover h_k<=M/(1-p)^2+beta<=2M:
the modal mass of Bin(n,p) is <=M/(1-p)^2 by adding two failures,
and the certified tail 36*N^(3/2)*beta<1 bounds beta/M.
AM-GM implies the relative Turan margin >=Delta h_k/(2h_k)
>=1/(400N). Tilting cancels from the relative Turan quotient.

## 3. Complement 1/6<=z<=1/3

For this interval use the literal retained-factor comparison and
reference Gaussian integral of #158/#397/#410 with the following
changes. The geometric moment recursion now yields
||p_0 L_0||_2<=1, c_1=17/16, c_2=4/5, c_i=3/4 (i>=3).
For root shift one, E(A0-1)^2<=1, since
a(1+rho)/rho<=2. Thus bound the normalized phase norm by the
finite-breakpoint maximum of
(1+sum_(w=2,4,8,16,32) 2*(1-rat_l)*min(w*c_i,N*Z^(w-1)))^2/N,
where rat_l=l^w*(1+l^w)/(1+l^(2w)).
The remaining normalized tail <10^-12. In each of 64 closed
z bands take N0=2048*l, with no upper N limit. All capacities
are bounded using m>=2048. Use the Section 1 one-sided Gaussian
comparison; in particular the coefficient of I(d,4) is D^2/(2vl),
NOT (D^2+absolute variance cost)/(2vl).

Here D bounds ||mu_L-k||_2/sqrt(N); vl*N<=V<=vu*N;
J3,J4 bound path cubic/fourth costs divided by N. The normalized
curvature error is the sum used in #158, with this one-sided
coefficient, signed cubic cost v*abs(1-2p), and lattice payment:
a2*I(d,4)+a4*I(d,6)+a6*I(d,8)
+exp(-c1*N0)*(I(d1,2)+2)+exp(-c2*N0)*I(d2,2)
+volume(c3,N0,vu)+TG(dh,s0,2)+TG(1/2,s0,2)+1/(2vl*N0).
Here I(d,r)=integral_0^infty s^r exp(-d*s^2) ds and TG is the
tangent upper bound on its tail, explicitly implemented below.
The good stratum L_0<=f*m retains the root unit factors
and all usable nonunit groups; up to two factors are omitted.
The two subsequent strata retain at least m-2 and m/2-2 unit
factors, respectively, and the last is paid by full interval volume.
The missing reference Gaussian on the bad strata costs <=2
times the first bad probability. All exponential volume bounds
decrease after N0 since c*N0>=2 (same exponential tangent).
The reference curvature integral sqrt(pi/2)>5/4 using pi>25/8.
The 64-band exact rational lower bound exceeds 1/125 (0.008);
its minimum is approximately 0.008037051347623536.
Together the two intervals exhaust the full required large tilt.
The second interval still requires formal transport of the analytic
bounds and kernel replay; numerical positivity is not a proof of that
Lean endpoint.

## 4. Reproduction and verification boundary

Run the two Python code blocks below with Python 3. Every acceptance
uses exact Fraction arithmetic (float only prints the final margin).
The eight-band Lean checker is an independent closed decide +kernel
candidate. The three new modules have not been compiled here.
Local lean/lake/elan/gh are unavailable and direct GitHub DNS failed.
The PR is a draft for actual kernel verification, not a terminal
proof. Remaining formal work: connect the binomial identity
including zero padding, mode envelope, exact lag moments and scalar
band soundness to source_joint_coefficient; formalize the complement
Fourier budget against the literal source and replay its 64 bands.
Moderate tilt and finite base are independent unresolved obligations.

### Discrete replay

```python
from fractions import Fraction as Q
from math import isqrt, factorial
def su(x): return Q(isqrt(x.numerator*10**6//x.denominator)+1,1000)
def sl(x): return Q(isqrt(x.numerator*10**6//x.denominator),1000)
def p(x):return x/(1+x)
def s(x):return Q(1,2)+p(x)
rows=[(Q(0),Q(1,64),49,Q(13,100)),(Q(1,64),Q(1,32),49,Q(27,200)),(Q(1,32),Q(1,16),64,Q(23,200)),(Q(1,16),Q(3,32),128,Q(7,100)),(Q(3,32),Q(1,8),192,Q(21,400)),(Q(1,8),Q(9,64),256,Q(17,400)),(Q(9,64),Q(5,32),288,Q(1,25)),(Q(5,32),Q(1,6),320,Q(9,250))]
ws=[2,4,8,16,32];caps=[Q(7,8)]+[Q(3,4)]*4
out=[]
for l,Z,N,f in rows:
    N=Q(N);t=1-2*p(l);r=(1+t*t)/2
    assert N<=49 or N<=2048*l
    C=su(s(Z)**2+max(0,t*(1+r)/r-2*s(l))*t)
    breaks=[N]+[w*c/Z**(w-1) for w,c in zip(ws,caps) if w*c/Z**(w-1)>=N]
    def sq(n):return (C+2*sum(min(w*c,n*Z**(w-1)) for w,c in zip(ws,caps)))**2/n
    assert 16*64*Z**63<Q(1,1000000)
    H=su(max(map(sq,breaks)))+Q(1,1000)
    V=2*(f+Q(1,2048))/(1+l)**2+sum(2*w*Z**(w-1)/(1+l**w)**2 for w in ws)+4*64*Z**63
    A=2*(1-f)/(1+Z)**2;alpha=2*f/(1+Z)**2
    assert alpha*N>=2 and A*N>=4
    b=1/sum((alpha*N)**j/factorial(j) for j in range(33))
    K=A*(1-b)-Q(3,2)*(V+H**2)-H/sl(N)-(max(0,t-s(l))+Q(1,2)+b)/N
    tail=36*N*su(N)*b
    assert tail<1 and K-tail>Q(1,25)
    out.append(K-tail)
assert all(rows[i][1]==rows[i+1][0] for i in range(7))
print(len(out),float(min(out)))
```

### Complement replay

```python
from fractions import Fraction as F
from math import isqrt,comb,factorial
from functools import lru_cache
Q=10**20;pad=F(1,10**12)
def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sl(x):
 x=F(x);return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
@lru_cache(None)
def ex(x):
 x=F(x);assert x>=0
 if x>=64:return hi(F(10,27)**min(100,int(x)))
 k=0
 while x>1:x/=2;k+=1
 v=t=F(1)
 for j in range(1,25):t*=x/j;v+=t
 v=hi(1/v)
 for _ in range(k):v=hi(v*v)
 return v
@lru_cache(None)
def I(d,r):
 assert d>0 and r%2==0
 v=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):v=hi(v*(j-1)/(2*d))
 return v
@lru_cache(None)
def TG(d,a,r):
 assert d>0 and a>0
 return hi(ex(d*a*a)*sum(comb(r,j)*factorial(j)*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1)))
def volume(c,n,vu):
 assert c*n>=2
 return hi(ex(c*n)*(F(22,7)*su(vu*n))**3/3)
def bounds(N,zl,zu,M=2048):
 rs=[]
 for w in [1,2,4,8,16,32]:
  x,y=zl**w,zu**w
  pl=lo(x/(1+x))
  rs.append(dict(w=w,pl=pl,Vlo=lo(zl**(w-1)/(1+y)**2),Vhi=hi(zu**(w-1)/(1+x)**2),Wlo=lo(zl**(2*w-1)/(1+y*y)**2),Whi=hi(zu**(2*w-1)/(1+x*x)**2)))
 vl=lo(sum(2*r['w']*r['Vlo']*(1-F(r['w'],M)) for r in rs));vu=hi(sum(2*r['w']*r['Vhi'] for r in rs)+pad)
 terms=[];J3=J4=pad
 for i,r in enumerate(rs):
  w=r['w']
  if i:
   C=F(17,16) if i==1 else F(4,5) if i==2 else F(3,4)
   rat=zl**w*(1+zl**w)/(1+zl**(2*w))
   terms.append((2*(1-rat),w*C,zu**(w-1)))
  J3+=hi(w*w*max(2*r['Vhi']*(1-2*r['pl']),8*r['Whi']*(1-2*lo(zl**(2*w)/(1+zl**(2*w))))))
  J4+=hi(w**3*max(2*r['Vhi'],16*r['Whi']))
 def Dsq(n):return (1+sum(a*min(b,n*c) for a,b,c in terms))**2/n
 D=hi(su(max(map(Dsq,[N]+[b/c for a,b,c in terms if b/c>=N])))+pad)
 assert 16*64*F(1,3)**63<pad**2
 assert 32*64**3*F(1,3)**63<pad
 return rs,vl,vu,D,J3,J4
def check(b,N,zu,f,a,M=2048):
 rs,vl,vu,D,J3,J4=b;v0=rs[0]['Vlo']
 good=2*(1-f-F(2,M))*v0*(1-a*a/24)**2
 for r in rs[1:]:
  w=r['w']
  if w*a<=2:good+=w*max(0,1-F(3*w,M))*min(2*r['Vlo']*(1-(w*a/2)**2/6)**2,4*r['Wlo']*(1-(w*a)**2/6)**2)
 d=lo(good/(2*vu));dh=lo(F(1,5)*2*(1-f-F(1,M))*v0/vu)
 d1=lo(F(1,5)*(1-F(2,M))*v0/vu);d2=lo(F(1,5)*(F(1,2)-F(2,M))*v0/vu)
 assert min(d,dh,d1,d2)>0
 c1=2*f/(1+zu)**2;c2=1/(1+zu)**2;c3=F(3,2)/(1+zu)**2
 s0=a*sl(vl*N)
 a2=hi(D*D/(2*vl));a4=hi((D*J3/(6*sl(N))+J4/(24*N))/(vl*vl));a6=hi(J3*J3/(72*vl**3*N))
 err=hi(a2*I(d,4)+a4*I(d,6)+a6*I(d,8)+ex(c1*N)*(I(d1,2)+2)+ex(c2*N)*I(d2,2)+volume(c3,N,vu)+TG(dh,s0,2)+TG(F(1,2),s0,2)+1/(2*vl*N))
 return lo(F(5,4)-err)
vals=[]
for j in range(64):
 l=F(1,6)+F(j,384);Z=l+F(1,384);N=2048*l
 v=check(bounds(N,l,Z),N,Z,F(1,32),F(3,8) if j<15 else F(1,4))
 assert v>F(1,125)
 vals.append(v)
print(len(vals),float(min(vals)))
```
