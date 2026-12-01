# Three unbounded original-source saddle domains

Root #1; task #228; claim 7301834576. Refs #158, #292, #348, #353,
#354, #359. Stacked on CI-successful #348 da2d5c11aedb711036745eec452e64b713cc6d07;
seven byte-identical Lean dependencies from #359 dd3abeb162e8946c56a47262589c58e4373e29db
(Research 46577803687 success). New Lean candidates are NOT yet the full
Fourier positivity theorem. This note provides a new mathematical
actual-source bound with exact rational external replay on unbounded domains.

## 1. Results

For P=numB(2m), q=0, z in (0,1), reference mu,V as in #158,
h_j=P[j]z^j/P(z), and integer k>=1, let
C=pi V^(3/2)(2h_k-h_(k-1)-h_(k+1)).
Using the inherited actual-source path and analytic comparisons of #158/#353
and the uniform replacements proved below, the new certificates give:

* **Large tilt**: 0<z<=1/3, N=mz>=2048, k=mu-1:
  C >= 23405337368790387707/10^20 > 23/100.
  32 exact closed z cells, each for the entire N>=2048 half-line.
* **Moderate tilt**: 1/3<=z<=8/9, m>=8192, k=mu-4/(1-z):
  C >= 15438691060684971793/(5*10^19) > 3/10.
  64 exact closed z cells, each for the entire m>=8192 half-line.

No upper row or effective-count assumption. All acceptance comparisons
use exact Fraction arithmetic. In either domain C>0 yields strict
original coefficient log-concavity via AM-GM and detilting, as in #353.
These are mathematical interval-certificate candidates; full interval
soundness, analytic instantiation and closed kernel evaluation remain.

Large N=2048 already overlaps #353 (2048<=m<=8192, 49<=mz<=2731)
and #158 (m>=8192, 15<=mz<=65538). Moderate m=8192 overlaps #353.
Together with the #354/#335/#329/#322/#359 shift-four candidates,
the following three domains suffice, with no other analytic branches:

  m>=2048; large: 0<z<=1/3, mz>=49, k=mu-1;
  m>=2048; moderate: 1/3<=z<=8/9, k=mu-4/(1-z);
  m>=2048; small: 0<lambda<=1/8, N=m lambda>=128, k=mu-4/lambda.

## 2. Exact geometric coverage

#348 edge_join_49 gives largeShift(m,49/m)<=100.
moderateShift(m,1/3)=largeShift(m,1/3)-5.
#348 moderate_shift_four_join and saddle_at_eighth give
K4(m/8)<=moderateShift(m,8/9).
For m>=2048, m/8>=128. By the three continuous endpoint
intermediate value arguments, every real k in [100,K4(128)]
lies on one of the three saddle domains above. No monotonicity
assumption on the shifted means. #348 central_join then connects
to the central range, and #382/#383 address the edge. No separate
shift-five, unshifted-small, aggregate-large, aggregate-small or
#300 shoulder certificate is necessary for this original-source
route once these three curvature theorems are kernel certified.
The new integer_partition has only those three parameter disjuncts
plus the edge and central endpoints. It assumes no analytic conclusion.

## 3. Uniform actual lag scaling

For actual l_i, p_i=z^w/(1+z^w), w=2^i, write
Q_i=||p_i l_i||_2. On the SAME literal law, #292 gives Q_i<=7/4,
and the exact floor capacity gives Q_i<=m p_i/w. More generally
if Q_i<=C_i (including the sharper recursive #158 bound), and
N=m r>=N0>0, then

  Q_i/sqrt(N) <= min(C_i/sqrt(N0), sqrt(C_i p_i/(r w))).

This follows by multiplying the two caps. The new Lean theorem
actual_normalized_lag_by_scale instantiates the verified source
law for arbitrary positive r. Thus r=1 for moderate, r=z for
large, and r=lambda for small. No comparison-law independence
assumption enters this interpolation.

For any x>=n>0, cn>=2, the tangent inequality
x/n<=exp((x-n)/n) gives
(x/n)^2 exp(-cx)<=exp(-cn).
Since (x/n)^(3/2)<=(x/n)^2, we can evaluate every full Fourier
interval volume term x^(3/2) exp(-cx) at n. The two Lean lemmas
squared_volume_le and cubic_sqrt_volume_le prove this bound
without a derivative or any sampled monotonicity.

## 4. Moderate tilt uniform comparison

Use exactly the variance floor, group damping and signed Gaussian
comparison of #353, with fixed M=8192 in all lower floor factors
1-w/M. All upper floors use m/w. Let vl<=V/m<=vu. The positive
variance shift divided by m is bounded using E l_i/m <=
min(1/w,3/(2p_i M)). The omitted w>=512 have nonpositive variance
shift because v(2w)/v(w)<=4 z^w<1/2. The B3/m and B4/m tails
are <=16*2*512^3*(8/9)^512 <10^-12; reference variance tail is
smaller.

For A=||mu_j-k||_2/sqrt(m), split at a chosen fine cutoff.
Use uncapped independent geometric comparison variables with
outward upper ratios r_i for the prefix; actual lags are dependent.
The exact recursion l_i<=(l_(i-1)+1)/2+e_i gives
l_i<=1-2^-i+sum_{j<=i} 2^(j-i)G_j, hence the low displacement
is <=Z=sum_i A_i(1-2^-i)+sum_j c_j G_j, c_j=sum_{i>=j} A_i 2^(j-i).
Here A_i are upper endpoints for 2w(p_i-p_(i+1)).
The interval evaluation uses Var Z=sum c_j^2*r_j/(1-r_j)^2
and EZ=sum A_i(1-2^-i)+sum c_j*r_j/(1-r_j).
With S=4/(1-z), for 0<=X_low<=Z,
(X_low-S)^2 <= (Z-S)^2+S^2 (endpoint convexity).
Pay the low norm with sqrt(Var Z+max(EZ-S)^2+S_upper^2)/sqrt(M).
For every retained coarse level use the minimum of
2w*C/sqrt(M), 2sqrt(w*C*z_upper^w), A_i*C/(p_lower sqrt(M)),
A_i*sqrt(C/(p_lower*w)), with C=7/4, omitting the last two if
p_lower=0. These follow from section 3 and 2w(p_i-p_(i+1))<=2wp_i.
The omitted coarse norm is <=4 sqrt(512*C*(8/9)^512)<10^-9
since the successive dyadic square-root terms have ratio <1/2.
Minkowski gives A; minimize across valid cuts. No artificial upper m.

Write D for the normalized positive variance shift upper and
av=1+D/vl. With amin lower bound on V_j/V, the #353 Gaussian
lower bound is g times the larger of

  av^(-3/2) - 3 A^2/(2 vl amin^(5/2)),
  c^(-3/2) [5/2-3av/(2c)-13 A^2/(5 vl c)],
  c=min(1,amin/(16/25)), g=sqrt(pi/2)>6/5.

Only use a positive bracket for lower multiplication by 6/5.
With J3=B3/m, J4=B4/m upper bounds, the low angular error is bounded by

  [(A J3/(6 sqrt(M))+J4/(24 M))/vl^2] I(d,6)
  + J3^2/(72 vl^3 M) I(d,8).

The moderate high-arc probability bound is
exp(-2(m-2)v0(23/48)^2)+exp(-m v0).
Put c0=2(1-2/M)v0_lower*(23/48)^2; use section 3 to evaluate
both full volume payments at M, verifying c0*M>=2 and v0_lower*M>=2
in every cell. All other tail costs (Gaussian tails from the lower
cutoff, lattice cost) are evaluated at M via inclusion and V>=vl M.
This proves the uniform moderate lower comparison from the same
actual law and the inherited #353 analytic inequalities.

## 5. Large tilt uniform comparison

Use #158's curvature-only large-tilt bound, q=0. For N=mz>=N0=2048,
m>=M=3N0 since z<=1/3. Let vl<=V/N<=vu. The root centered deficit
L2 is <=1 (the tail-ratio argument in #158 section 5).
For w>=2 use #158 recursive upper L1,L2 for p_i l_i, initialized
at 1/2,7/8, with rho_i=p_i/(2p_(i-1)); cap with 3/2,7/4 respectively.
If L2<=C then its normalized bound is
min(C/sqrt(N0),sqrt(C*z_upper^(w-1)/w)), since p_i/z<=z^(w-1).
Multiply by 2w(1-p_(i+1)/p_i) with an outward upper factor.
Thus D=||mu_j-k||_2/sqrt(N) is bounded by 1/sqrt(N0) plus
these normalized sums. For omitted w>=64, norm <=
4 sqrt((7/4)*64*(1/3)^63)<10^-12; successive dyadic terms have
ratio <1/2. The absolute variance shift divided by N uses
E[p_i l_i]/N<=min(L1/N0,z_upper^(w-1)/w) and
w^2 |2(1-p_i)-4v_(i+1)/p_i|, with
v_(i+1)/p_i=z^w(1+z^w)/(1+z^(2w))^2.
Omitted variance shift, B3/N, B4/N and V/N have tails
bounded by 16*2*64^3*3^-63 <10^-12 (for the variance shift use
|2(1-p_i)-4v_(i+1)/p_i|<=6). This avoids N_upper-dependent caps.

Use #158's actual good/bad stratum damping and variance-scaled
Taylor comparison, with M in every lower floor factor,
e_i=exp(-c_i N), c_i=[2f,1,3/2]_i/(1+z_upper)^2.
All non-volume probabilities decrease with N. For the e3
full-volume term, apply section 3 at N0 after verifying c3*N0>=2.
The Taylor coefficients c2,c4,c6 of #158 now have uniform uppers

  (D^2+DV)/(2vl),
  (D J3/(6 sqrt(N0))+J4/(24 N0))/vl^2,
  J3^2/(72 vl^3 N0),

where DV bounds E|V_j-V|/N and J3,J4 bound B3/N,B4/N.
All Gaussian tails start at a sqrt(vl N0) or later; use N0 for
the lattice cost. The resulting curvature lower is 6/5-error.
No unshifted saddle or upper-N-dependent tail is required.

## 6. Exact reproduction

The following code was executed externally with Python 3 exact
Fraction and integer square roots. It preserves the signed or
absolute budgets described above. The positive margins do not depend
on floating point (float prints only after exact acceptance). All
closed z intervals cover their full domains by construction. Failed
exploratory lower thresholds (large N0=1024, moderate M=4096)
are failures of sufficient bounds, not coefficient counterexamples.

```python
from fractions import Fraction as F
from math import isqrt, comb, factorial
from functools import lru_cache
Q=10**20
pad=F(1,10**12)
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
def volume(c,n,vu,r=2):
 assert c*n>=2
 return hi(ex(c*n)*(F(22,7)*su(vu*n))**(r+1)/(r+1))
def rows(zl,zu,ws):
 out=[]
 for w in ws:
  x,y=zl**w,zu**w
  pl,ph=lo(x/(1+x)),min(F(1,2),hi(y/(1+y)))
  ql,qh=lo(x*x/(1+x*x)),min(F(1,2),hi(y*y/(1+y*y)))
  vl,vh=lo(pl*(1-pl)),hi(ph*(1-ph));ul,uh=lo(ql*(1-ql)),hi(qh*(1-qh))
  ac=hi(2*w*min(ph-ql,y*(1-x)/((1+x)*(1+x*x))))
  out.append(dict(w=w,pl=pl,ph=ph,ql=ql,qh=qh,vl=vl,vh=vh,ul=ul,uh=uh,ac=ac,r=min(F(1),hi(1-2*vl))))
 return out
def modbounds(M,zl,zu):
 rs=rows(zl,zu,[2**i for i in range(9)])
 vl=lo(sum(2*r['w']*r['vl']*(1-F(r['w'],M)) for r in rs))
 vu=hi(sum(2*r['w']*r['vh'] for r in rs)+pad)
 amin=lo(sum(r['w']*min(2*r['vl'],4*r['ul'])*(1-F(r['w'],M)) for r in rs)/vu)
 assert vl>0 and amin>0
 D=F(0);J3=J4=pad
 for r in rs:
  w=r['w'];pl=r['pl'];cap=F(1,w) if pl==0 else min(F(1,w),F(3,2)/(pl*M))
  D+=hi(w*w*max(0,4*r['uh']-2*r['vl'])*cap)
  J3+=hi(w*w*max(2*r['vh']*(1-2*pl),8*r['uh']*(1-2*r['ql'])))
  J4+=hi(w**3*max(2*max(r['vh']*(1-3*r['vl']),3*r['vh']**2),16*max(r['uh']*(1-3*r['ul']),3*r['uh']**2)))
 sL,sU=4/(1-zl),4/(1-zu)
 A=F(10**6)
 for cut in range(len(rs)):
  if any(r['r']>=1 for r in rs[:cut+1]):break
  ml=mh=sum(r['ac']*(1-F(1,2**j)) for j,r in enumerate(rs[:cut+1]));var=F(0)
  for j,r in enumerate(rs[:cut+1]):
   c=sum(s['ac']/2**i for i,s in enumerate(rs[j:cut+1]));rho=r['r']
   ml+=lo(c*rho/(1-rho));mh+=hi(c*rho/(1-rho));var+=hi(c*c*rho/(1-rho)**2)
  coarse=F(1,10**9)
  for r in rs[cut+1:]:
   w,p,C=r['w'],r['pl'],F(7,4)
   b=min(hi(2*w*C/sl(M)),hi(2*su(w*C*zu**w)))
   if p>0:b=min(b,hi(r['ac']*C/(p*sl(M))),hi(r['ac']*su(C/(w*p))))
   coarse+=b
  A=min(A,hi(su(var+max((x-y)**2 for x in [ml,mh] for y in [sL,sU])+sU*sU)/sl(M)+coarse))
 return rs,vl,vu,amin,D,J3,J4,A
def modcheck(b,M,a):
 rs,vl,vu,amin,D,J3,J4,A=b
 def damp(t,omit):
  return lo(sum(r['w']*max(0,1-F((1+omit)*r['w'],M))*min(2*r['vl']*(1-(t*r['w']/2)**2/6)**2,4*r['ul']*(1-(t*r['w'])**2/6)**2)/2 for r in rs if t*r['w']<=2)/vu)
 d=damp(a,2)
 if d<=0:return F(-1)
 av=1+D/vl
 base=1/(av*su(av))-F(3,2)*A*A/(vl*amin*amin*sl(amin))
 c=min(F(1),amin/F(16,25));jb=F(5,2)-F(3,2)*av/c-F(13,5)*A*A/(vl*c)
 if jb>0:base=max(base,jb/(c*su(c)))
 if base<=0:return F(-1)
 G=lo(F(6,5)*base)
 err4=hi((A*J3/(6*sl(M))+J4/(24*M))/(vl*vl));err6=hi(J3*J3/(72*vl**3*M))
 err=hi(err4*I(d,6)+err6*I(d,8))
 t=a;tail=F(0)
 while t<1:
  y=min(2*t,F(1));dh=damp(y,0);assert dh>0
  tail+=TG(dh,t*sl(vl*M),2);t=y
 v0=rs[0]['vl'];c0=2*(1-F(2,M))*v0*F(23,48)**2
 tail+=volume(c0,M,vu)+volume(v0,M,vu)
 ref=TG(amin/2,a*sl(vl*M),2)+I(amin/2,4)/(12*vl*M)
 return lo(G-err-tail-ref)
def modscan(M,nb=64):
 assert 16*2*512**3*F(8,9)**512<pad
 assert 4*512*F(8,9)**512<pad
 assert 16*512*F(7,4)*F(8,9)**512<F(1,10**18)
 assert 2*F(8,9)**512<F(1,4)
 aa=[F(1,8),F(1,16),F(1,32),F(1,64),F(1,4),F(1,2),F(3,16),F(3,32),F(3,64),F(5,64),F(7,64)]
 worst=F(10);bad=[]
 for j in range(nb):
  zl=F(1,3)+F(5*j,9*nb);zu=F(1,3)+F(5*(j+1),9*nb)
  b=modbounds(M,zl,zu)
  e=max(modcheck(b,M,a) for a in aa)
  if e<=0:bad.append((j,e))
  worst=min(worst,e)
 print('MOD',M,nb,'bad',bad,'worst',worst,float(worst),flush=True)
 return not bad
def highbounds(N,zl,zu):
 M=3*N
 rs=rows(zl,zu,[2**i for i in range(6)])
 for r in rs:
  w=r['w'];x=zl**w;y=zu**w
  r.update(Vlo=lo(zl**(w-1)/(1+y)**2),Vhi=hi(zu**(w-1)/(1+x)**2),Wlo=lo(zl**(2*w-1)/(1+y*y)**2),Whi=hi(zu**(2*w-1)/(1+x*x)**2))
 vl=lo(sum(2*r['w']*r['Vlo']*(1-F(r['w'],M)) for r in rs))
 vu=hi(sum(2*r['w']*r['Vhi'] for r in rs)+pad)
 assert vl>0 and vu>0
 D=hi(1/sl(N));DV=F(0);J3=J4=pad
 L1=F(1,2);L2=F(7,8)
 for i,r in enumerate(rs):
  w=r['w'];pl,ph,vlr,vhr,ul,uh=r['pl'],r['ph'],r['vl'],r['vh'],r['ul'],r['uh']
  if i:
   x=zu**(w//2);rho=hi(x*(1+x)/(2*(1+x*x)))
   L1=min(F(3,2),hi(F(1,2)+ph/2+rho*L1));L2=min(F(7,4),hi(F(7,8)+ph/2+rho*L2))
   rat=lo(zl**w*(1+zl**w)/(1+zl**(2*w)))
   D+=hi(2*w*(1-rat)*min(hi(L2/sl(N)),su(L2*zu**(w-1)/w)))
  rrlo=lo(zl**w*(1+zl**w)/(1+zu**(2*w))**2)
  rrhi=hi(zu**w*(1+zu**w)/(1+zl**(2*w))**2)
  DV+=hi(w*w*max(abs(2*(1-pl)-4*rrlo),abs(2*(1-ph)-4*rrhi))*min(L1/N,zu**(w-1)/w))
  J3+=hi(w*w*max(2*r['Vhi']*(1-2*vlr),8*r['Whi']*(1-2*ul)))
  J4+=hi(w**3*max(2*r['Vhi'],16*r['Whi']))
 D+=pad;DV+=pad
 return rs,vl,vu,D,DV,J3,J4
def highcheck(b,N,zu,f,a):
 M=3*N;rs,vl,vu,D,DV,J3,J4=b;v0=rs[0]['Vlo']
 good=2*(1-f-F(2,M))*v0*(1-a*a/24)**2
 for r in rs[1:]:
  w=r['w']
  if w*a<=2:good+=w*max(0,1-F(3*w,M))*min(2*r['Vlo']*(1-(w*a/2)**2/6)**2,4*r['Wlo']*(1-(w*a)**2/6)**2)
 d=lo(good/(2*vu));dh=lo(F(1,5)*2*(1-f-F(1,M))*v0/vu)
 d1=lo(F(1,5)*(1-F(2,M))*v0/vu);d2=lo(F(1,5)*(F(1,2)-F(2,M))*v0/vu)
 assert min(d,dh,d1,d2)>0
 c1=2*f/(1+zu)**2;c2=1/(1+zu)**2;c3=F(3,2)/(1+zu)**2
 s0=a*sl(vl*N)
 a2=hi((D*D+DV)/(2*vl));a4=hi((D*J3/(6*sl(N))+J4/(24*N))/(vl*vl));a6=hi(J3*J3/(72*vl**3*N))
 err=hi(a2*I(d,4)+a4*I(d,6)+a6*I(d,8)+ex(c1*N)*(I(d1,2)+2)+ex(c2*N)*I(d2,2)+volume(c3,N,vu)+TG(dh,s0,2)+TG(F(1,2),s0,2)+1/(2*vl*N))
 return lo(F(6,5)-err)
def highscan(N,nb=32):
 assert 16*F(7,4)*64*F(1,3)**63 < pad**2
 assert 2*F(1,3)**64<F(1,4)
 assert 16*2*64**3*F(1,3)**63<pad
 fs=[F(1,6),F(1,8),F(1,5),F(1,12),F(1,4),F(1,3),F(1,16),F(1,24),F(1,32)]
 aa=[F(1),F(3,4),F(5,4),F(3,2),F(1,2),F(5,8),F(3,8)]
 worst=F(10);bad=[]
 for j in range(nb):
  zl,zu=F(j,3*nb),F(j+1,3*nb);b=highbounds(N,zl,zu)
  v=max(highcheck(b,N,zu,f,a) for f in fs for a in aa)
  if v<=0:bad.append((j,v))
  worst=min(worst,v)
 print('HIGH',N,nb,'bad',bad,'worst',worst,float(worst),flush=True)
 return not bad
if __name__=='__main__':
 assert modscan(8192,64)
 assert highscan(2048,32)
```

Executed outputs:
```
MOD 8192 64 bad [] worst 15438691060684971793/50000000000000000000 0.30877382121369945
HIGH 2048 32 bad [] worst 23405337368790387707/100000000000000000000 0.23405337368790388
```

All arithmetic enclosures use rational Taylor lower bound for exp,
reciprocal upper bound for exp(-x), repeated outward squaring and
integer square-root enclosures. For x>=64, use exp(1)>27/10 and
exp(-x)<=(10/27)^min(100,floor x). No numerical oracle.

## 7. Evidence boundary

Local Lean/Lake/gh unavailable and direct git DNS failed. Mandatory
local check_research.py not run. Require exact-head CI and independent
review. The new Lean source has actual normalized lag scaling,
uniform exponential volume bounds and the explicit geometric
partition, not the complete analytic endpoint. No prior-row LC/PC,
independence of actual lags, external result as a theorem hypothesis
in a terminal proof, or changes to protected definitions.
All 96 unbounded cells are externally replayed only. Remaining:
formalize the inherited source-specific Taylor and high-arc comparisons,
interval elementary evaluation and closed finite/unbounded cell checks
(including the small tilt cells); connect actual positivity to the
three-domain partition and verified edge/central/finite row endpoints.
Keep #228/#314/#1 open.
