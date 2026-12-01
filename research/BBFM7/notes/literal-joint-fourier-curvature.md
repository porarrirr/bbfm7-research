# Exact literal joint Fourier transport and sharper shifted Gaussian curvature

Refs #1, #319, #314, #149, #208, #240, #263, #317. Base #240 head
526cd4342cbecb7833e08cb2ff092818b0cf5daf, Research 46551642644 success.
Unchanged exact inversion #208 blob 52437ba2686d80dee95645af2f0e400724524677,
Research 46547618635 success. #317 exact integrated linear Gaussian
payment also passed Research 46563932929. New modules are uncompiled
Lean candidates pending their own pinned CI.

## 1. Exact source law (no independence of the lags)

For prefix numerator P(m,a), the conditional weights of the root
choice j=0,...,a are the literal source block mass
W_j=(1+z)^(2j)(1+z^2)^(m-j) P(m/2,j/2)(z^2).
Their sum is P(m,a)(z). The next conditional law uses m/2,j/2,z^2.
For t arbitrary complex, multiply the local normalized factor
B_j=(1+t)^(2j)(1+t^2)^(m-j)/((1+z)^(2j)(1+z^2)^(m-j))
by the suffix factors at t^2,z^2. Inductively the suffix average
equals P(m/2,j/2)(t^2)/P(m/2,j/2)(z^2). Multiplying by W_j cancels
both normalizers exactly. Thus averaging gives P(m,a)(t)/P(m,a)(z).
The base m=0 is the constant polynomial 1. The depth condition m<2^d
ensures exhaustion; at a=m the protected identity gives numB(2m).
The complex point t need not be nonzero and can be a zero of P.
There is no division by P(t). Real masses are positive for z>=0.

Lean: BBFM7JointSourceFourier.prefix_joint_eval / source_joint_eval
(namespace SourcePathKernel.JointFourier) use arbitrary complex
multiplier c and real-part payoff to match precisely the real-valued
jointExpect of #240, not the distinct modulus-reweighted law of #295.

Independent exact Gaussian-rational diagnostic: m=1..16, every a=0..m,
z in {1/5,1/2,1}, t in {z*(3+4i)/5, iz, -z}; recursively enumerate all
admissible paths, multiply conditional probabilities W_j/sum W_j and
normalized complex factors, and compare the resulting sum to direct
recursive complex evaluation divided by the real mass. All 1368
identities over 39654 weighted paths pass. All arithmetic is Fraction
on real/imaginary parts, no floating-point equality.

## 2. Signed curvature and actual source LC

Set t=z exp(i theta), h(k)=z^k P[k]/P(z).
The actual joint payoff E Re(exp(-ik theta)*product B_j) equals the
finite normalized Fourier phase. Exact cosine orthogonality, including
k=1, gives integral over [0,pi] of 2(1-cos theta)*phase
= pi*(2h(k)-h(k-1)-h(k+1)). If this integral is nonnegative, then
h(k)>= (h(k-1)+h(k+1))/2 >= sqrt(h(k-1)h(k+1)).
All tilt factors and the positive mass cancel. In particular the
direct source does NOT require a density bound or a prescribed relative
margin. Lean candidates jointPhase_eq, joint_curvature_integral,
source_lc_of_joint_integral connect the very same jointExpect to
the verified inversion, avoiding an extra unproved normalization
hypothesis.

## 3. Mathematical improvement to the actual small-tilt outer region

For ORIGINAL source only (no root deletions), 0<lambda<=1/8,
264<=N=m*lambda<=400, L=1/lambda, k=mu-4L integral, mu and V
the #149 full-path reference mean/variance:
the directed rational certificate below gives
    pi V^(3/2) (2h(k)-h(k-1)-h(k+1)) > 3/100.
This is a mathematical continuous-parameter certificate using
the derivation in #149 with the following explicitly changed budgets;
the rational comparisons themselves are external, not Lean replay.
No independent actual lag assumption, previous-row LC, or sampling of m.

Let X=(mu-mu_J)/L>=0. As in #149 §3, conditional excess tails are bounded
by independent capped geometric variables using fresh inverse-CDF
uniforms sequentially, *not* independent actual lags. For each cell
choose one of four cutoff levels. Then 0<=X<=Z+R, with ||R||_2<1/40,
where Z is the nonnegative affine combination of capped geometrics
including the deterministic high tail and floor payments. The
coefficient bounds, truncation, and padding are exactly those of #149
§3-4; q=0 removes the deterministic root deletion charges. The
truncation proof is valid already at N>=264 since every relative level
-3..6 exists (unit level <=-3 and t_6<=64<N). The bounds for omitted
fine predecessors use at most 17 coefficients a(t)<=t, and
||l_i||_2<=8 at t<=1/4096; 8*17/8192 + 4/(3*4096^2)<1/40.
For omitted high displacement use 4*400 exp(-64)<1e-8.
All other high/fine padding terms in #149 remain valid as N<=400<8192.

For S=4 and 0<=x<=z, (x-S)^2<=S^2+max(0,z(z-2S)).
Let Y=min(X,Z); X-Y<=R. By Minkowski,
  ||X-S||_2 <= ||Y-S||_2+1/40.
Using max(0,u)=(u+|u|)/2 and Cauchy-Schwarz,
  ||Y-S||_2^2 <= S^2 + (E Z^2-2S E Z+
       sqrt(E Z^2 E[(Z-2S)^2]))/2.
The moments of Z use exact capped geometric formulas; the actual X
need not have the same mean as Z. For a variance upper v and mean
interval [ml,mh], upper bounds are v+mh^2, v+max((ml-2S)^2,
(mh-2S)^2), and v+max((ml-S)^2,(mh-S)^2)-S^2 respectively.
These are the three actual payments in dominator below. The
certificate chooses the minimum upper A on ||X-S||_2 over four
cutoffs, independent of the unknown actual lags.

## 4. New global supporting line for signed Gaussian curvature

Write a=V_J/V>0 and b=(mu_J-k)/sqrt(V).
The exact half-line Gaussian integral (by differentiating the ordinary
Gaussian Fourier transform twice, justified by integrable Gaussian
moments; finite path sum) is
    integral_0^infty s^2 exp(-a*s^2/2) cos(b*s) ds
      = sqrt(pi/2) a^(-3/2) (1-b^2/a) exp(-b^2/(2a)).
For all real x and 0<=t<=1,
    (1-x) exp(-x/2) >= exp(-t/2) [1+t/2-t^2/2 - (3-t)x/2].
Elementary proof, without differentiation: divide by exp(-t/2).
If x<=1, use exp((t-x)/2)>=1+(t-x)/2 and multiply by 1-x.
Subtract the proposed line; the difference is (x-t)^2/2.
If x>1, exp((t-x)/2)<=1, hence the left side is >=1-x.
Subtracting the line from 1-x gives (1-t)(x-t)/2>=0.
The two coefficients are nonnegative. Apply with x=b^2/a and
weight a^(-3/2) under the actual joint law. Consequently with
H<=E a^(-3/2), T>=E[b^2/a^(5/2)], the Gaussian mixture integral
is >=sqrt(pi/2) exp(-t/2)[(1+t/2-t^2/2)H-(3-t)T/2].
Use H=(1+D/(v_l N))^(-3/2) (Jensen), and
T=A^2/(v_l N amin^(5/2)). Taking t in
{0,1/32,1/16,1/8,1/4,1/2} and maximizing the certified lower
bound never worsens the original t=0 inequality. The code rounds
the exponential in the sign-correct direction; it multiplies by
6/5<sqrt(pi/2) only after a positive bracket is established.
Lean candidates tangent_lower and actual_joint_tangent_budget
prove the supporting line and its transport under the actual
jointExpect, without any independence of a and b.
The exact Gaussian Fourier evaluation and application to the literal
conditional bit means/variances still need formal instantiation.

## 5. Integrated error, tails and overlap

Use #149 §4-7's actual conditional centered Bernoulli product telescope:
B3=sum w^3 v(1-2v), B4=sum w^4 v (deterministic upper envelopes).
On beta=theta*L<=1/4 the two-omission angular group reserve
gives exp(-d*s^2), s=theta*sqrt(V). No good/bad event split.
The difference from the shifted conditional Gaussian mixture,
after averaging, is <= exp(-d*s^2)(E4*s^4+E6*s^6) with
E4=(A*B3_scaled/6+B4_scaled/24)/(v_l^2 N) and
E6=B3_scaled^2/(72 v_l^3 N).
For the ORIGINAL source, there are zero root deletions, so only two
arbitrary omitted bits are charged in d, zero in d1,d2. The omission
cost per bit is <= beta^2/2 (t^2 v(t)<=4/e^2<1).
The lattice multiplier lies between 0 and s^2 and its deficit is
<= s^4/(12V), paid against the Gaussian mixture. Integrate the error
with s^2, and subtract four actual tails, the reference Gaussian tail
and the multiplier error as in #149. Every lower damping exponent
and variance bound uses floor m_i>=m/w_i-1, interval endpoints, and
all omitted scales are bounded by the deterministic paddings.
The high arc bounds in #149 §7 remain valid: their floor bound
m_i-2>=7m/(8w) already holds for m/w>=264, and the root
good-event unit bound only improves for q=0. This gives the positive
lower in the script for every continuous cell, not just its corners.

Extension to 400 is intentional. For m>=3200, lambda=N/m stays <=1/8
on [384,400]. The mean derivative in N is -V/m<=-m/N using v_l>1.
Thus mu(384)-mu(400)>=m*(400-384)/400=m/25.
This exceeds 5m/384-4m/400, so the k=mu-4L image at N=400
is below the #149 k=mu-5L endpoint at N=384. Continuity gives
overlap, with no monotonicity assumption on shifted position.
At N=264 the new position is more central than at 384:
the mean gap exceeds the shift change by the same variance estimate.
This is the direct-source branch, not a new theorem for positive-core
families and not a claim to supersede the separate N=128..512 shoulder
certificate. It reduces the mathematical #149 cutoff and gives an
alternative with a less costly analytic lower bound.

## 6. Reproduction and status

Execute the following code with:
    python shift.py 264 384 256 64 0 64 4 0
    python shift.py 264 384 256 64 64 128 4 0
    python shift.py 264 384 256 64 128 192 4 0
    python shift.py 264 384 256 64 192 256 4 0
    python shift.py 384 400 256 64 0 256 4 0

Executed 4*1728+768=7680 closed continuous boxes. Exact worst
lower values in the five batches:
16817562081307325957/100000000000000000000,
10976718316022603751/100000000000000000000,
504061219864401323/12500000000000000000,
1588645592795115231/50000000000000000000,
35882848603191774681/100000000000000000000.
The smallest is >3/100; the worst density upper <1.603. Printed
decimal displays are not acceptance decisions. The prior N=276
claim of #314 had no retained replay; this new executed computation
supersedes it for q=0, with a different shift and explicit tangent
proof. A coarse-grid N=276 test without the tangent failed the
0.015 budget; an exploratory N=256..260 with the present coarser
mesh also failed; no general smaller-cutoff claim.

Local Lean/Lake/gh are absent and direct Git DNS failed. Mandatory
local check_research.py was not runnable. New proof modules are
candidates only; require pinned Research verification and peer audit.
The remaining mathematical/Lean goal is actual path-bit moment
and reserve instantiation, Gaussian integral and error integration
in Lean, certified replay across the full outer domain and its
connections. No unconditional final Lean curvature or terminal theorem
is claimed. Root and both tasks remain open.

```python
from fractions import Fraction as F
from math import factorial,isqrt,comb
from functools import lru_cache
import sys,time
Q=10**20

def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sqrtlo(x):
 x=F(x);return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def sqrthi(x):return sqrtlo(x)+F(1,Q)
@lru_cache(maxsize=100000)
def ex(t):
 t=F(t); assert t>=0
 k=0
 while t>1:t/=2;k+=1
 s=term=F(1)
 for j in range(1,25):term*=t/j;s+=term
 rem=term*t/25/(1-t/26)
 a,b=lo(1/(s+rem)),hi(1/s)
 for _ in range(k):a,b=lo(a*a),hi(b*b)
 return a,b

def powbox(r,k):
 a=b=F(1);l=h=r
 while k:
  if k&1:a,b=lo(a*l),hi(b*h)
  k//=2
  if k:l,h=lo(l*l),hi(h*h)
 return a,b

@lru_cache(maxsize=100000)
def geom(r,K):
 # distribution min(G,K), P(G>=h)=r^h; exact moments with outward bounds
 if K>=4096:
  return lo(r/(1-r)),hi(r/(1-r)),hi(r/(1-r)**2)
 l,h=powbox(r,K)
 ml=lo(r*(1-h)/(1-r));mh=hi(r*(1-l)/(1-r))
 e2=hi(r*((1+r)-((2*K+1)-(2*K-1)*r)*l)/(1-r)**2)
 return ml,mh,hi(max(0,e2-ml*ml))

def I(d,r):
 assert d>0 and r%2==0
 b=hi(F(9,10)/sqrtlo(d))
 for j in range(1,r//2+1):b=hi(b*(2*j-1)/(2*d))
 return b

def tailgauss(d,a,r):
 assert d>0 and a>0
 return hi(ex(d*a*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1)))
def tailexp(d,a,r):
 return hi(ex(d*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/d**(j+1) for j in range(r+1)))

@lru_cache(maxsize=512)
def rows(a,b):
 ans=[]
 for j in range(-12,7):
  tl,tu=a*F(2)**j,b*F(2)**j
  yl,yh=ex(tu)[0],ex(tl)[1]
  pl,ph=lo(yl/(1+yl)),hi(yh/(1+yh))
  p2l,p2h=lo(yl*yl/(1+yl*yl)),hi(yh*yh/(1+yh*yh))
  vl,vh=lo(pl*(1-pl)),hi(min(F(1,2),ph)*(1-min(F(1,2),ph)))
  v2l,v2h=lo(p2l*(1-p2l)),hi(min(F(1,2),p2h)*(1-min(F(1,2),p2h)))
  # v upper <=1/4, f(v)=v(1-2v) increasing in this domain
  vh=min(F(1,4),vh);v2h=min(F(1,4),v2h)
  # sharp deficit coefficient: p(t)-p(2t) = y(1-y)/((1+y)*(1+y^2))
  ac=hi(2*tu*min(ph-p2l,yh*(1-yl)/((1+yl)*(1+yl*yl)),tu/4))
  ac=max(F(0),ac)
  r=hi(1-2*vl)
  b3=hi(tu**2*max(2*vh*(1-2*vh),8*v2h*(1-2*v2h)))
  b4=hi(tu**3*max(2*vh,16*v2h))
  vd=hi(tu**2*max(0,4*v2h-2*vl))
  ans.append(dict(j=j,tl=tl,tu=tu,pl=pl,ph=ph,vl=vl,vh=vh,v2l=v2l,v2h=v2h,ac=ac,r=r,b3=b3,b4=b4,vd=vd))
 return ans

def damp(rs,N,B,omit):
 ans=F(0)
 for r in rs:
  j,t,u,v,v2=r['j'],r['tl'],r['tu'],r['vl'],r['v2l']
  if j< -3 or B*u>2:continue
  m=min(2*v*(1-(B*u/2)**2/6)**2,4*v2*(1-(B*u)**2/6)**2)
  ans+=lo(t*m*(1-u/N)/2)
 return ans-F(omit,2*N)

def dominator(rs,U,cut,S,q):
 K=F(q,16)+F(1,10**8)
 selected=[r for r in rs if r['j']<=cut]
 for r in rs:
  if r['j']>cut:K+=hi(r['ac']*U/r['tl'])
 K+=sum(r['ac'] for r in selected)
 ml=mh=K;var=F(0)
 for i,r in enumerate(selected):
  c=sum(s['ac']*F(1,2)**j for j,s in enumerate(selected[i:]))
  a,b,v=geom(r['r'],int(U/r['tl']))
  ml+=lo(c*a);mh+=hi(c*b);var+=hi(c*c*v)
 e2=hi(var+mh*mh)
 d2=hi(var+max((ml-2*S)**2,(mh-2*S)**2))
 cross=hi(var+max((ml-S)**2,(mh-S)**2)-S*S)
 A2=hi(S*S+(cross+sqrthi(e2*d2))/2)
 return sqrthi(A2)+F(1,40)

def verify(a,b,N,U,S,q):
 rs=rows(a,b)
 vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/N)) for r in rs if r['j']>=-3)
 vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
 assert vl>1 and vu<F(25,16)
 det=sum(lo(r['tl']*min(2*r['vl'],4*r['v2l'])*(1-r['tu']/N)) for r in rs if r['j']>=-3)-F(q,256*N)
 amin=lo(det/vu)
 d=lo(damp(rs,N,F(1,4),q+2)/vu)
 d1=lo(damp(rs,N,F(1),q)/vu)
 d2=lo(damp(rs,N,F(2),q)/vu)
 assert d>0 and d1>0 and d2>0 and amin>0
 # sum low and high tails explicitly padded
 B3=sum(r['b3'] for r in rs)+F(1,10**6)
 B4=sum(r['b4'] for r in rs)+F(1,10**6)
 D=F(1,10**5)
 for r in rs:
  if r['vd']:
   cap=U/r['tl']
   if r['pl']>0:cap=min(cap,F(3,2)/r['pl'])
   D+=hi(r['vd']*cap)
 A=min(dominator(rs,U,cut,S,q) for cut in range(1,5))
 # E[V_j/V] <= 1 + D/(vl*N)
 av=1+D/(vl*N)
 H=1/(av*sqrthi(av));T=A*A/(N*vl*amin**2*sqrtlo(amin))
 base=max(lo(ex(x/2)[0]*br) if br>=0 else lo(ex(x/2)[1]*br) for x in (F(0),F(1,32),F(1,16),F(1,8),F(1,4),F(1,2)) for br in [(1+x/2-x*x/2)*H-(3-x)/2*T])
 if base<=0:return F(-100),F(100)
 gaussian=F(6,5)*base
 err4=hi((A*B3/6+B4/24)/(vl*vl*N));err6=hi(B3**2/(72*vl**3*N))
 error=err4*I(d,6)+err6*I(d,8)
 s0=sqrtlo(N*vl)/4;s1=sqrtlo(N*vl)
 # use separate ranges for high frequencies, no reference tails hidden
 tails=[]
 for r in (0,2):
  tails.append(tailgauss(d1,s0,r)+tailgauss(d2,s1,r)+tailexp(sqrtlo(N)/25,s1,r)+2*tailexp(sqrtlo(N)/80,8*s1,r))
 reference=tailgauss(amin/2,s0,2)+I(amin/2,4)/(12*N*vl)
 lower=lo(gaussian-error-tails[1]-reference)
 upper=hi(I(d,0)+tails[0])
 return lower,upper

def run(start,end,ucells,ncells,ilo,ihi,S,q):
 Ns=[];cur=start
 while cur<end:
  nxt=min(end,cur+max(1,cur//ncells));Ns.append((cur,nxt));cur=nxt
 worst=None;maxupper=F(0);count=0;t0=time.time()
 for i in range(ilo,ihi):
  a=F(ucells+i,2*ucells);b=F(ucells+i+1,2*ucells)
  for N,U in Ns:
   l,u=verify(a,b,N,U,F(S),q);count+=1
   if worst is None or l<worst[0]:worst=(l,i,N,U)
   maxupper=max(maxupper,u)
   if l<=0 or u>3:
    print('FAIL',i,N,U,float(l),float(u), 'count',count,flush=True);return False
  if i%16==0:print('progress',i,count,float(worst[0]),round(time.time()-t0,1),flush=True)
 print('PASS',count,'worst',str(worst[0]),float(worst[0]),worst[1:],'maxupper',str(maxupper),float(maxupper),'seconds',time.time()-t0,flush=True);return True
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))
```
