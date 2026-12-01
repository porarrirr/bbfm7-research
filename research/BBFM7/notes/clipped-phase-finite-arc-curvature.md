# Clipped phase and disjoint finite-arc source curvature at N >= 208

Refs #1, #314, #149, #303, #307, #317, #318, #322, #325, #327, #328, #329.
Claim 7299740802. Scope differs from the concurrent lattice-multiplier
improvement: retain the existing conservative lattice payment, improve
the angular damping, clip the sine of the actual phase, and pay each
finite Gaussian slab using both endpoints. No claim that the original
source law or global certificate is already Lean-verified.

## 1. Mathematical scope

For the ORIGINAL source P_m=numB(2m), q=0, 0<lambda<=1/8,
N=m*lambda in [208,228], L=1/lambda, k=mu-4L integral, use the actual
path distribution and the same reference mu,V as #322/#329.
The candidate lower bound for
pi*V^(3/2)*(2h(k)-h(k-1)-h(k+1)), h(k)=z^k P_m[k]/P_m(z),
is strictly positive on all closed continuous boxes in Section 5.
This extends #329 at its identical shift (not a claim for core,
deleted root factors, all larger N or arbitrary tilt).
The derivations of #149/#322/#329 supply the actual path moment and
Gaussian mixture bounds and their omitted-level paddings. They
still require kernel instantiation and replay, independently of
the scalar numerical success here. At N>=208 all relative levels
-3..6 exist (t_6<=64<N), the same floor condition m_i-2>=7m/(8w_i)
for the selected upper-arc group holds, and the omitted-high
estimates for N<=400 are unchanged. No independent actual lag
assumption is made.

## 2. Bounded phase-sine cross term

Use #307's retained product inequality with one-omission bounds for
the real local cost and imaginary part, and two omissions for the
imaginary pairs. With uniform D,U,T and E phase^2<=Aphase^2, the
actual finite law satisfies
    E |error| <= D*(U+T^2/2+T*min(1,Aphase)).
Indeed E|sin(phase)|<=1 by normalization and <=E|phase|<=Aphase
by finite Cauchy-Schwarz. No independence is required. This is stronger
than paying Aphase at every frequency.

Let s=theta sqrt(V), beta=theta L, v_l<=V/(NL^2)<=v_u.
With the signed deterministic B3,B4 of #329 and the actual
shift-displacement bound ||(mu-mu_J)/L-4||_2<=A, use
    |error| <= exp(-d s^2) [
       B4*s^4/(24*v_l^2*N)
       + B3^2*s^6/(72*v_l^3*N)
       + B3*s^3/(6*v_l^(3/2)*sqrt(N))
           *min(1,A*s/sqrt(v_l*N)) ].
Multiplying by s^2, the last summand is bounded by E4_cross*s^6
or E5_cross*s^5. We may choose the smaller integrated upper bound
separately on each slab. This does not replace the conditional
variance or discard the actual phase before comparison.

New Lean candidates abs_sin_clipped, rotated_product_error_clipped,
weighted_sine_clipped and weighted_rotated_product_error in
BBFM7ClippedPhaseFiniteArc operate on the actual retained-factor
structure of verified #307, with arbitrary finite normalized weights.
They still need literal dyadic path instantiation, signed-cost and
deterministic reserve instantiation.

## 3. Stronger retained damping

For 0<=x<=2 put P(x)=1-x^2/6+x^4/120-x^6/5040.
The alternating sine series gives sin(x)>=x*P(x). P is positive
and decreasing there: P(2)>0 and P'(x)=-x(1/3-x^2/30+x^4/840)<=0.
Use P(B*t_upper/2), P(B*t_upper) in the two-original/one-merged
angular group bound for beta<=B, including only levels with B*t_upper<=2.
For any actual bit of relative stride t, t^2*v(t)<=t^2*exp(-t)<=4/e^2
<9/16 (e>8/3). Since 1-cos(beta*t)<=beta^2*t^2/2, removing one
bit costs at most 9*beta^2/32, versus beta^2/2 in #329.
Use 9*omit/(32*N) in the scaled angular reserve, not the old
omit/(2*N). This applies to original and merged bits, and Gaussian
or real-part replacements have the same valid angular envelope.
All levels outside the retained window are simply ignored for
damping (their nonnegative exponent cannot hurt).
These scalar improvements have a mathematical proof here but are
not yet kernel-verified.

## 4. Exact finite intervals and Gaussian tail bounds

Put T_r(d,a)=integral_a^infinity s^r exp(-d*s^2) ds.
For d,a>0,
    a*exp(-d*a^2)/(1+2*d*a^2) <= T_0(d,a)
    <= exp(-d*a^2)/(2*d*a).
Upper bound: use s>=a and integrate s*exp(-d*s^2).
Lower bound: integration by parts of exp(-d*s^2)/s yields
T0=exp(-d*a^2)/(2*d*a)-integral_a^infinity exp(-d*s^2)/(2*d*s^2) ds
>=exp(-d*a^2)/(2*d*a)-T0/(2*d*a^2). Rearrange.
Also T_1(d,a)=exp(-d*a^2)/(2*d); for r>=2,
    T_r=(a^(r-1)*exp(-d*a^2)+(r-1)*T_(r-2))/(2*d).
The endpoint terms vanish at infinity by Gaussian decay. All integrals
converge. At a=0 use the full half-line moments: I0=sqrt(pi)/(2sqrt(d)),
I1=1/(2d), I_r=(r-1)*I_(r-2)/(2d).
Bounds 886/1000<sqrt(pi)/2<887/1000 and
1253/1000<sqrt(pi/2) follow from 223/71<pi<22/7.
The latter improves the positive Gaussian lower normalization 6/5.

For a<=b, J_r(d,a,b)=T_r(d,a)-T_r(d,b).
Use upper T_r(d,a) minus lower T_r(d,b) rather than paying
the whole half-line for each slab. This is an exact mathematical
identity. On a parameter box let smin<=sqrt(V)/L<=smax, with
smin=sqrtlo(v_l*N_lower), smax=sqrthi(v_u*N_upper).
For an actual beta slab [a,b], its physical s range is a subset
of [a*smin,b*smax]. Bound its nonnegative payment by integrating
over that larger interval, using the reserve at beta=b. Actual
slabs are disjoint except endpoints; enlarged box intervals may
overlap, which is conservative. Use four low-arc slabs partitioning
[0,1/4] and also take the minimum with the whole low-arc bound.
For the outer arc use beta increments 1/8 from 1/4 to 2,
then the #329 linear-exponential tails starting at beta=2 and
theta=1. The Gaussian-mixture reference tail at beta=1/4 uses
the sharp T2 upper bound, and the lattice multiplier payment
is exactly the old conservative I4/(12*N*v_l). This does not use
the concurrent stronger lambda^2 lattice payment.

The candidate Lean finite_tail_difference and finite_tail_budget
reuse the exact Gaussian integrand and integration results from
CI-successful #303. Lower Mills and exact odd/even tail recurrence,
new angular bound, all numerical cell operations, the actual
normalization and the final integral still require kernel verification.
No external rational computation is supplied as a new axiom.

Audit of the K>=4096 geometric branch: #149 explicitly chooses the
UNTRUNCATED geometric variable in that case, not an approximation of
the capped variable's lower mean. The mean interval and variance
therefore correctly belong to the chosen dominating law. This is
not a mathematical gap in #322/#329; no change is needed.

## 5. Executed exact continuous-box comparisons

The following exact Fraction implementation uses the signed B3,B4,
dominator and all omitted-level constants of #329, and the changes
above. All acceptance decisions are exact; floats only display
diagnostics. The base grid has 128 closed u intervals partitioning
[1/2,1] and N steps of two; recursively bisect u whenever the
lower bound is nonpositive (at most three bisections). Each accepted
leaf covers its full continuous box. Executed results:

* N=216..228, u index 0..31: 192 accepted leaves, min
  3308802396040249609/25000000000000000000.
* N=216..228, u index 32..63: 192, min
  428222256372033699/10000000000000000000.
* N=216..228, u indices 64..79,80..95,96..111,112..127:
  respectively 101,141,120,96 accepted, no failures at leaves.
  Overall worst 8825841503455503/100000000000000000000.
* N=212..216: 128+50+89+72+33=372 accepted leaves, no failures,
  min 5474700601766673/20000000000000000000.
* N=208..212: 128+71+179+122+48=548 accepted leaves, no failures,
  min 10555700082405449/100000000000000000000.

Total 1762 accepted leaves, worst >8/100000. The old coarser grid
fails in some cells near N=216, so adaptive splitting is material.
No assertion below N=208 or beyond these cells. No density bound
is needed for direct source LC: by the exact inversion in #318,
nonnegative signed curvature implies h(k)>=(h(k-1)+h(k+1))/2,
and AM-GM plus detilting gives source LC. No extra margin claim
or positive-core transfer is made.

Save the code below as arc.py. Execute:
    python arc.py 208 212 0 128
    python arc.py 212 216 0 128
    python arc.py 216 228 0 128
The runs recorded above were made in the listed batches. The two
first N=216..228 batches were already positive without adaptive
splitting; the adaptive algorithm makes the same decisions there.

## 6. Verification status

Stack on #307 head 45f286bac1e24e58e47402fb8acfb3ec8d91ac00
(Research 46560522392 success), reusing the unchanged #303
BBFM7GaussianCutoffTail blob 648f89703264634fef3ea6f6faf8c5fe4049cd7e
from a24bdd1ad650c7ec213d134c508593c6e30f6522 (Research 46559525894
success). Review those PRs separately. #322, #325, #327, #329
current inspected heads have failing Research checks; they are
mathematical candidates, not verified dependencies. Local Lean,
Lake, gh unavailable; direct Git DNS failed. Connector-equivalent
board and branch operations used; mandatory local check not run.
Draft pending pinned CI and independent review. Keep #314 and #1
open. No protected or existing source modified; no new axioms,
placeholders, native proof shortcuts, or terminal theorem.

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
 if K>=4096:return lo(r/(1-r)),hi(r/(1-r)),hi(r/(1-r)**2)
 l,h=powbox(r,K)
 ml=lo(r*(1-h)/(1-r));mh=hi(r*(1-l)/(1-r))
 e2=hi(r*((1+r)-((2*K+1)-(2*K-1)*r)*l)/(1-r)**2)
 return ml,mh,hi(max(0,e2-ml*ml))
def I(d,r,upper=True):
 assert d>0 and r>=0
 b=hi(F(887,1000)/sqrtlo(d)) if upper else lo(F(886,1000)/sqrthi(d))
 if r%2:b=(hi if upper else lo)(1/(2*d))
 for k in range(2+r%2,r+1,2):b=(hi if upper else lo)(b*(k-1)/(2*d))
 return b
@lru_cache(maxsize=100000)
def tail(d,a,r,upper):
 assert d>0 and a>=0 and r>=0
 if a==0:return I(d,r,upper)
 e=ex(d*a*a)[int(upper)]
 b=hi(min(I(d,0),e/(2*d*a))) if upper else lo(a*e/(1+2*d*a*a))
 if r%2:b=(hi if upper else lo)(e/(2*d))
 for k in range(2+r%2,r+1,2):b=(hi if upper else lo)((a**(k-1)*e+(k-1)*b)/(2*d))
 return b
def arc(d,a,b,r):
 assert 0<=a<=b
 return max(F(0),hi(tail(d,a,r,True)-tail(d,b,r,False)))
def tailexp(d,a,r):
 return hi(ex(d*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/d**(j+1) for j in range(r+1)))
@lru_cache(maxsize=512)
def rows(a,b,sharp):
 ans=[]
 for j in range(-12,7):
  tl,tu=a*F(2)**j,b*F(2)**j
  yl,yh=ex(tu)[0],ex(tl)[1]
  pl,ph=lo(yl/(1+yl)),hi(yh/(1+yh))
  p2l,p2h=lo(yl*yl/(1+yl*yl)),hi(yh*yh/(1+yh*yh))
  vl,vh=lo(pl*(1-pl)),hi(min(F(1,2),ph)*(1-min(F(1,2),ph)))
  v2l,v2h=lo(p2l*(1-p2l)),hi(min(F(1,2),p2h)*(1-min(F(1,2),p2h)))
  ac=hi(2*tu*min(ph-p2l,yh*(1-yl)/((1+yl)*(1+yl*yl)),tu/4));ac=max(F(0),ac)
  r=hi(1-2*vl);vh=min(F(1,4),vh);v2h=min(F(1,4),v2h)
  if sharp:
   c3=min(vh*(1-2*pl),vh*(1-2*vh));c32=min(v2h*(1-2*p2l),v2h*(1-2*v2h))
   # absolute fourth difference bounded by v*max(1-3v,3v)
   c=max(vl,min(vh,F(1,6)));c2=max(v2l,min(v2h,F(1,6)))
   c4=min(vh,max(c*(1-3*c),3*vh*vh));c42=min(v2h,max(c2*(1-3*c2),3*v2h*v2h))
  else:
   c3=vh*(1-2*vh);c32=v2h*(1-2*v2h);c4=vh;c42=v2h
  b3=hi(tu**2*max(2*c3,8*c32));b4=hi(tu**3*max(2*c4,16*c42))
  vd=hi(tu**2*max(0,4*v2h-2*vl))
  ans.append(dict(j=j,tl=tl,tu=tu,pl=pl,ph=ph,vl=vl,vh=vh,v2l=v2l,v2h=v2h,ac=ac,r=r,b3=b3,b4=b4,vd=vd))
 return ans
def damp(rs,N,B,omit):
 ans=F(0)
 for r in rs:
  j,t,u,v,v2=r['j'],r['tl'],r['tu'],r['vl'],r['v2l']
  if j< -3 or B*u>2:continue
  def snc(x):return 1-x*x/6+x**4/120-x**6/5040
  m=min(2*v*snc(B*u/2)**2,4*v2*snc(B*u)**2)
  ans+=lo(t*m*(1-u/N)/2)
 return ans-F(9*omit,32*N)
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
 e2=hi(var+mh*mh);d2=hi(var+max((ml-2*S)**2,(mh-2*S)**2));cross=hi(var+max((ml-S)**2,(mh-S)**2)-S*S)
 A2=hi(S*S+(cross+sqrthi(e2*d2))/2)
 return sqrthi(A2)+F(1,40)
def verify(a,b,N,U,S=F(4),cuts=4,step=8,B=F(1,4)):
 rs=rows(a,b,1)
 vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/N)) for r in rs if r['j']>=-3)
 vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
 assert vl>1 and vu<F(25,16)
 det=sum(lo(r['tl']*min(2*r['vl'],4*r['v2l'])*(1-r['tu']/N)) for r in rs if r['j']>=-3)
 amin=lo(det/vu);assert amin>0
 B3=sum(r['b3'] for r in rs)+F(1,10**6);B4=sum(r['b4'] for r in rs)+F(1,10**6)
 D=F(1,10**5)
 for r in rs:
  if r['vd']:
   cap=U/r['tl']
   if r['pl']>0:cap=min(cap,F(3,2)/r['pl'])
   D+=hi(r['vd']*cap)
 A=min(dominator(rs,U,cut,S,0) for cut in range(1,5))
 av=1+D/(vl*N);H=1/(av*sqrthi(av));T=A*A/(N*vl*amin**2*sqrtlo(amin))
 base=max(lo(ex(x/2)[0]*br) if br>=0 else lo(ex(x/2)[1]*br) for x in (F(0),F(1,32),F(1,16),F(1,8),F(1,4),F(1,2)) for br in [(1+x/2-x*x/2)*H-(3-x)/2*T])
 if base<=0:return F(-100),F(100)
 gaussian=F(1253,1000)*base
 err4=hi((A*B3/6+B4/24)/(vl*vl*N));err6=hi(B3**2/(72*vl**3*N))
 smin=sqrtlo(N*vl);smax=sqrthi(U*vu)
 def cost(r):
  whole=arc(lo(damp(rs,N,B,2)/vu),F(0),smax*B,r)
  split=sum(arc(lo(damp(rs,N,B*F(i+1,cuts),2)/vu),B*F(i,cuts)*smin,B*F(i+1,cuts)*smax,r) for i in range(cuts))
  return min(whole,split)
 real=hi(B4/(24*vl*vl*N))*cost(6)
 linear=hi(A*B3/(6*vl*vl*N));constant=hi(B3/(6*vl*sqrtlo(vl*N)))
 def phasecost():
  whole=min(linear*cost(6),constant*cost(5))
  split=F(0)
  for i in range(cuts):
   a,b=B*F(i,cuts)*smin,B*F(i+1,cuts)*smax;d=lo(damp(rs,N,B*F(i+1,cuts),2)/vu)
   split+=min(linear*arc(d,a,b,6),constant*arc(d,a,b,5))
  return min(whole,split)
 error=min(err4*cost(6),real+phasecost())+err6*cost(8)
 slabs=[B]+[F(i,step) for i in range(1,2*step+1) if F(i,step)>B]
 t2=sum(arc(lo(damp(rs,N,b,0)/vu),a*smin,b*smax,2) for a,b in zip(slabs,slabs[1:]))
 t2+=tailexp(sqrtlo(N)/25,2*smin,2)+2*tailexp(sqrtlo(N)/80,8*smin,2)
 ref=tail(amin/2,smin*B,2,True)+I(amin/2,4)/(12*N*vl)
 return lo(gaussian-error-t2-ref),(gaussian,error,t2,ref,A,vl,vu,amin)

def runadapt(start,end,ilo,ihi):
 count=passcount=fail=0;worst=None;bad=[];t0=time.time()
 def go(a,b,N,U,depth):
  nonlocal count,passcount,fail,worst
  l,ds=verify(a,b,N,U,F(4),4,8,F(1,4));count+=1
  if l>0:
   passcount+=1
   if worst is None or l<worst[0]:worst=(l,a,b,N,U)
   return
  if depth>=3:
   fail+=1;bad.append((a,b,N,U,l));return
  mid=(a+b)/2
  go(a,mid,N,U,depth+1);go(mid,b,N,U,depth+1)
 for i in range(ilo,ihi):
  for N in range(start,end,2):go(F(128+i,256),F(129+i,256),N,min(N+2,end),0)
  if i%8==0:print('progress',i,count,passcount,fail,float(worst[0]) if worst else None,round(time.time()-t0,2),flush=True)
 print('RESULT',count,passcount,fail,worst,'worstfloat',float(worst[0]) if worst else None,'bad',bad[:5],round(time.time()-t0,2),flush=True)
 return not fail
if __name__=='__main__':sys.exit(not runadapt(*map(int,sys.argv[1:])))
```
