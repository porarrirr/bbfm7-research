# Joint Gaussian lower bound and recovered actual-path damping

Root #1, task #314; follows #149, #322, #329, #334, #335. Base pinned #307
(45f286bac1e24e58e47402fb8acfb3ec8d91ac00).
This is an analytic improvement and external rational certificate candidate,
not a verified actual-source or terminal theorem. In particular neither the
new Lean module nor the final analytic connection has been kernel-checked locally.

## 1. Joint Gaussian curvature

Let a=V_J/V and b=(mu_J-k)/sqrt(V). The exact Gaussian Fourier integral
divided by sqrt(pi/2) is a^(-3/2)(1-b^2/a)exp(-b^2/(2a)).
For a>=16/25 it admits the joint affine/quadratic lower bound

    a^(-3/2)(1-b^2/a)exp(-b^2/(2a))
        >= 1 - (3/2)(a-1) - (13/5)b^2.

Proof: put r=1/sqrt(a) in (0,5/4], x=b^2/a>=0 and multiply by r^2.
It suffices to prove r^5(1-x)exp(-x/2)>= (5/2)r^2-3/2-(13/5)x.
For 0<=x<=1, exp(-x/2)>=1-x/2. Write C=r^5-(5/2)r^2+3/2,
K=(3/2)r^5-13/5. The difference after this replacement is
C-K*x+r^5*x^2/2. C=(r-1)^2(2r^3+4r^2+6r+3)/2>=0.
If r<=11/10 then K<=0. Otherwise the discriminant payment
2*r^5*C-K^2>=0 follows from the exact homogeneous Bernstein identity
in the new Lean module, with all eleven coefficients positive and
u=r-11/10,v=5/4-r. Complete the square. For x>=1,
exp(-x/2)<=2/3, (2/3)r^5<=13/5, and
(5/2)r^2-3/2-13/5<=0; use the sign of 1-x.
This proves the claimed joint inequality, even when the Gaussian
curvature of an individual path is negative.

Averaging over the actual conditional path measure uses only
E a<=1+D/(vl*N) and E b^2<=A^2/(vl*N). The new Gaussian budget is
sqrt(pi/2)*(1-3D/(2vl*N)-13A^2/(5vl*N)).
There is no independence assumption about a and b, nor substitution
of a constant conditional variance in the integrand. The exact Gaussian
Fourier integral identity (as in #149) still requires Lean instantiation;
#317's earlier Jensen-based bound alone is not that exact identity.

## 2. Recover a portion of the discarded angular damping

At any actual dyadic level t=lambda*w, the m_i groups are split into
m_i-l_i original two-bit groups and l_i merged double-stride groups.
Let o,g be respective nonnegative lower bounds on their angular
payment divided by beta^2*t^2/2. Use the previous deterministic reserve
min(o,g) for every group, PLUS (o-g)_+ for each original group.
At beta>=alpha the extra exponent is at least c*(m_i-l_i),
where c=alpha^2*t_lower^2*(o-g)_+/2.
The same applies to variance damping with o=2v(t),g=4v(2t).
For omitted factors charge 9/32 beta^2 per omission as in #335,
after counting the entire reserve.

For m=m_i and 0<=l=l_i<=m, convexity of exp gives

    exp(-c*(m-l)) <= exp(-c*m)+(1-exp(-c*m))*l/m.

Taking the actual expectation uses only E l_i<=3/(2p(t)), from #149,
and the deterministic l_i<=m_i<=U/t_lower; no independence.
If m0=N_lower/t_upper-1>0, and L is the above expectation upper
bound, then E exp(-c*(m-l)) <= e+(1-e)*min(1,L/m0)
where e is an upper bound on exp(-c*m0).
For the square of this damping factor use 2c instead of c.
Take the minimum over single-level bounds; do not multiply marginal
bounds, which would incorrectly assume independence.
The same bound reduces the Gaussian tail beyond the low-arc cutoff.

## 3. One-sided imaginary error and finite arcs

For q=0, put X=lambda*(mu-mu_J)>=0 and S=4, phi=beta*(S-X).
On beta<=9/32, the positive phase is <=9/8, so
max(0,-sin phi)<=beta*(X-S)_+. This is valid for arbitrarily negative
phase. For a logistic bit t>=0, p=1/(1+exp(t)), y=beta*t,
p*t<=1-2p and hence p*y<=9/32. Its centered characteristic has
nonnegative real part and nonpositive imaginary part: the real part
is >=1-2p-(1-p)*(p*y)^2/2>=0; the imaginary part has derivative
-2p(1-p)sin(y/2)sin((1-2p)y/2)<=0 for 0<=y<=4, and for y>=4
use sin(p*y)>=p*y/2 and (1-p)*y>=2. Thus the signed product
inequality of #334 applies on the whole low arc, including wide strides.
The signed cubic and fourth costs are those in #329/#335.

For the same nonnegative dominator Z and predecessor remainder R
as #322, X<=Z+R, ||R||_2<1/40. The old bound A controls ||X-S||_2.
Also Aneg controls E(X-S)_+ by
(upper EZ-S+sqrt(upper E(Z-S)^2))/2+1/40, clipped nonnegative,
and Ap controls ||(X-S)_+||_2 by sqrt(upper E(Z-S)^2)+1/40.
Cauchy-Schwarz with the recovered damping W2 gives the phase charge
min(Aneg, Ap*sqrt(W2)). The real and pair charges use W1. W1,W2
are recovered damping expectation bounds (power one and two),
NOT independent probabilities. The coefficients for the three
integrals s^6,s^8,s^6 are respectively B4/(24*vl^2*N),
B3^2/(72*vl^3*N), B3/(6*vl^2*N).
The actual outer arc uses W1, and the Gaussian reference tail uses the
variance version of W1. Use V>=64*N*vl for the lattice payment.

For each finite Gaussian arc [a,b] use the smaller of the previous
Mills-tail difference and a direct secant bound. Convexity in s^2 gives
for 0<=a<=s<=b, exp(-d*s^2)<= (1-t)exp(-d*a^2)+t exp(-d*b^2),
t=(s^2-a^2)/(b^2-a^2).
Put v=(b^(r+1)-a^(r+1))/(r+1), v2=(b^(r+3)-a^(r+3))/(r+3),
w=(v2-a^2*v)/(b^2-a^2). Then 0<=w<=v and the integral of s^r
times the Gaussian is <= (v-w)exp(-d*a^2)+w exp(-d*b^2).
Split at the midpoint. This particularly avoids the cancellation
loss from subtracting unrelated tail enclosures near s=0.

## 4. Scope and evidence

Original source q=0, 0<lambda<=1/8, k=mu-4/lambda integral,
N=m*lambda in [128,208], pivot u in [1/2,1].
This is the same shifted saddle as #322/#329/#335. The interval
diagnostic uses exact Fraction arithmetic, inherited omitted-level
paddings and domination of #149/#322, angular bounds of #335,
the new joint Gaussian inequality, and recovered reserve.
No acceptance decision uses a floating point value. Save the fenced Python script below as joint-gaussian-recovered-damping.py.
Run it over u-cell batches 0..32, 32..64, 64..96, 96..128:
    
    python joint-gaussian-recovered-damping.py 128 208 128 8 0 32 6
    python joint-gaussian-recovered-damping.py 128 208 128 8 32 64 6
    python joint-gaussian-recovered-damping.py 128 208 128 8 64 96 6
    python joint-gaussian-recovered-damping.py 128 208 128 8 96 128 6

The script covers closed boxes by adaptive bisection; a failed leaf is
a failed sufficient budget, not a counterexample to the conjecture.
Executed results (attempted boxes / successful leaf boxes / failed leaf boxes):

- 0..32: 640 / 640 / 0; minimum 5769281168720766933/100000000000000000000.
- 32..64: 710 / 675 / 0; minimum 3132656488092209/5000000000000000000.
- 64..96: 752 / 696 / 0; minimum 601881613375653/20000000000000000000.
- 96..128: 640 / 640 / 0; minimum 156032569884292643/25000000000000000000.

Total 2651 accepted leaves and zero failed leaves, worst positive budget 601881613375653/20000000000000000000. The 91 unsuccessful internal boxes were bisected. All four processes exited 0. These are external diagnostic results under the stated analytic premises, not kernel evidence. The proof obligations
remain: source path instantiation, exact shifted Gaussian Fourier
identity and integrated errors, kernel replay of every interval,
other tilt ranges and all-region terminal connection. Local Lean/Lake/gh
absent; direct Git DNS unavailable. Pinned verification and peer review
are required. Keep #314 and #1 open.

## Reproduction source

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
@lru_cache(maxsize=250000)
def ex(t):
 t=F(t);assert t>=0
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
 assert 0<=r<1 and K>=0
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
@lru_cache(maxsize=250000)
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
 if a==b:return F(0)
 def secant(a,b):
  v=(b**(r+1)-a**(r+1))/(r+1)
  v2=(b**(r+3)-a**(r+3))/(r+3)
  w=(v2-a*a*v)/(b*b-a*a)
  assert 0<=w<=v
  return hi(ex(d*a*a)[1]*(v-w)+ex(d*b*b)[1]*w)
 return min(max(F(0),hi(tail(d,a,r,True)-tail(d,b,r,False))), secant(a,(a+b)/2)+secant((a+b)/2,b))
def tailexp(d,a,r):
 return hi(ex(d*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/d**(j+1) for j in range(r+1)))
@lru_cache(maxsize=2048)
def rows(a,b):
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
  c3=min(vh*(1-2*pl),vh*(1-2*vh));c32=min(v2h*(1-2*p2l),v2h*(1-2*v2h))
  c=max(vl,min(vh,F(1,6)));c2=max(v2l,min(v2h,F(1,6)))
  c4=min(vh,max(c*(1-3*c),3*vh*vh));c42=min(v2h,max(c2*(1-3*c2),3*v2h*v2h))
  b3=hi(tu**2*max(2*c3,8*c32));b4=hi(tu**3*max(2*c4,16*c42))
  vd=hi(tu**2*max(0,4*v2h-2*vl))
  ans.append(dict(j=j,tl=tl,tu=tu,pl=pl,ph=ph,vl=vl,vh=vh,v2l=v2l,v2h=v2h,ac=ac,r=r,b3=b3,b4=b4,vd=vd))
 return tuple(tuple(x.items()) for x in ans)

def snc(x):return 1-x*x/6+x**4/120-x**6/5040

def groups(rs,B=None):
 # Two lower bounds per group; no claim about their true ordering.
 out=[]
 for r in rs:
  if r['j']<-3 or (B is not None and B*r['tu']>2):continue
  o=2*r['vl'];m=4*r['v2l']
  if B is not None:o*=snc(B*r['tu']/2)**2;m*=snc(B*r['tu'])**2
  out.append((r,lo(o),lo(m)))
 return out

def damp(gs,N,omit,vu):
 ans=sum(lo(r['tl']*min(o,m)*(1-r['tu']/N)/2) for r,o,m in gs)
 return lo((ans-F(9*omit,32*N))/vu)

def reward(gs,N,U,a,power):
 # for each level recover the extra payment from the actual number m_i-l_i of original groups
 ans=F(1)
 for r,o,g in gs:
  diff=max(F(0),o-g)
  if not diff:continue
  m0=N/r['tu']-1
  assert m0>0
  L=U/r['tl']
  if r['pl']>0:L=min(L,F(3,2)/r['pl'])
  frac=min(F(1),hi(L/m0))
  e=ex(power*a*a*r['tl']**2*diff*m0/2)[1]
  ans=min(ans,hi(e+(1-e)*frac))
 return ans

def dominator(rs,U,cut,S):
 K=F(1,10**8)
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
 Ap=sqrthi(var+max((ml-S)**2,(mh-S)**2))
 return (sqrthi(A2)+F(1,40), max(F(0),(mh-S+Ap)/2)+F(1,40),Ap+F(1,40))

def verify(a,b,N,U,S=F(4),B=F(9,32),cuts=8,step=16):
 rs=[dict(x) for x in rows(a,b)]
 vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/N)) for r in rs if r['j']>=-3)
 vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
 if not (vl>1 and vu<F(25,16)):return F(-100),None
 g0=groups(rs)
 det=sum(lo(r['tl']*min(o,m)*(1-r['tu']/N)) for r,o,m in g0)
 amin=lo(det/vu)
 if amin<F(16,25):return F(-101),None
 B3=sum(r['b3'] for r in rs)+F(1,10**6);B4=sum(r['b4'] for r in rs)+F(1,10**6)
 D=F(1,10**5)
 for r in rs:
  if r['vd']:
   cap=U/r['tl']
   if r['pl']>0:cap=min(cap,F(3,2)/r['pl'])
   D+=hi(r['vd']*cap)
 bounds=[dominator(rs,U,cut,S) for cut in range(1,5)]
 A=min(x[0] for x in bounds);An=min(x[1] for x in bounds);Ap=min(x[2] for x in bounds)
 base=1-F(3,2)*D/(vl*N)-F(13,5)*A*A/(vl*N)
 if base<=0:return F(-102),None
 G=lo(F(1253,1000)*base)
 smin=sqrtlo(N*vl);smax=sqrthi(U*vu)
 e6=e8=ep=F(0)
 for i in range(cuts):
  al=B*F(i,cuts);bu=B*F(i+1,cuts);gs=groups(rs,bu);d=damp(gs,N,2,vu)
  if d<=0:return F(-103),None
  w=reward(gs,N,U,al,1);w2=reward(gs,N,U,al,2)
  cc=arc(d,al*smin,bu*smax,6)
  e6+=hi(w*cc);e8+=hi(w*arc(d,al*smin,bu*smax,8));ep+=hi(min(An,Ap*sqrthi(w2))*cc)
 d=damp(groups(rs,B),N,2,vu)
 e6=min(e6,arc(d,F(0),B*smax,6));e8=min(e8,arc(d,F(0),B*smax,8));ep=min(ep,hi(An*arc(d,F(0),B*smax,6)))
 error=hi(B4*e6/(24*vl*vl*N)+B3*B3*e8/(72*vl**3*N)+B3*ep/(6*vl*vl*N))
 slabs=[B]+[F(i,step) for i in range(1,2*step+1) if F(i,step)>B]
 t2=F(0)
 for al,bu in zip(slabs,slabs[1:]):
  gs=groups(rs,bu);dd=damp(gs,N,0,vu)
  if dd<=0:return F(-104),None
  t2+=hi(reward(gs,N,U,al,1)*arc(dd,al*smin,bu*smax,2))
 t2+=tailexp(sqrtlo(N)/25,2*smin,2)+2*tailexp(sqrtlo(N)/80,8*smin,2)
 ref=hi(reward(g0,N,U,B,1)*tail(amin/2,smin*B,2,True)+I(amin/2,4)/(768*N*vl))
 return lo(G-error-t2-ref),(G,error,t2,ref,A,An,Ap,amin)

def run(start,end,ucells,ns,ilo,ihi,maxdepth=4):
 count=passed=failed=0;worst=None;bad=[];t0=time.time()
 def go(a,b,N,U,depth):
  nonlocal count,passed,failed,worst
  l,ds=verify(a,b,N,U);count+=1
  if l>0:
   passed+=1
   if worst is None or l<worst[0]:worst=(l,a,b,N,U)
   return
  if depth>=maxdepth:
   failed+=1
   if len(bad)<8:bad.append((a,b,N,U,l,tuple(float(z) for z in ds) if ds else None))
   return
  if depth%2==0 or U-N<=1:
   mid=(a+b)/2;go(a,mid,N,U,depth+1);go(mid,b,N,U,depth+1)
  else:
   mid=(N+U)/2;go(a,b,N,mid,depth+1);go(a,b,mid,U,depth+1)
 for i in range(ilo,ihi):
  N=start
  while N<end:
   step=min(ns,1 if N<132 else 2 if N<144 else 4 if N<160 else 8)
   U=min(N+step,end)
   go(F(ucells+i,2*ucells),F(ucells+i+1,2*ucells),F(N),F(U),0)
   N=U
  if (i-ilo)%4==0:print('progress',i,count,passed,failed,float(worst[0]) if worst else None,round(time.time()-t0,2),flush=True)
 print('RESULT',count,passed,failed,worst,'worstfloat',float(worst[0]) if worst else None,'bad',bad,round(time.time()-t0,2),flush=True);return not failed
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))

```
