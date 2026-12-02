# Exact continuous-box certificate for averaged dyadic damping

Companion to averaged-dyadic-damping-signed-phase.md.
This is a Python rational interval calculation, not a Lean proof.
Extract the code to /tmp/bbfm_avg_final.py and run the eight contiguous batches

    python /tmp/bbfm_avg_final.py 128 384 128 64 0 16
    python /tmp/bbfm_avg_final.py 128 384 128 64 16 32
    python /tmp/bbfm_avg_final.py 128 384 128 64 32 48
    python /tmp/bbfm_avg_final.py 128 384 128 64 48 64
    python /tmp/bbfm_avg_final.py 128 384 128 64 64 80
    python /tmp/bbfm_avg_final.py 128 384 128 64 80 96
    python /tmp/bbfm_avg_final.py 128 384 128 64 96 112
    python /tmp/bbfm_avg_final.py 128 384 128 64 112 128

These cover 128 closed u intervals and 83 closed N intervals,
10,624 continuous boxes. The pass criterion is the strict rational
lower d' > 1/100 and upper b' <= 3, a_min>=5/8, and all other
assertions. Decimals are used only for display. The computation
encloses exp using positive Taylor sums on [0,1] and repeated
outward-rounded squaring, and square roots by integer isqrt.
The rational verification of each box covers every interior
parameter, not only its endpoints or sampled m values. The
executed full-batch logs are recorded separately once complete.

```python
from fractions import Fraction as F
from math import comb,factorial,isqrt
from functools import lru_cache
import sys,time
Q=10**24

def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sqrtlo(x):
 x=F(x);return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def sqrthi(x):return sqrtlo(x)+F(1,Q)
@lru_cache(maxsize=100000)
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
 if K>=4096:
  m=r/(1-r);v=r/(1-r)**2
  return lo(m),hi(m),hi(v),hi(m*m+v)
 l,h=powbox(r,K)
 ml=lo(r*(1-h)/(1-r));mh=hi(r*(1-l)/(1-r))
 e2=hi(r*((1+r)-((2*K+1)-(2*K-1)*r)*l)/(1-r)**2)
 return ml,mh,hi(max(0,e2-ml*ml)),e2
@lru_cache(maxsize=100000)
def I(d,r):
 assert d>0 and r%2==0
 b=hi(F(887,1000)/sqrtlo(d))
 for j in range(1,r//2+1):b=hi(b*(2*j-1)/(2*d))
 return b
@lru_cache(maxsize=100000)
def tailgauss(d,a,r):
 assert d>0 and a>0
 return hi(ex(d*a*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1)))
@lru_cache(maxsize=100000)
def tailexp(d,a,r):
 return hi(ex(d*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/d**(j+1) for j in range(r+1)))

@lru_cache(maxsize=1024)
def rows(a,b):
 ans=[]
 for j in range(-12,7):
  tl,tu=a*F(2)**j,b*F(2)**j
  yl,yh=ex(tu)[0],ex(tl)[1]
  pl,ph=lo(yl/(1+yl)),hi(yh/(1+yh))
  p2l,p2h=lo(yl*yl/(1+yl*yl)),hi(yh*yh/(1+yh*yh))
  vl,vh=lo(pl*(1-pl)),hi(min(F(1,2),ph)*(1-min(F(1,2),ph)))
  v2l,v2h=lo(p2l*(1-p2l)),hi(min(F(1,2),p2h)*(1-min(F(1,2),p2h)))
  vh=min(F(1,4),vh);v2h=min(F(1,4),v2h)
  ac=hi(2*tu*min(ph-p2l,yh*(1-yl)/((1+yl)*(1+yl*yl)),tu/4))
  r=hi(1-2*vl)
  b3=hi(tu**2*max(2*vh*(1-2*pl),8*v2h*(1-2*p2l)))
  b4=hi(tu**3*max(2*vh,16*v2h))
  vd=hi(tu**2*max(0,4*v2h-2*vl))
  ans.append(dict(j=j,tl=tl,tu=tu,pl=pl,ph=ph,vl=vl,vh=vh,v2l=v2l,v2h=v2h,ac=ac,r=r,b3=b3,b4=b4,vd=vd))
 return ans

def lagmoments(rs,U):
 m1,m2=F(4),F(25);ret=[]
 for r in rs:
  cap=int(U/r['tl'])
  if r['r']>=1: e,e2=F(cap),F(cap**2)
  else: _,e,_,e2=geom(r['r'],cap)
  n1=min(F(cap),hi((m1+1)/2+e))
  n2=min(F(cap**2),hi((m2+2*m1+1)/4+(m1+1)*e+e2))
  if r['pl']>0:
   n1=min(n1,hi(F(3,2)/r['pl']));n2=min(n2,hi((F(9,4)/r['pl'])**2))
  ret.append((n1,sqrthi(n2)));m1,m2=n1,n2
 return ret

def dominator(rs,U,cut,shift):
 K=F(1,8)+F(1,10**8)
 selected=[r for r in rs if r['j']<=cut]
 for r in rs:
  if r['j']>cut:K+=hi(r['ac']*U/r['tl'])
 K+=sum(r['ac'] for r in selected)
 ml=mh=K;var=F(0)
 for i,r in enumerate(selected):
  c=sum(s['ac']*F(1,2)**j for j,s in enumerate(selected[i:]))
  # selected j<=4: p>0 and r<1 at every endpoint
  a,b,v,_=geom(r['r'],int(U/r['tl']))
  ml+=lo(c*a);mh+=hi(c*b);var+=hi(c*c*v)
 centered=var+max((ml-shift)**2,(mh-shift)**2)
 bound=centered+shift**2
 if mh<2*shift:
  C=F(1) if mh<=shift else shift**2/(mh*(2*shift-mh))
  bound=min(bound,shift**2+C*var)
 return sqrthi(bound)+F(1,40),sqrthi(centered)+F(1,40)

def envelope(rs,ms,N,vl,vu,B,omit):
 ref=det=loss1=loss2=F(0)
 for r,(m1,m2) in zip(rs,ms):
  t,u,v,v2=r['tl'],r['tu'],r['vl'],r['v2l']
  if r['j']< -3 or B*u>2:continue
  g0=2*v*(1-(B*u/2)**2/6)**2
  g1=4*v2*(1-(B*u)**2/6)**2
  ref+=lo(t*g0*(1-u/N)/2);det+=lo(t*min(g0,g1)*(1-u/N)/2)
  c=hi(u*u*max(0,g0-g1)/(2*N*vl))
  loss1+=hi(c*m1);loss2+=hi(c*m2)
 d0=lo((ref-F(omit,2*N))/vu);dm=lo((det-F(omit,2*N))/vu)
 assert d0>=dm>0
 gap=d0-dm
 if not gap:return d0,dm,F(0),F(0)
 e1=min(F(1),hi(loss1/gap));e2=min(e1,hi((loss2/gap)**2))
 return d0,dm,e1,e2

@lru_cache(maxsize=100000)
def truncI(d,r,A):
 assert r%2==0 and A>0 and d>0
 b=min(A,I(d,0));e=ex(d*A*A)[0]
 for j in range(1,r//2+1):
  b=hi(((2*j-1)*b-A**(2*j-1)*e)/(2*d))
  assert b>=0
 return min(b,I(d,r))
def integ(env,r,phase=False,A=None):
 d0,dm,e1,e2=env
 f=lambda d,r: I(d,r) if A is None else truncI(d,r,A)
 if phase:
  e=min(F(1),sqrthi(e2));return hi((1-e)*f(d0,r)+e*f(dm,r))
 return hi((1-e2)*f(d0,r)+e2*f(dm,r)+(e1-e2)*(d0-dm)*f(d0,r+2))

def tail(env,a,r):
 d0,dm,e1,e2=env
 # two valid upper envelopes, choose the smaller
 lin=hi((1-e1)*tailgauss(d0,a,r)+e1*tailgauss(dm,a,r))
 quad=hi((1-e2)*tailgauss(d0,a,r)+e2*tailgauss(dm,a,r)+(e1-e2)*(d0-dm)*tailgauss(d0,a,r+2))
 return min(lin,quad)

def verify(a,b,N,U):
 rs=rows(a,b);ms=lagmoments(rs,U)
 vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/N)) for r in rs if r['j']>=-3)
 vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
 assert vl>1 and vu<F(25,16)
 det=sum(lo(r['tl']*min(2*r['vl'],4*r['v2l'])*(1-r['tu']/N)) for r in rs if r['j']>=-3)-F(1,128*N)
 amin=lo(det/vu)
 assert amin>=F(5,8)
 B3=sum(r['b3'] for r in rs)+F(1,10**6)
 B4=sum(r['b4'] for r in rs)+F(1,10**6)
 D=F(1,10**5)+sum(hi(r['vd']*m[0]) for r,m in zip(rs,ms))
 ds=[dominator(rs,U,h,F(5)) for h in range(1,5)]
 A=min(x[0] for x in ds);Ap=min(x[1] for x in ds)
 base=1-F(3,2)*D/(vl*N)-F(11,4)*A*A/(vl*N)
 if base<=0:return (F(-100),F(100),A,Ap,amin,base,F(0),F(0),F(0),F(0))
 gaussian=lo(F(6,5)*base)
 s1=sqrtlo(N*vl)
 best=None
 for B in [F(1,4),F(5,16),F(3,8),F(1,2)]:
  env=envelope(rs,ms,N,vl,vu,B,4)
  envi=envelope(rs,ms,N,vl,vu,B,3)
  su=B*sqrthi(U*vu)
  error=hi(Ap*B3*integ(envi,6,True,su)/(6*vl**2*N)+B4*integ(env,6,False,su)/(24*vl**2*N)+B3**2*integ(env,8,False,su)/(72*vl**3*N))
  s0=B*s1
  outer=[B]+[x for x in [F(5,16),F(3,8),F(1,2),F(5,8),F(3,4),F(1),F(3,2),F(2)] if x>B]
  ts=[F(0),F(0)]
  for left,right in zip(outer,outer[1:]):
   e=envelope(rs,ms,N,vl,vu,right,2)
   for z,r in enumerate([0,2]):ts[z]+=tail(e,left*s1,r)
  for z,r in enumerate([0,2]):ts[z]+=tailexp(sqrtlo(N)/7,s1,r)+2*tailexp(sqrtlo(N)/33,8*s1,r)
  # Gaussian tail and multiplier have their own averaged envelope (no sine loss).
  eg=envelope(rs,ms,N,vl,vu,F(0),2)
  reference=tail(eg,s0,2)+integ(eg,4)/(12*N*vl)
  lower=lo(gaussian-error-ts[1]-reference)
  upper=hi(integ(env,0)+ts[0])
  z=(lower,upper,A,Ap,amin,gaussian,error,ts[1],reference,B)
  if best is None or (upper<=3 and lower>best[0]) or best[1]>3:best=z
 return best

def run(start=160,end=384,Ucells=128,ncells=32,ilo=0,ihi=None):
 Ns=[];cur=start
 while cur<end:
  nxt=min(end,cur+max(1,cur//ncells));Ns.append((cur,nxt));cur=nxt
 print('N boxes',len(Ns),'u boxes',Ucells,flush=True)
 worst=None;upper=F(0);count=0;ts=time.time()
 for i in range(ilo,Ucells if ihi is None else ihi):
  a=F(Ucells+i,2*Ucells);b=F(Ucells+i+1,2*Ucells)
  for N,U in Ns:
   z=verify(a,b,N,U);count+=1;upper=max(upper,z[1])
   if worst is None or z[0]<worst[0][0]:worst=(z,i,N,U)
   if z[0]<=F(1,100) or z[1]>3:
    print('FAIL',i,N,U,[float(x) for x in z],flush=True);return False
  if i%8==0:print('progress',i,count,'min',float(worst[0][0]),'upper',float(upper),'sec',time.time()-ts,flush=True)
 print('PASS',count,'worst',worst[1:],list(map(float,worst[0])),'upper',float(upper),'sec',time.time()-ts,flush=True)
 return True
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
