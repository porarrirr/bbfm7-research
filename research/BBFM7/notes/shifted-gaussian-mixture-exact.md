# Exact shifted Gaussian mixture interval certificate

Companion to shifted-gaussian-mixture-saddle.md. Run the fenced Python 3
code (standard library only) as four contiguous batches:

    python /tmp/bbfm_shift_exact.py 384 8192 128 16 0 32
    python /tmp/bbfm_shift_exact.py 384 8192 128 16 32 64
    python /tmp/bbfm_shift_exact.py 384 8192 128 16 64 96
    python /tmp/bbfm_shift_exact.py 384 8192 128 16 96 128

Executed all four batches. Each returned PASS 1632, so 6528 full
continuous parameter boxes passed. The printed worst lower budgets
were 0.2074602431665707, 0.20839045649117263,
0.19132280648536762 and 0.15854991427290394;
the maximum upper budget was 1.606497200458365.
All pass/fail decisions use rational comparisons, not these printed
decimals. A separate exploratory N=336 test failed the same lower
budget on some boxes; this is a failure of the sufficient numerical
bound, not a counterexample to the conjecture.

```python
from fractions import Fraction as F
from math import factorial, isqrt, comb
import sys,time
from functools import lru_cache
Q=10**24

def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sqrtlo(x):
 x=F(x);return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def sqrthi(x):return sqrtlo(x)+F(1,Q)
@lru_cache(maxsize=50000)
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

@lru_cache(maxsize=50000)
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

@lru_cache(maxsize=256)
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

def dominator(rs,U,cut,shift):
 # q p(lambda)*lambda <=1/8, high omitted tail <1e-8
 K=F(1,8)+F(1,10**8)
 selected=[r for r in rs if r['j']<=cut]
 for r in rs:
  if r['j']>cut:K+=hi(r['ac']*U/r['tl'])
 K+=sum(r['ac'] for r in selected) # 1 per lag, from summed floor terms
 ml=mh=K;var=F(0)
 for i,r in enumerate(selected):
  c=sum(s['ac']*F(1,2)**j for j,s in enumerate(selected[i:]))
  a,b,v=geom(r['r'],int(U/r['tl']))
  ml+=lo(c*a);mh+=hi(c*b);var+=hi(c*c*v)
 # upper sqrt of mean-square shift. extra contribution from low initial lag <1/40
 A=sqrthi(var+max((ml-shift)**2,(mh-shift)**2)+shift**2)+F(1,40)
 return A

def verify(a,b,N,U):
 rs=rows(a,b)
 vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/N)) for r in rs if r['j']>=-3)
 vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
 assert vl>1 and vu<F(25,16)
 det=sum(lo(r['tl']*min(2*r['vl'],4*r['v2l'])*(1-r['tu']/N)) for r in rs if r['j']>=-3)-F(1,128*N)
 amin=lo(det/vu)
 d=lo(damp(rs,N,F(1,4),4)/vu)
 d1=lo(damp(rs,N,F(1),2)/vu)
 d2=lo(damp(rs,N,F(2),2)/vu)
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
 A=min(dominator(rs,U,cut,F(5)) for cut in range(1,5))
 # E[V_j/V] <= 1 + D/(vl*N)
 av=1+D/(vl*N)
 base=1/(av*sqrthi(av))-F(3,2)*A*A/(N*vl*amin**2*sqrtlo(amin))
 assert base>0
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
 return lower,upper,A,amin,d,vl,vu,gaussian,error,tails[1],reference

def run(start=384,end=8192,Ucells=128,ncells=16,ilo=0,ihi=None):
 Ns=[];cur=start
 while cur<end:
  step=max(1,cur//ncells); nxt=min(end,cur+step);Ns.append((cur,nxt));cur=nxt
 print('N boxes',len(Ns),'u boxes',Ucells,flush=True)
 worst=None;maxupper=0;minimums=[F(1000)]*4;maxA=0;t0=time.time();count=0
 for i in range(ilo,Ucells if ihi is None else ihi):
  a=F(Ucells+i,2*Ucells);b=F(Ucells+i+1,2*Ucells)
  for N,U in Ns:
   z=verify(a,b,N,U)
   if worst is None or z[0]<worst[0][0]:worst=(z,i,N,U)
   maxupper=max(maxupper,z[1]);maxA=max(maxA,z[2]);count+=1
   for h,j in enumerate([3,4,5,6]):minimums[h]=min(minimums[h],z[j])
   if z[0]<=F(1,10) or z[1]>3:
    print('FAIL',i,N,U,[float(x) for x in z],flush=True);return False
  if i%8==0:print('progress',i,'min',float(worst[0][0]),'upper',float(maxupper),'sec',round(time.time()-t0,1),flush=True)
 print('PASS',count,'worst',worst[1:],list(map(float,worst[0])),'upper',float(maxupper),'min vals',list(map(float,minimums)),'maxA',float(maxA),'sec',time.time()-t0,flush=True)
 return True
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))
```
