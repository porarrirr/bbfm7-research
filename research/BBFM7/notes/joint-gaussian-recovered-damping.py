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
