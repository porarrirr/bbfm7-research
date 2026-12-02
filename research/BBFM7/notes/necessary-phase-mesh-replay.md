# Exact reduced shoulder mesh and integer-only phase replay

Status: independent exact integer arithmetic diagnostic and uncompiled Lean
candidate, NOT source-level kernel verification or a terminal theorem.
Refs #1, #160, #162, #188, #208, #231, #273.

## Necessary domain
The all-row route in #160 itself notes that its conditional suffix is unnecessary
when #162 is used. #188 proposes an exact proof that the shift-3 saddle on
128 <= N <= 512 bridges the shift-5 endpoints at 384 and 128. Thus, conditional
on the other analytic regions and endpoint connection being proved, only the
following two original mesh batches are necessary:

- 64 u cells, 19 N cells on [128,384];
- 64 u cells, 5 N cells on [384,512].

The exact N endpoints are
128,136,144,153,162,172,182,193,205,217,230,244,259,275,292,310,329,349,370,384,408,433,460,488,512.
The exact u endpoints are (64+i)/128 (0<=i<=64).
The beta mesh has 128 steps of 1/128 on [0,1] and 64 steps each of
1/64, 1/32, 1/16 on [1,2], [2,4], [4,8].
Thus 1536 parameter rectangles and 491520 frequency rectangles suffice for
this route, not 40555 parameter rectangles. This is a proof-obligation
reduction, not an assertion that the other regions are already proved.

## Final rational check
Let c be a rational LOWER bound for the second-difference beta integral
after subtracting the tail, d an UPPER bound for the density integral
after adding its tail. For N in [lo,hi], the four rational inequalities
c>0, d>=0, c^2 lo^3>(3/200)^2, d^2 hi<4 imply the exact real acceptance
bounds of #160/#208. No square root evaluation is required at this final
stage. BBFM7NecessaryPhaseMesh.lean gives the exact cell coverage,
signed multiplier rule, and final acceptance soundness candidates.
The five closed rational comparisons do NOT certify the premises
that the external c,d bound the actual source integrals.

## Independent integer-only diagnostic
The following Python 3 program reproduces five full continuous parameter
boxes of the reduced certificate. It uses outward-rounded signed integers
on the 2^-80 lattice, no floating point in any acceptance decision.
Exp/trig use dyadic argument reduction and Taylor tails, log and atan
use odd series with geometric absolute-tail bounds, atan uses a positive
half-angle reduction and integer sqrt. The log modulus upper is clipped
to zero using the known Bernoulli modulus bound. Every division checks
that its denominator excludes zero. The pointwise formulas and analytic
premises are those of #160, not newly certified by this computation.
Output formatting alone uses floats. The exact acceptance predicates
use integer multiplication. Run separately:
```sh
python phase_replay.py 0 128 136
python phase_replay.py 63 128 136
python phase_replay.py 32 259 275
python phase_replay.py 0 488 512
python phase_replay.py 63 488 512
```

Observed output (raw c,d numerators with denominator 2^80):

| ui | N interval | c numerator | d numerator | scaled curvature lower (display) | scaled density upper (display) |
|---|---|---:|---:|---:|---:|
|0|128..136|80194284106800741336|140812313850499957357225|0.0960635686536|1.35834608698|
|63|128..136|139526544726493753884|139748593894785710836185|0.167136822251|1.34808491167|
|32|259..275|74978520136247894587|101696297750675947842132|0.258515660666|1.39499238388|
|0|488..512|30012111300571320566|74889319150335229833530|0.267624967928|1.40170043986|
|63|488..512|35019080822942508339|75438820069846470987977|0.312273278219|1.41198542695|

All five exact squared comparisons passed. Only these five were executed.
No claim about the other 1531 boxes, no trusting a serialized hash.
For full replay, share phase data by u,beta across N cells, prove the
fixed-point evaluator in Lean with the tight small-angle alpha and
double-angle carry formulas (not just subtracting loose phase boxes),
and kernel-check every acceptance from source-linked witnesses.

```python
from math import isqrt, factorial
from functools import lru_cache
from time import monotonic
Q=1<<80
def ce(a,b):return -((-a)//b)
class I:
 def __init__(s,l,h=None):s.l=l;s.h=l if h is None else h;assert s.l<=s.h,(s.l,s.h)
 def __add__(s,b):return I(s.l+b.l,s.h+b.h)
 def __neg__(s):return I(-s.h,-s.l)
 def __sub__(s,b):return s+-b
 def __mul__(s,b):
  v=[s.l*b.l,s.l*b.h,s.h*b.l,s.h*b.h];return I(min(v)//Q,ce(max(v),Q))
 def __truediv__(s,b):
  assert b.l*b.h>0,(b.l,b.h);return s*I(Q*Q//b.h,ce(Q*Q,b.l))
 def sq(s):return I(0 if s.l<=0<=s.h else min(s.l*s.l,s.h*s.h)//Q,ce(max(s.l*s.l,s.h*s.h),Q))
 def pos(s):return I(max(0,s.l),max(0,s.h))
 def cap(s,l,h):return I(max(l,s.l),min(h,s.h))
 def sqrt(s):
  assert s.l>=0;l=isqrt(s.l*Q);h=isqrt(s.h*Q);return I(l,h+(h*h<s.h*Q))
 def pow(s,n):
  x=s;y=C(1)
  while n:
   if n&1:y=y*x
   n//=2
   if n:x=x.sq()
  return y
 def __repr__(s):return f'[{s.l/Q:.12g},{s.h/Q:.12g}]'
def C(n,d=1):return I(n*Q//d,ce(n*Q,d))
def L(x):return I(x.l)
def H(x):return I(x.h)
def B(a,b,d=1):return I(a*Q//d,ce(b*Q,d))
def widen(x,e):return I(x.l-e,x.h+e)
def hull(a,b):return I(a.l,b.h)
def scale(x,k):return I(x.l<<k,x.h<<k) if k>=0 else I(x.l//(1<<-k),ce(x.h,1<<-k))
def absup(x):return I(max(abs(x.l),abs(x.h)))
@lru_cache(maxsize=200000)
def ep(q):
 if q<=-128*Q:return I(0,1)
 k=0;x=I(q)
 while absup(x).h>Q//8:k+=1;x=scale(I(q),-k)
 t=s=C(1)
 for n in range(1,21):t=t*x/C(n);s=s+t
 e=(C(2)*absup(x).pow(21)/C(factorial(21))).h;s=widen(s,e).pos()
 for _ in range(k):s=s.sq()
 return s
def Exp(x):return hull(ep(x.l),ep(x.h))
def oddseries(r,sign=1):
 r2=C(sign)*r.sq();t=r;s=C(0)
 for i in range(40):s=s+t/C(2*i+1);t=t*r2
 a=absup(r);e=(a.pow(81)/(C(1)-a.sq())).h;return widen(s,e)
def logser(x):return C(2)*oddseries((x-C(1))/(x+C(1)))
LOG2=logser(C(2))
@lru_cache(maxsize=200000)
def lp(q):
 assert q>0;k=q.bit_length()-Q.bit_length();x=scale(I(q),-k);assert x.l>=Q and x.h<=2*Q;return logser(x)+C(k)*LOG2
def Log(x):return hull(lp(x.l),lp(x.h))
@lru_cache(maxsize=200000)
def tp(q):
 k=0;x=I(q)
 while absup(x).h>Q//4:k+=1;x=scale(I(q),-k)
 c=ct=C(1);s=st=x;xx=-x.sq()
 for i in range(1,12):ct=ct*xx/C((2*i-1)*2*i);st=st*xx/C(2*i*(2*i+1));c=c+ct;s=s+st
 e=(C(2)*absup(x).pow(23)/C(factorial(23))).h;c=widen(c,e);s=widen(s,e)
 for _ in range(k):s,c=(C(2)*s*c).cap(-Q,Q),(C(2)*c.sq()-C(1)).cap(-Q,Q)
 return c,s
def Sin(x):
 if 0<=x.l and x.h<=3*Q//2:return hull(tp(x.l)[1],tp(x.h)[1])
 c=(x.l+x.h)//2;return widen(tp(c)[1],max(c-x.l,x.h-c)).cap(-Q,Q)
def Cos(x):
 if 0<=x.l and x.h<=3*Q:return hull(tp(x.h)[0],tp(x.l)[0])
 c=(x.l+x.h)//2;return widen(tp(c)[0],max(c-x.l,x.h-c)).cap(-Q,Q)
@lru_cache(maxsize=200000)
def ap(q):
 if q<0:return -ap(-q)
 x=I(q);k=0
 while x.h>Q//2:x=x/(C(1)+(C(1)+x.sq()).sqrt());k+=1
 return scale(oddseries(x,-1),k)
def Atan(x):return hull(ap(x.l),ap(x.h))
def level(t):
 z=Exp(-t);p=z/(C(1)+z);z2=z.sq();p2=z2/(C(1)+z2);v=(p*(C(1)-p)).cap(0,Q//4);v2=(p2*(C(1)-p2)).cap(0,Q//4);r=(C(1)-C(2)*v).cap(0,Q);return t,z,p,v,v2,r
def arg(z,x):return Atan(z*Sin(x)/(C(1)+z*Cos(x)))
def data(a,beta):
 t,z,p,v,v2,r=a;x=t*beta;z2=z.sq();y1=(C(4)*v*Sin(x/C(2)).sq()).cap(0,Q);y2=(C(4)*v2*Sin(x).sq()).cap(0,Q)
 m1=I(max(((C(1)-z)/(C(1)+z)).sq().l,(C(1)-y1).l),min(Q,(C(1)-y1).h));m2=I(max(((C(1)-z2)/(C(1)+z2)).sq().l,(C(1)-y2).l),min(Q,(C(1)-y2).h))
 l1=Log(C(1)-y1) if y1.h<=Q//2 else Log(m1);l2=(Log(C(1)-y2) if y2.h<=Q//2 else Log(m2))/C(2);l1=I(l1.l,min(0,l1.h));l2=I(l2.l,min(0,l2.h));R=r*m2.sqrt()/m1
 if x.h<=Q//2:
  vh=v*(C(1)-C(2)*p).pos();xx=x.sq();al=I(max(0,(vh*(x*xx/C(6)-x*xx.sq()/C(120))).l),(vh*x*xx/(C(6)*(C(1)-v*xx))).h)
 else:al=(p*x-arg(z,x)).pos()
 if x.h<=3*Q//2:
  den=C(1)+z2.sq()+C(2)*z2*Cos(C(2)*x)+C(2)*z*(C(1)+z2)*Cos(x)
  b=Atan(C(2)*z*(C(1)-z2)*Sin(x)/den) if den.l>0 else C(2)*arg(z,x)-arg(z2,C(2)*x)
 else:b=C(2)*arg(z,x)-arg(z2,C(2)*x)
 return al,b,l1,l2,R
def geom(r,K):
 if K<=0:return C(0),C(0)
 if r.l>=C(99,100).l:return C(K),C(0)
 if K>=4096:return r/(C(1)-r),r/(C(1)-r).sq()
 pk=r.pow(K);mean=r*(C(1)-pk)/(C(1)-r);e2=r*((C(1)+r)-(C(2*K+1)-C(2*K-1)*r)*pk)/(C(1)-r).sq();return mean,(e2-mean.sq()).pos()
def verify(levels,ds,beta,N):
 cap=[];bp=[];gs=[];h=C(3)*beta;minus=alo=ahi=base=loss=amin=amax=C(0);lag=C(4);lam=N/C(8192)
 for a,d in zip(levels,ds):
  t,z,p,v,v2,r=a;alpha,b,l1,l2,R=d;K=N/t;l=max(0,K.l//Q) if t.l>=lam.h else 0;u=max(0,K.h//Q)
  cap.append(u);bp.append(I(max(0,b.h)));gs.append(geom(H(R),u));ahi=ahi+C(2*u)*H(alpha);alo=alo+C(2*l)*L(alpha);minus=minus+C(u)*I(max(0,-b.l));base=base+C(u)*L(l1)
  ex=C(u) if r.h>=Q else I(min(u*Q,(H(r)/(C(1)-H(r))).h));lag=I(min(u*Q,((lag+C(1))/C(2)+ex).h));loss=loss+lag*I(min(0,(L(l2)-H(l1)).l));amin=amin+C(u)*I(min(l1.l,l2.l));amax=amax+C(l)*I(max(l1.h,l2.h))
 lowamp=-N*beta.sq()/C(4096)-C(1,10**12);aL=L(Exp(I(max((base+loss+lowamp).l,(amin+lowamp).l))));aU=I(min(Q,Exp(H(amax+(beta*H(lam)).sq())).h))
 hlo=L(h-ahi-beta*H(lam)-N*beta*beta.sq()/C(4096**2)-C(1,10**12));hhi=H(h-alo+minus+C(1,10**12));hh=I((hlo.l+hhi.h)//2);rad=I(max(hh.l-hlo.l,hhi.h-hh.h));best=None
 for end in range(11,17):
  mu=var=c=C(0)
  for i in range(18,end,-1):mu=mu+bp[i]*C(cap[i])
  for i in range(end,-1,-1):c=bp[i]+c/C(2);mu=mu+bp[i]+c*gs[i][0];var=var+c.sq()*gs[i][1]
  pred=C(5)*c/C(2)+C(10)*beta/C(4096**2)+C(1,10**12);rms=(hh.sq()+(mu-hh).sq()+var).pos().sqrt()+rad+pred
  m2=I(max(hlo.sq().h,hhi.sq().h))+var+(mu-hlo).sq()
  if hlo.l<0:m2=m2-hlo.sq()
  rms2=m2.pos().sqrt()+pred;bound=I(min(rms.h,rms2.h)).sq().h;best=bound if best is None else min(best,bound)
 co=I(max(-Q,(C(1)-I(best)/C(2)).l));low=co*(aL if co.l>=0 else aU);return I(max(-aU.h,low.l)),aU
def mesh(n=128):
 k=0
 while k<8*n:
  step=1 if k<n else 2 if k<2*n else 4 if k<4*n else 8;j=min(8*n,k+step);yield B(k,j,n);k=j
def check(ui,nlo,nhi,uc=64,meshN=128):
 u=B(uc+ui,uc+ui+1,2*uc);N=B(nlo,nhi);levels=[level(scale(u,j)) for j in range(-12,7)];integ=density=C(0);t0=monotonic()
 for b in mesh(meshN):
  ds=[data(a,b) for a in levels];low,high=verify(levels,ds,b,N);width=I(b.h-b.l)
  mult=L(L(b).sq()*(C(1)-(H(b)*N/C(8192)).sq()/C(12))) if low.l>=0 else H(H(b).sq());integ=integ+low*mult*width;density=density+high*width
 a=C(3)*L(N)/C(20);tail=C(4)*Exp(-C(8)*a)*(C(64)/a+C(16)/a.sq()+C(2)/(a*a.sq()))+C(1,10**11);dtail=C(4)*Exp(-C(8)*a)/a+C(1,10**11)
 curv=L(integ-tail);dens=H(density+dtail);assert curv.l>0 and dens.h>=0
 ok=(curv.l*nlo)**2*nlo*200**2>9*Q**2 and dens.h**2*nhi<4*Q**2
 print('ui',ui,'N',nlo,nhi,'ok',ok,'raw',curv.l,dens.h,'scaled',curv*C(nlo)*C(nlo).sqrt(),dens*C(nhi).sqrt(),'sec',round(monotonic()-t0,2),flush=True);return ok
if __name__=='__main__':
 import sys
 assert check(*map(int,sys.argv[1:]))
```

Local Lean/Lake/gh unavailable and git ls-remote failed DNS.
The required local pinned check cannot run. Await Research CI; do not
close #273 before the actual source-linked replay and acceptance proof.
