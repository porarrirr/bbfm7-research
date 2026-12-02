# Reproduce the signed-reference polar scalar diagnostic

The following standalone Python 3 code replays the selected 115 closed intervals, without parameter search or floating point. Copy the fenced code to a temporary Python file. This is external exact-rational evidence only; it does not implement Lean soundness. Expected output: `115 1263150111535398489/100000000000000000000`.

```python
from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
M=2048;Q=10**20;G=10**48;pad=F(1,10**12)
def dn(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def up(x):return -dn(-x)
def sl(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
@lru_cache(None)
def ex(x):
 assert x>=0
 p=up(1/(1+x/2**32))
 for _ in range(32):p=up(p*p)
 return p
@lru_cache(None)
def I(d,r):
 assert d>0
 v=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):v=up(v*(j-1)/(2*d))
 return v
@lru_cache(None)
def TG(d,b):
 assert d>0 and b>0
 c=2*d*b;return up(ex(d*b*b)*(b*b/c+2*b/c**2+2/c**3))
def volume(c,vu):
 assert c*M>=2
 return up(ex(c*M)*(F(22,7)*su(vu*M))**3/3)
@lru_cache(None)
def rows(lo,hi):
 rs=[]
 for i in range(9):
  w=2**i;x,y=lo**w,hi**w
  p,P=dn(x/(1+x)),up(y/(1+y));q,R=dn(x*x/(1+x*x)),up(y*y/(1+y*y))
  v,V=dn(p*(1-p)),up(P*(1-P));u,U=dn(q*(1-q)),up(R*(1-R))
  B=up(2*w*min(P-q,y*(1-x)/((1+x)*(1+x*x))))
  assert 0<=p<=P<=F(1,2) and 0<=q<=R<=F(1,2)
  rs.append((w,p,P,q,R,v,V,u,U,B,dn(1-2*V),up(1-2*v),y/(1+y)))
 return tuple(rs)
@lru_cache(None)
def mommax(lo,hi,h):
 rs=rows(lo,hi)[:h];S=4/(1-lo);rad=[2**(h-1-i) for i in range(h)]
 rl=[r[10] for r in rs];rh=[r[11] for r in rs];B=[r[9] for r in rs]
 if not all(0<l<=u<1 for l,u in zip(rl,rh)):return None
 C=[sum(B[i]*rad[i] for i in range(j,h)) for j in range(h)]
 # exact positive lower and upper endpoint integer DP, all cumulative carry classes
 def one(r,e,upper):
  delta=G-1 if upper else 0
  def rd(x):
   x=F(x);return -((-x.numerator*G)//x.denominator) if upper else x.numerator*G//x.denominator
  def mu(a,b):return (a*b+delta)//G
  P=[rd(prod(r[i]**rad[i] for i in range(j,h))) for j in range(h)]
  if not all(0<p<G for p in P):return None
  pw=[[rd(r[i]**j) for j in range(rad[i])] for i in range(h)]
  B0=[rd(x) for x in B];C0=[rd(x) for x in C]
  A=[[(v,mu(v,B0[0]*i),mu(v,mu(B0[0]*i,B0[0]*i))) for i,v in enumerate(pw[0])]]
  for i in range(1,h):
   ep=(e>>(i-1))&1;N=[[(0,0,0) for b in range(rad[i])] for c in range(i+1)]
   for c,aa in enumerate(A):
    for b in range(rad[i]):
     cut=min(len(aa),2*b+ep+1)
     for flag,vals in enumerate((aa[:cut],aa[cut:])):
      if not vals:continue
      z,x,y=map(sum,zip(*vals));f=mu(pw[i][b],P[i]) if flag else pw[i][b];s=B0[i]*b+(C0[i] if flag else 0)
      t=(mu(f,z),mu(f,x+mu(s,z)),mu(f,y+2*mu(s,x)+mu(mu(s,s),z)))
      N[c+flag][b]=tuple(a+b for a,b in zip(N[c+flag][b],t))
   A=N
  T=[];cur=(0,0,0)
  for aa in A:
   cur=tuple(a+b for a,b in zip(cur,map(sum,zip(*aa))));T.append(cur)
  return T,[F(p,G) for p in P]
 Qmax=Pmax=F(0)
 for e in range(2**(h-1)):
  l=one(rl,e,False);u=one(rh,e,True)
  if l is None or u is None:return None
  L,P0=l;U,P1=u;gh=sum(c*p/(1-p) for c,p in zip(C,P1));gv=sum(c*c*p/(1-p)**2 for c,p in zip(C,P1))
  for (l0,l1,l2),(u0,u1,u2) in zip(L,U):
   assert l0>0
   mh=up(F(u1,l0)+gh);var=up(F(u2,l0)-F(l1,u0)**2+gv);assert var>=0
   diff=mh-S
   Qmax=max(Qmax,up(var+max(F(0),diff)**2));Pmax=max(Pmax,up((su(var+diff**2)+diff)/2))
 return Qmax,Pmax

def cell(lo,hi,h,ai,b):
 a=F(ai,256);S=4/(1-hi)
 if S*a>F(3,2) or a<=0 or a>1-hi:return None
 rs=rows(lo,hi)
 vl=dn(sum(2*w*v*(1-F(w,M)) for w,p,P,q,R,v,V,u,U,B,rl,rh,pu in rs));vu=up(sum(2*w*V for w,p,P,q,R,v,V,u,U,B,rl,rh,pu in rs)+pad)
 assert 0<vl<=vu
 Qref=E=J=pad
 for w,p,P,q,R,v,V,u,U,B,rl,rh,pu in rs:
  D1=1-V*min(4,(w*a)**2);D2=1-U*min(4,(2*w*a)**2);assert D1>0 and D2>0
  Qref+=up(w**3*V*V/D1)
  E+=up(w*w*max(0,2*U-v)*(F(1,w) if p==0 else min(F(1,w),F(3,2)/(p*M)))/D2)
  J+=up(w*w*max(2*V*(1-2*p)/D1,8*U*(1-2*q)/D2))
 def damp(t):return dn(sum(w*max(0,1-F(w,M))*min(2*v*(1-(t*w/2)**2/6)**2,4*u*(1-(t*w)**2/6)**2)/2 for w,p,P,q,R,v,V,u,U,B,rl,rh,pu in rs if t*w<=2)/vu)
 d0=damp(a);gain=bad=F(0)
 for w,p,P,q,R,v,V,u,U,B,rl,rh,pu in rs:
  if a*w>2 or p==0:continue
  A=2*v*(1-(a*w/2)**2/6)**2;B0=4*u*(1-(a*w)**2/6)**2;f=1-F(w,M)-F(w*b,M)/p
  if A>B0 and f>0:gain+=dn(w*f*(A-B0)/(2*vu));bad+=up(3*ex(F(b,2)))
 d=d0+gain
 if d0<=0:return None
 res=mommax(lo,hi,h)
 if res is None:return None
 mq,pa=res;tail=tailmean=F(1,10**9)
 for w,p,P,q,R,v,V,u,U,B,rl,rh,pu in rs[h:]:
  mul=2*w if p==0 else min(2*w,B/p)
  tail+=up(mul*min(su(F(3,M)),su(F(3,2)*pu/w)))
  tailmean+=up(mul*min(F(3,2)/sl(M),su(F(3,2)*pu/w)))
 q=up(mq/M+2*tail*su(S*S+mq)/sl(M)+tail**2);p=up(pa/sl(M)+tailmean)
 err=up(q/(2*vl)*I(d,4)+p*J/(6*sl(M)*vl**2)*I(d,6)+J*J/(72*M*vl**3)*I(d,8)+2*bad*I(d0,2))
 ref=up((S*S/(2*vl*M)+E/vl+F(1,12)/(vl*M))*I(F(1,2),4)+Qref/(vl*vl*M)*I(F(1,2),6)+TG(F(1,2),a*sl(vl*M)))
 t=a;tails=F(0)
 while t<1:
  y=min(2*t,F(1));tails+=TG(damp(y),t*sl(vl*M));t=y
 v0=rs[0][5];tails+=volume(2*(1-F(2,M))*v0*F(23,48)**2,vu)+volume(v0,vu)
 return dn(F(5,4)-err-ref-tails)

CELLS = [
    (0,128,3,39,18),
    (128,256,3,37,16),
    (256,384,3,36,16),
    (384,512,3,34,16),
    (512,640,3,33,16),
    (640,768,4,31,14),
    (768,896,4,30,14),
    (896,1024,4,29,14),
    (1024,1152,4,28,14),
    (1152,1280,4,27,14),
    (1280,1408,4,26,14),
    (1408,1536,4,25,14),
    (1536,1664,4,24,16),
    (1664,1792,4,23,16),
    (1792,1920,4,22,16),
    (1920,2048,4,21,14),
    (2048,2176,4,20,14),
    (2176,2304,4,19,14),
    (2304,2432,4,18,14),
    (2432,2560,4,18,14),
    (2560,2624,5,17,14),
    (2624,2688,5,16,14),
    (2688,2752,5,16,12),
    (2752,2816,5,16,12),
    (2816,2880,5,15,12),
    (2880,2944,5,15,12),
    (2944,3008,5,15,12),
    (3008,3072,5,14,12),
    (3072,3136,5,14,12),
    (3136,3200,5,13,14),
    (3200,3264,5,13,14),
    (3264,3328,5,13,12),
    (3328,3392,5,12,12),
    (3392,3456,5,12,12),
    (3456,3520,5,12,12),
    (3520,3552,5,11,12),
    (3552,3584,5,11,12),
    (3584,3600,5,11,12),
    (3600,3616,5,11,12),
    (3616,3632,5,11,12),
    (3632,3640,6,11,12),
    (3640,3648,6,10,12),
    (3648,3656,6,10,12),
    (3656,3664,6,10,12),
    (3664,3672,6,10,14),
    (3672,3680,6,10,14),
    (3680,3688,6,10,14),
    (3688,3696,6,10,14),
    (3696,3704,6,10,14),
    (3704,3712,6,10,14),
    (3712,3720,6,10,14),
    (3720,3728,6,10,14),
    (3728,3736,6,10,14),
    (3736,3744,6,10,14),
    (3744,3752,6,10,14),
    (3752,3760,6,10,14),
    (3760,3768,6,10,14),
    (3768,3776,6,10,14),
    (3776,3784,6,10,14),
    (3784,3792,6,10,14),
    (3792,3800,6,10,14),
    (3800,3808,6,9,14),
    (3808,3816,6,9,14),
    (3816,3824,6,9,14),
    (3824,3832,6,9,14),
    (3832,3840,6,9,14),
    (3840,3848,6,9,14),
    (3848,3856,6,9,14),
    (3856,3864,6,9,14),
    (3864,3872,6,9,14),
    (3872,3880,6,9,14),
    (3880,3888,6,9,14),
    (3888,3896,6,9,16),
    (3896,3904,6,9,16),
    (3904,3908,6,9,16),
    (3908,3912,6,9,16),
    (3912,3916,6,9,16),
    (3916,3920,6,9,16),
    (3920,3924,6,9,16),
    (3924,3928,6,9,16),
    (3928,3932,6,9,16),
    (3932,3936,6,9,16),
    (3936,3940,6,9,16),
    (3940,3944,6,9,16),
    (3944,3948,6,8,16),
    (3948,3952,6,8,16),
    (3952,3956,6,8,16),
    (3956,3960,6,8,16),
    (3960,3964,6,8,16),
    (3964,3968,6,8,10),
    (3968,3972,6,8,10),
    (3972,3976,6,8,10),
    (3976,3980,6,8,10),
    (3980,3984,6,8,10),
    (3984,3988,6,8,10),
    (3988,3992,6,8,10),
    (3992,3996,6,8,10),
    (3996,4000,6,8,10),
    (4000,4004,6,8,10),
    (4004,4008,6,8,10),
    (4008,4012,6,8,10),
    (4012,4016,6,8,10),
    (4016,4024,6,8,10),
    (4024,4032,6,8,10),
    (4032,4040,6,8,10),
    (4040,4048,6,8,10),
    (4048,4056,6,8,10),
    (4056,4064,6,8,10),
    (4064,4072,6,8,10),
    (4072,4076,6,8,10),
    (4076,4080,6,8,10),
    (4080,4084,6,8,10),
    (4084,4088,6,8,10),
    (4088,4092,6,8,10),
    (4092,4096,6,8,10),
]
if __name__ == "__main__":
    assert CELLS[0][0] == 0 and CELLS[-1][1] == 4096
    assert all(a[1] == b[0] for a,b in zip(CELLS,CELLS[1:]))
    vals = [cell(F(1,3)+F(5*l,9*4096),F(1,3)+F(5*u,9*4096),h,a,b) for l,u,h,a,b in CELLS]
    assert all(v is not None and v > F(1,100) for v in vals)
    print(len(vals), min(vals))
```
