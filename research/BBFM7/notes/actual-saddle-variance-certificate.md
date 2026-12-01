# Actual-saddle conditional variance: exact interval certificate

Extract the following Python 3 code block to a temporary file and run it separately with arguments `small`, `low`, `high`, `mixture-low`, and `mixture-high`. The interval computations in these five modes were executed successfully, with the integer endpoints in `actual-saddle-conditional-variance.md`. Arithmetic is exact on the outward grid; only diagnostics convert to decimal display. This is not a Lean certificate. The combined reproducer consolidates the independently executed scripts without changing the numerical tests.

```python
# Exact outward interval arithmetic, grid 10^18.
from fractions import Fraction as F
from math import isqrt, factorial, comb
Q=10**18
class I:
 __slots__=('a','b')
 def __init__(self,a=0,b=None,raw=False):
  if raw:self.a,self.b=a,b;return
  if isinstance(a,I):self.a,self.b=a.a,a.b;return
  a=F(a);b=F(b) if b is not None else a
  self.a=a.numerator*Q//a.denominator;self.b=-(-b.numerator*Q//b.denominator)
 def __add__(s,o):
  o=I(o);return I(s.a+o.a,s.b+o.b,True)
 __radd__=__add__
 def __neg__(s):return I(-s.b,-s.a,True)
 def __sub__(s,o):return s+-I(o)
 def __rsub__(s,o):return I(o)+-s
 def __mul__(s,o):
  o=I(o);p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b];return I(min(p)//Q,-(-max(p)//Q),True)
 __rmul__=__mul__
 def __truediv__(s,o):
  o=I(o);assert o.a>0,(s,o)
  return s*I(Q*Q//o.b,-(-Q*Q//o.a),True)
 def __rtruediv__(s,o):return I(o)/s
 def __pow__(s,n):
  assert n>=0
  if not n:return I(1)
  if n==1:return s
  if n%2:return s*(s**(n-1))
  v=s**(n//2)
  return v*v
 def sqrt(s):
  assert s.a>=0,s
  return I(isqrt(s.a*Q),isqrt(s.b*Q)+1,True)
 def abs(s):return I(0 if s.a<=0<=s.b else min(abs(s.a),abs(s.b)),max(abs(s.a),abs(s.b)),True)
 def lo(s):return I(s.a,s.a,True)
 def hi(s):return I(s.b,s.b,True)
 def __repr__(s):return f'[{s.a/Q:.12g},{s.b/Q:.12g}]'
def mn(a,b):a,b=I(a),I(b);return I(min(a.a,b.a),min(a.b,b.b),True)
def mx(a,b):a,b=I(a),I(b);return I(max(a.a,b.a),max(a.b,b.b),True)
def expneg(x):
 x=I(x);assert x.a>=0
 def at(t):
  if t>=100*Q:return I(0,1,True)
  n=0;v=I(t,t,True)
  while v.b>Q:v=v/2;n+=1
  term=I(1);s=I(1)
  for j in range(1,23):
   term=term*v/j;s=s-term if j%2 else s+term
   if j==21:lo=s.lo()
  t=I(max(0,lo.a),min(Q,s.b),True)
  for j in range(n):t=t*t
  return t
 return I(at(x.b).a,at(x.a).b,True)
def pz(z):return z/(1+z)
def vz(z):return z/(1+z)**2
def ratio(z):return z*(1+z)/(1+z*z)
def moment(z):
 p=pz(z);r=1-2*p*(1-p)
 return p,r/(2*(1-p)),r.sqrt()/(2*(1-p))
def integ(d,r):
 d=I(d);a=(I(F(22,7))/d).sqrt()/2
 for j in range(2,r+1,2):a=a*(j-1)/(2*d)
 return a.hi()
def tail_exp(d,threshold,r):
 return expneg(d*threshold/2).hi()*integ(d/2,r)
def tails_lin(vlo,vhi,N,r):
 a=I(N).sqrt()/(64*vhi.sqrt());s=(I(N)*vlo).sqrt()
 return 2*expneg(a*s/2).hi()*factorial(r)*(2/a)**(r+1)
J=10
EPS=I(F(1,10**10));SMALL=I(F(1,10**16))

def boxes(N,steps,hmin=0):
 err=[0,0];who=[None,None];vmin=10**30;vmax=0;dmin=10**30;cnt=0
 R=I(N).sqrt().lo()
 for j in range(steps):
  u=I(F(steps+j,2*steps),F(steps+j+1,2*steps))
  data=[]
  for h in range(-J,7):
   x=u*(2**h if h>=0 else F(1,2**(-h)))
   z=expneg(x);p,a,b=moment(z);v=vz(z);v2=vz(z*z)
   f=1-x/N
   assert f.a>0
   d=[]
   for t,hmax in [(F(1,4),2),(F(1,2),1),(F(1),0)]:
    if h<=hmax:
     t=I(t);y=x*t
     d.append(f*x*mn(v*(1-y*y/24)**2,2*v2*(1-y*y/6)**2))
    else:d.append(I(0))
   vr=(2*z*(1+z)/(1+z*z)**2-(1-p)).abs()
   data.append((x,z,p,a,b,vr,d,2*f*x*v,2*x*v,x*x*mx(2*p,8*pz(z*z)),x*x*x*mx(2*p,16*pz(z*z))))
  for h0 in range(hmin,J+1):
   Vlo=I(0);Vhi=I(0);D=[I(0)]*3;de=I(0);va=I(0);B3=I(0);B4=I(0)
   if h0==J:
    Vhi=I(F(1,2**(J+1)))
    de=F(5,2)/R*F(1,3*2**(2*J));va=I(F(9,3*2**(2*J)*N))
    B3=I(F(4,3*2**(2*J)));B4=I(F(8,7*2**(3*J)))
   prev=None
   for i,(x,z,p,a,b,vr,d,vl,vh,b3,b4) in enumerate(data[J-h0:]):
    Vlo+=vl;Vhi+=vh;D=[a1+b1 for a1,b1 in zip(D,d)]
    if i==0:
     if h0==J:aa=I(F(3,2));bb=I(F(5,4))
     else:aa=a.hi();bb=b.hi()
    else:
     aa=mn(F(3,2),a+p/2+ratio(prev)*aa/2).hi()
     bb=mn(F(5,4),(b*b+(p/4+a/2+ratio(prev)*bb/2)**2).sqrt()).hi()
    prev=z
    cap1=mn(aa/N,p/x);cap2=mn(mn(bb/R,(bb*p/(2*x)).sqrt()),(aa*p/x).sqrt())
    de+=2*x*(1-ratio(z))*cap2
    va+=2*x*x*vr*cap1
    B3+=b3;B4+=b4
   Vlo=Vlo.lo();Vhi=(Vhi+SMALL).hi();assert Vlo.a>=9*Q//10 and Vhi.b<=3*Q//2
   lam=u/(2**h0)
   de=(de+EPS)/Vlo.sqrt()
   va=(va+lam*lam/N+SMALL)/Vlo
   b3=(B3+SMALL)/(6*Vlo*Vlo.sqrt()*R)
   b4=(B4+SMALL)/(6*Vlo*Vlo*N)
   ds=[((a-2/I(N))/Vhi).lo() for a in D];assert all(a.a>0 for a in ds),(j,h0,ds)
   d,dm1,dm2=ds
   for q,r in enumerate((0,2)):
    e=(de*de+va)/2*integ(d,r+2)+(de*b3+b4)*integ(d,r+4)+b3*b3/2*integ(d,r+6)
    e+=tail_exp(dm1,I(N)*Vlo/16,r)+tail_exp(dm2,I(N)*Vlo/4,r)
    e+=tails_lin(Vlo,Vhi,N,r)+tail_exp(I(F(1,2)),I(N)*Vlo/16,r)
    if r==2:e+=I(F(8,N))
    if e.b>err[q]:err[q]=e.b;who[q]=(j,h0,str(e),str(de),str(va),str(d),str(dm1),str(dm2))
   vmin=min(vmin,Vlo.a);vmax=max(vmax,Vhi.b);dmin=min(dmin,d.a);cnt+=1
 print('N',N,'steps',steps,'boxes',cnt,'err',[x/Q for x in err],'where',who,'Vlo',vmin/Q,'Vhi',vmax/Q,'dmin',dmin/Q,flush=True)
 assert err[0]*50<9*Q and err[1]*25<27*Q
 print("integer endpoints",err,flush=True)
 return err

def hi_boxes(N,steps):
 err=[0,0];who=[None,None];vmin=10**30;vmax=0;dmin=10**30
 R=I(N).sqrt().lo()
 for j in range(steps):
  z=I(F(3*j,8*steps),F(3*(j+1),8*steps))
  Vlo=I(0);Vhi=I(0);D=I(0);de=I(0);va=I(0);B3=I(0);B4=I(0)
  prev=None
  for i in range(7):
   x=2**i;Z=z**x;p,a,b=moment(Z);v=vz(Z);v2=vz(Z*Z)
   pz1=z**(x-1)/(1+Z);pz2=z**(2*x-1)/(1+Z*Z)
   vz1=pz1/(1+Z);vz2=pz2/(1+Z*Z)
   f=1-z*x/N
   Vlo+=2*f*x*vz1;Vhi+=2*x*vz1
   if i==0:D+=F(15,16)*vz1*(1-F(1,384))**2
   elif i<=2:
    y=F(x,4)
    D+=f*x*mn(vz1*(1-y*y/24)**2,2*vz2*(1-y*y/6)**2)
   if i==0:aa=a.hi();bb=b.hi()
   else:
    aa=mn(F(3,2),a+p/2+ratio(prev)*aa/2).hi()
    bb=mn(F(5,4),(b*b+(p/4+a/2+ratio(prev)*bb/2)**2).sqrt()).hi()
   prev=Z
   cap1=mn(aa/N,pz1/x);cap2=mn(mn(bb/R,(bb*pz1/(2*x)).sqrt()),(aa*pz1/x).sqrt())
   vr=(2*Z*(1+Z)/(1+Z*Z)**2-(1-p)).abs()
   de+=2*x*(1-ratio(Z))*cap2
   va+=2*x*x*vr*cap1
   B3+=x*x*mx(2*pz1,8*pz2);B4+=x*x*x*mx(2*pz1,16*pz2)
  Vlo=Vlo.lo();Vhi=(Vhi+SMALL).hi();assert Vlo.a>=Q and Vhi.b<=3*Q
  de=(de+EPS)/Vlo.sqrt()
  va=(va+I(F(1,N))+SMALL)/Vlo
  b3=(B3+SMALL)/(6*Vlo*Vlo.sqrt()*R)
  b4=(B4+SMALL)/(6*Vlo*Vlo*N)
  d=((D-2/I(N))/Vhi).lo();assert d.a>0
  dm=(1/(6*Vhi)).lo()
  for q,r in enumerate((0,2)):
   e=(de*de+va)/2*integ(d,r+2)+(de*b3+b4)*integ(d,r+4)+b3*b3/2*integ(d,r+6)
   e+=tail_exp(dm,I(N)*Vlo/16,r)+tail_exp(I(F(1,2)),I(N)*Vlo/16,r)
   e+=2*expneg(I(F(N,16))).hi()*(6*I(N).sqrt())**(r+1)/(r+1)
   if r==2:e+=I(F(8,N))
   if e.b>err[q]:err[q]=e.b;who[q]=(j,str(e),str(de),str(va),str(d))
  vmin=min(vmin,Vlo.a);vmax=max(vmax,Vhi.b);dmin=min(dmin,d.a)
 print('high N',N,'steps',steps,'err',[x/Q for x in err],'where',who,'Vlo',vmin/Q,'Vhi',vmax/Q,'dmin',dmin/Q,flush=True)
 assert err[0]*50<9*Q and err[1]*25<27*Q
 print("integer endpoints",err,flush=True)
 return err

def tg(d,a,r):
 return expneg(d*a*a).hi()*sum(I(comb(r,j)*factorial(j))*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1))
def te(d,a,r):
 return expneg(d*a).hi()*sum(I(comb(r,j)*factorial(j))*a**(r-j)/d**(j+1) for j in range(r+1))

def rows(u):
 data=[]
 for j in range(-J,7):
  x=u*(2**j if j>=0 else F(1,2**(-j)))
  z=expneg(x);p,a,b=moment(z);v=vz(z);v2=vz(z*z)
  v=mn(v,F(1,4));v2=mn(v2,F(1,4))
  d=[]
  for B,hmax in [(F(1,4),3),(F(1),1),(F(2),0)]:
   if j<=hmax:
    y=x*B
    d.append(x*mn(v*(1-y*y/24)**2,2*v2*(1-y*y/6)**2))
   else:d.append(I(0))
  vr=mx(2*z*(1+z)/(1+z*z)**2-(1-p),0)
  b3=x*x*mx(2*v*(1-2*v),8*v2*(1-2*v2))
  b4=x*x*x*mx(2*v,16*v2)
  data.append((x,z,p,a,b,vr,d,2*x*v,x*mn(2*v,4*v2),b3,b4))
 return data

def verify(data,N,U):
 R=I(N).sqrt().lo();RU=I(U).sqrt().hi()
 Vlo=I(0);Vhi=I(F(1,2**(J+1)));det=I(0);D=[I(0)]*3
 de=F(5,2)/R*F(1,3*2**(2*J));va=I(F(9,3*2**(2*J)*N))
 B3=I(F(1,3*2**(2*J)));B4=I(F(4,7*2**(3*J)))
 prev=None
 for i,(x,z,p,a,b,vr,d,v,vd,b3,b4) in enumerate(data):
  f=mx(1-x/N,0)
  Vlo+=f*v;Vhi+=v;det+=f*vd;D=[a1+f*b1 for a1,b1 in zip(D,d)]
  if i==0:aa=I(F(3,2));bb=I(F(5,4))
  else:
   aa=mn(F(3,2),a+p/2+ratio(prev)*aa/2).hi()
   bb=mn(F(5,4),(b*b+(p/4+a/2+ratio(prev)*bb/2)**2).sqrt()).hi()
  aa=mn(aa,p*U/x).hi();bb=mn(bb,p*U/(2*x)).hi()
  prev=z
  cap1=mn(aa/N,p/x)
  cap2=mn(mn(mn(bb/R,(bb*p/(2*x)).sqrt()),(aa*p/x).sqrt()),p*RU/(2*x))
  de+=2*x*(1-ratio(z))*cap2
  va+=2*x*x*vr*cap1
  B3+=b3;B4+=b4
 Vlo=Vlo.lo();Vhi=(Vhi+SMALL).hi();assert Vlo.a>Q and Vhi.b<25*Q//16
 amin=((det-I(F(1,2**21*N)))/Vhi).lo()
 ds=[((a-I(F(o,2*N)))/Vhi).lo() for a,o in zip(D,[4,2,2])];assert min(a.a for a in ds)>0 and amin.a>0
 d,dm1,dm2=ds
 A=(de+EPS)/Vlo.sqrt();av=1+(va+SMALL)/Vlo
 b3=(B3+SMALL)/(6*Vlo*Vlo.sqrt()*R)
 b4=(B4+SMALL)/(24*Vlo*Vlo*N)
 base=1/(av*av.sqrt())-F(3,2)*A*A/(amin*amin*amin.sqrt())
 s0=(I(N)*Vlo).sqrt().lo()/4;s1=4*s0
 ts=[]
 for r in (0,2):
  ts.append(tg(dm1,s0,r)+tg(dm2,s1,r)+te(R/25,s1,r)+2*te(R/80,1024*s1,r))
 ref=tg(amin/2,s0,2)+integ(amin/2,4)/(12*N*Vlo*1024**2)
 err=(A*b3+b4)*integ(d,6)+b3*b3/2*integ(d,8)
 g=F(6,5)*base
 if base.a<=0:return I(-100),I(100),A,amin,d,base,err,ts[1],ref
 lower=(g-err-ts[1]-ref).lo();upper=(integ(d,0)+ts[0]).hi()
 return lower,upper,A,amin,d,base,err,ts[1],ref

def mixture_boxes(start,end,steps=64,ncells=12):
 Ns=[];cur=start
 while cur<end:
  nxt=min(end,cur+max(1,cur//ncells));Ns.append((cur,nxt));cur=nxt
 if not Ns:Ns=[(start,start)]
 worst=None;maxupper=0;fail=0;count=0
 for j in range(steps):
  u=I(F(steps+j,2*steps),F(steps+j+1,2*steps));data=rows(u)
  for N,U in Ns:
   ans=verify(data,N,U);count+=1
   if worst is None or ans[0].a<worst[0][0].a:worst=(ans,j,N,U)
   maxupper=max(maxupper,ans[1].b)
   if ans[0].a<=Q//20 or ans[1].b>8*Q//5:fail+=1
 print('RESULT',start,end,steps,'n boxes',len(Ns),'count',count,'fail',fail,'worst',worst,'maxupper',maxupper,'lower integer',worst[0][0].a,flush=True)
 assert fail==0
 return fail,worst,maxupper

if __name__=="__main__":
 import sys
 assert 4*10*F(3,8)**32 < F(1,10**10)
 assert 12*64**3*F(3,8)**64 < F(1,10**16)
 assert 12*128**3*F(3,8)**127 < F(1,10**16)
 mode=sys.argv[1]
 if mode=="small": boxes(1024,256,4)
 elif mode=="low": boxes(4096,128,0)
 elif mode=="high": hi_boxes(1536,256)
 elif mode=="mixture-low": mixture_boxes(320,384,256,64)
 elif mode=="mixture-high": mixture_boxes(384,512,128,64)
 else: raise ValueError(mode)

```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
