# Signed centered Bernoulli errors and finite-arc curvature payment

Refs #1, #194, #149, #158, #302, #307, #314, #322, #325, #327, #328.
Base: verified #307 head 45f286bac1e24e58e47402fb8acfb3ec8d91ac00.
This is a mathematical source curvature candidate and an executed external
rational certificate, not an audited terminal theorem. The Lean module
strengthens the finite product comparison; local Lean/Lake/gh and Git DNS
are unavailable. Connector-equivalent board and branch operations used.

## 1. Global signed third-order remainder

For 0 <= p <= 1, q=1-p, v=pq, put
f(t)=q exp(-ipt)+p exp(iqt), the actual centered Bernoulli characteristic
factor. The previous certified imaginary cost in #307 is
v(1-2v)|t|^3/6, obtained from absolute third moments.

Write I(t)=Im f(t). Then exactly
    I'(t)=v(cos(qt)-cos(pt))
          = -2v sin(t/2) sin((1-2p)t/2).
Consequently |I'(t)| <= v|1-2p| t^2/2 for every real t.
Integrating from 0 (or using global monotonicity of
v|1-2p| t^3/6 +/- I(t)) gives
    |I(t)| <= v|1-2p| |t|^3/6.
This vanishes for p=1/2, as the actual centered characteristic is real.
It is at least as strong as the previous cost:
|1-2p| <= 1-2v because (1-2v)^2-(1-2p)^2=4v^2
and both sides are nonnegative.

## 2. One-sided fourth-order remainder

Set g(t)=exp(-vt^2/2), B=1-vt^2/2. The previously verified cosine
and exponential inequalities imply
    0 <= Re f(t)-B <= v(1-3v)t^4/24,
    0 <= g(t)-B <= 3v^2 t^4/24.
The absolute difference of two nonnegative remainders is at most
their maximum. Thus the valid real cost is
    |Re f(t)-g(t)| <= max(v(1-3v),3v^2) t^4/24.
Both terms are <=v on 0<=v<=1/4. No small-angle restriction or
independence of the actual lag coordinates occurs here.

The new Lean candidate module BBFM7SignedBernoulliError uses these costs
in the verified #307 finite characteristic telescope. The complex value,
Gaussian factor and damping field are unchanged; signed_retained_eq
allows the previous literal retained-factor reserve to be reused verbatim.
The theorem signed_product_error has the same phase and exact factor
structure as rotated_product_error. The actual centered list transports
of #325/#327 can instantiate this stronger theorem rather than
rederive the literal source law.

## 3. Deterministic moment envelopes and actual finite-arc payment

Keep the notation and path law of #149 and #322 (p(t)=1/(1+exp(t)),
v(t)=p(t)(1-p(t)), lambda<=1/8, N=m*lambda, L=1/lambda,
k=mu-4L integral, original source q=0). Replace the old bit sums by
    C3 = sum_j t_j^2 max(2 c3(t_j),8 c3(2t_j)),
    C4 = sum_j t_j^3 max(2 c4(t_j),16 c4(2t_j)),
where c3(t)=v(t)|1-2p(t)| and
c4(t)=max(v(t)(1-3v(t)),3v(t)^2).
These are deterministic group envelopes: each of m_i groups is
either two w_i bits or one 2w_i bit, and m_i<=m/w_i.
All previously proved omitted-level paddings still suffice because
the costs only decrease. Use the minimum of the old and new valid
interval bounds; for c4 use the exact maximum of the concave quadratic
v(1-3v) on [vl,vh] at clamp(1/6,vl,vh), and 3 vh^2.

The #149/#322 shifted Gaussian comparison now has
    E4=(A*C3/6+C4/24)/(vl^2*N),
    E6=C3^2/(72*vl^3*N).
There is no phase-square or variance-replacement payment in this error.
The moment A and shifted Gaussian supporting-line bounds are unchanged
from #322. The approximation is needed only on 0<=beta=theta*L<=1/4,
so its integrated curvature error is bounded by
    E4 J_d(6,a)+E6 J_d(8,a),
where a=sqrt(vu*N_upper)/4 and
J_d(r,a)=integral_0^a s^r exp(-d*s^2) ds.
Using the entire half-line moments here, as #149/#322 did, pays
nonexistent approximation error above the cutoff.

Let T_r(d,a)=integral_a^infinity s^r exp(-d*s^2) ds.
For positive d,a and even r>=2, integration by parts gives
    T_r(d,a) = (a^(r-1) exp(-d*a^2)+(r-1) T_(r-2)(d,a))/(2*d).
Start with T_0>=0, use downward-rounded exponential and arithmetic,
and obtain a lower bound on T_r. Subtract it from the upper exact
Gamma moment I_d(r), obtaining an upper bound on J_d(r,a).
The initial moment uses sqrt(pi)/2<887/1000
(e.g. pi<22/7), tighter than 9/10. The proof needs no quadrature oracle.

The actual Fourier outer arc is split into beta slabs
[1/4,3/8], [3/8,1/2], [1/2,3/4], [3/4,1],
[1,3/2], [3/2,2], rather than one coarse envelope.
For a slab [a,b], use the original #149 deterministic angular group
reserve at b, with no omissions, and the lower scaled start
a*sqrt(N_lower*vl). Summing the upper half-line tails is conservative
even if their intervals overlap. The angular group bound for beta<=2
does not require beta<=1/u; after beta=2 the chosen dyadic group
in #149 section 7 is available since u>=1/2. Thus the m*theta/20
tail need only start at beta=2, i.e. s>=2sqrt(N_lower*vl).
The high arc theta>=1 still starts at s>=8sqrt(N_lower*vl).
The actual multiplier bound and reference Gaussian tail are unchanged.
For N>=228 the level-existence and omitted-tail estimates of #322
still hold: relative levels -3..6 exist, t_6<=64<N; the high arc
floor bound m_i-2>=7m/(8w_i) holds for m_i>=floor(228).
All these bounds cover continuous boxes rather than sample points.

## 4. Executed rational certificate

For 0<lambda<=1/8, 228<=N<=264, original source q=0 and
k=mu-4/lambda integral, the attached external certificate checks
a strictly positive lower bound on
    pi V^(3/2) (2h(k)-h(k-1)-h(k+1)),
with h the normalized tilted coefficient sequence as in #322.
This would imply direct source log concavity by exact inversion
and AM-GM. The certificate uses all the other analytic bounds
from #149/#322, not a claim that the entire derivation has been
kernel formalized. The overlap with #322 uses the identical shift,
variance and reference mean at N=264. All 2304 closed continuous
boxes pass. The exact worst lower numerators:
- 228..236, 256 u cells, N steps of floor(N/96): 1024 boxes;
  min 29439861456161073/2500000000000000000 (>0.0117).
- 236..240, 128 u cells, N steps of floor(N/64): 256 boxes;
  min 51674649089859247/6250000000000000000 (>0.0082).
- 240..264, 128 u cells, N steps of floor(N/64): 1024 boxes;
  min 2388995562336182953/100000000000000000000 (>0.0238).
All density upper bounds <1.584. No claim for deleted-root families,
N<228, or any untested global parameter domain.
An earlier coarser 224..264 experiment with the signed costs alone
failed 316/384 sufficient budget tests, and is not a counterexample
to LC. Finite-arc subtraction and finer slab envelopes are essential.

Reproduce the exact executed script below, saved as signed.py:
    for i in 0 64 128 192; do python signed.py 228 236 256 96 "$i" "$((i+64))" 4 0; done
    for i in 0 32 64 96; do python signed.py 236 240 128 64 "$i" "$((i+32))" 4 0; done
    for i in 0 32 64 96; do python signed.py 240 264 128 64 "$i" "$((i+32))" 4 0; done
All comparisons determining pass/fail use Fraction; floats only
format diagnostics. Local script SHA256:
d97d941925a8357d43ddfd7dfe1ca59fa1c270836fd65fc4320d675c1e0facda.

Remaining: actual bit-law and moment instantiation (#325/#327),
retained damping, Gaussian and finite-cutoff integral transport,
kernel replay of the parameter boxes and all other outer ranges.
No terminal proof, new axiom, sorry, admit or native proof shortcut.
Keep #1 and the relevant analytic tasks open. Required check:
python3 scripts/check_research.py --base origin/main.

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
def I(d,r):
 assert d>0 and r%2==0
 b=hi(F(887,1000)/sqrtlo(d))
 for j in range(1,r//2+1):b=hi(b*(2*j-1)/(2*d))
 return b
def truncated(d,a,r):
 # tail lower by integration by parts, omit T0 >=0
 b=F(0);e=ex(d*a*a)[0]
 for k in range(2,r+1,2):b=lo((a**(k-1)*e+(k-1)*b)/(2*d))
 return max(F(0),hi(I(d,r)-b))
def tailgauss(d,a,r):
 assert d>0 and a>0
 return hi(ex(d*a*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1)))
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
 e2=hi(var+mh*mh);d2=hi(var+max((ml-2*S)**2,(mh-2*S)**2));cross=hi(var+max((ml-S)**2,(mh-S)**2)-S*S)
 A2=hi(S*S+(cross+sqrthi(e2*d2))/2)
 return sqrthi(A2)+F(1,40)
def verify(a,b,N,U,S,q,sharp=1):
 rs=rows(a,b,sharp)
 vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/N)) for r in rs if r['j']>=-3)
 vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
 assert vl>1 and vu<F(25,16)
 det=sum(lo(r['tl']*min(2*r['vl'],4*r['v2l'])*(1-r['tu']/N)) for r in rs if r['j']>=-3)-F(q,256*N)
 amin=lo(det/vu)
 d=lo(damp(rs,N,F(1,4),q+2)/vu);d1=lo(damp(rs,N,F(1),q)/vu);d2=lo(damp(rs,N,F(2),q)/vu)
 assert d>0 and d1>0 and d2>0 and amin>0
 B3=sum(r['b3'] for r in rs)+F(1,10**6);B4=sum(r['b4'] for r in rs)+F(1,10**6)
 D=F(1,10**5)
 for r in rs:
  if r['vd']:
   cap=U/r['tl']
   if r['pl']>0:cap=min(cap,F(3,2)/r['pl'])
   D+=hi(r['vd']*cap)
 A=min(dominator(rs,U,cut,S,q) for cut in range(1,5))
 av=1+D/(vl*N);H=1/(av*sqrthi(av));T=A*A/(N*vl*amin**2*sqrtlo(amin))
 base=max(lo(ex(x/2)[0]*br) if br>=0 else lo(ex(x/2)[1]*br) for x in (F(0),F(1,32),F(1,16),F(1,8),F(1,4),F(1,2)) for br in [(1+x/2-x*x/2)*H-(3-x)/2*T])
 if base<=0:return F(-100),F(100)
 gaussian=F(6,5)*base
 err4=hi((A*B3/6+B4/24)/(vl*vl*N));err6=hi(B3**2/(72*vl**3*N));error=err4*truncated(d,sqrthi(U*vu)/4,6)+err6*truncated(d,sqrthi(U*vu)/4,8)
 s0=sqrtlo(N*vl)/4;s1=sqrtlo(N*vl)
 tails=[]
 slabs=[F(1,4),F(3,8),F(1,2),F(3,4),F(1),F(3,2),F(2)]
 for r in (0,2):tails.append(sum(tailgauss(lo(damp(rs,N,b,q)/vu),a*s1,r) for a,b in zip(slabs,slabs[1:]))+tailexp(sqrtlo(N)/25,2*s1,r)+2*tailexp(sqrtlo(N)/80,8*s1,r))
 reference=tailgauss(amin/2,s0,2)+I(amin/2,4)/(12*N*vl)
 return lo(gaussian-error-tails[1]-reference),hi(I(d,0)+tails[0])
def run(start,end,ucells,ncells,ilo,ihi,S,q,sharp=1):
 Ns=[];cur=start
 while cur<end:
  nxt=min(end,cur+max(1,cur//ncells));Ns.append((cur,nxt));cur=nxt
 worst=None;maxupper=F(0);count=0;t0=time.time();failed=0
 for i in range(ilo,ihi):
  a=F(ucells+i,2*ucells);b=F(ucells+i+1,2*ucells)
  for N,U in Ns:
   l,u=verify(a,b,N,U,F(S),q,sharp);count+=1
   if worst is None or l<worst[0]:worst=(l,i,N,U)
   maxupper=max(maxupper,u)
   if l<=0 or u>3:failed+=1
  if i%16==0:print('progress',i,count,float(worst[0]),round(time.time()-t0,1),flush=True)
 print('RESULT',count,'failed',failed,'worst',str(worst[0]),float(worst[0]),worst[1:],'maxupper',str(maxupper),float(maxupper),'seconds',round(time.time()-t0,1),flush=True);return not failed
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))
```
