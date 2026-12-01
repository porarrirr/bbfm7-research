# One-sided shifted curvature budget (research candidate)

Refs #1, #314, #303, #307, #317, #322, #329. This branch is based on the pinned #307 head 45f286bac1e24e58e47402fb8acfb3ec8d91ac00, not the failing #329 head. It does not claim the terminal theorem or a kernel-checked parameter-box certificate.

## Analytic improvement

For a tilted Bernoulli bit put x=lambda*w>=0, p=1/(1+exp x), t=beta*x, 0<=beta<=1/4, and f(t)=(1-p) exp(-ipt)+p exp(i(1-p)t)=r+i b. We have p*x<=1-2p from exp(x)>=1+x and 0<=pt<=1. Thus r >= 1-2p-(1-p)(pt)^2/2 >= p*x/2 >=0. Also b<=0: on 0<=t<=4, b'(t)=-2p(1-p)sin(t/2)sin((1-2p)t/2)<=0 and b(0)=0. For t>=4, sin(pt)>=pt/2 (0<=pt<=1), hence b<=p-(1-p)pt/2<=0. This handles arbitrarily large strides without imposing a bound on t.

For any finite list of these factors, R=prod r_j, L=sum_j b_j prod_{i!=j} r_i, P=prod f_j and G=prod g_j (conditional Gaussian). Let d_j bound |f_j|, |r_j| and |g_j|, D_k be the maximum retained damping after at most k omissions, I_j bound |b_j|, E_j bound |r_j-g_j|. The finite telescopes
P_{a::l}-R_{a::l}=f_a(P_l-R_l)+i*b_a*R_l
and
H_{a::l}=r_a H_l+i*b_a(P_l-R_l), H=P-(R+iL)
give |P-R|<=D_1 sum I, |H|<=D_2 sum_{i<j} I_i I_j, |R-G|<=D_1 sum E, |L|<=D_1 sum I and L<=0. In particular the rotated lower bound is

Re(exp(i*phi)*P) >= G*cos(phi) - D_1 sum E - D_2 sum_{i<j} I_i I_j - D_1 sum I * max(0,-sin(phi)).

The norm of H controls the rotated error directly; no second pair-error charge is needed. The Lean candidate proves the generic telescopes, rotation bound, clipped-phase and lattice-defect lemmas; the actual logistic sign and source-list instantiations still need Lean proofs. The bitwise sign hypotheses are established above mathematically, not new assumptions about the lag distribution.

Write X=lambda*(mu-mu_J)>=0 for the actual deficit, k=mu-S/lambda, phi=beta*(S-X), S=4. Since beta<=1/4, a positive phi is at most 1, so max(0,-sin(phi))<=beta*(X-S)_+. Only the adverse side of the actual displacement contributes to the first imaginary error. The existing RMS bound A for X-S remains in the Gaussian-mixture term, but its cubic-phase use is replaced with Aneg>=E[(X-S)_+]. From the prior proposed domination X<=Z+R0, ||R0||_2<=1/40, a mean interval [ml,mh] and upper variance v for the independent capped-geometric dominator Z give
Aneg=(mh-S+sqrt(v+max((ml-S)^2,(mh-S)^2)))/2+1/40
(with nonnegative clipping before adding 1/40). This follows from y_+=(y+|y|)/2, Cauchy-Schwarz and the Lipschitz property of positive part. No independence of the actual lags, no lower-row LC, and no Gaussian approximation without an error estimate is used in this derivation. The use of the prior actual-source domination must still be instantiated and verified.

## Lattice and finite tails

Reference V >= N*vl/lambda^2 >= 64*N*vl. With s=theta*sqrt(V), M=2V*(1-cos(s/sqrt(V))), the cosine Taylor inequalities give 0<=M<=s^2, and s^2-M<=s^4/(12V)<=s^4/(768*N*vl). Earlier code used 12*N*vl in the denominator. This improves that error budget by a factor 64, not the actual curvature by a factor 64.

For J_r(d;a,b)=integral_a^b s^r exp(-d*s^2) ds, J_0 <= (b-a)exp(-d*a^2), and for a>0 also J_0 <= (exp(-d*a^2)-exp(-d*b^2))/(2*d*a).
The exact integration-by-parts identity is
2*d*J_(r+2)=(r+1)*J_r+a^(r+1)*exp(-d*a^2)-b^(r+1)*exp(-d*b^2).
The corresponding upper and lower tail recurrences start with Mills upper bound and zero lower bound respectively. Each beta slab pays only the enclosed finite s interval [a*sqrt(N_lower*vl), b*sqrt(N_upper*vu)], with damping evaluated at the slab's upper beta endpoint. This removes double counting of the whole remaining Gaussian tail at every slab. The capped geometric mean and second moment use outward rounding for r^K for every K, rather than replacing the lower mean bound by the untruncated mean for large K.

## Exact-rational exploratory replay

Domain: original numB(2m), q=0, 0<lambda<=1/8, N=m*lambda, integer saddle k=mu-4/lambda. The following are rational enclosures of the proposed analytic budget, not Lean theorems. They rely on the prior #149/#322 displacement and actual path bounds and #329-style assembly; their full instantiation is still open. Positive budget would yield a positive lower bound for pi*V^(3/2)*(2h_k-h_(k-1)-h_(k+1)), where h_j=a_j*z^j/numB(2m)(z), hence LC by AM-GM and detilting.

* One-sided, using the original #307 Taylor constants (sharp=0), 216<=N<=228: 512/512 boxes pass, minimum lower bound 828726506392688023/50000000000000000000, maximum upper density bound 158478779364804723841/100000000000000000000.
* Absolute-phase version, also sharp=0, 224<=N<=228: 1024/1024 pass, minimum 137867894269300917/50000000000000000000.
* One-sided coarse 208<=N<=228: 35/1280 fail (not counterexamples to LC); no coverage claimed below 216. A finer 200..216 run was incomplete.
* These do not establish other saddle shifts, positive-core families, q>0, moderate/large tilt, N>228, or the final all-outer theorem.

The exact one-sided replay source is below; run it with arguments:
```sh
python signed.py 216 228 128 72 0 128 4 0 0 0
python signed.py 208 228 128 104 0 128 4 0 0 0
```
To obtain the absolute-phase variant, change the err4 coefficient Aneg to A, and run 224 228 256 224 0 256 4 0 0 0. The arithmetic decisions are Fraction/integer comparisons; float conversion is display-only. The replay is external diagnostic evidence, not a proof oracle.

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
@lru_cache(maxsize=200000)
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
@lru_cache(maxsize=200000)
def geom(r,K):
 assert 0<=r<1 and K>=0
 l,h=powbox(r,K)
 ml=lo(r*(1-h)/(1-r));mh=hi(r*(1-l)/(1-r))
 e2=hi(r*((1+r)-((2*K+1)-(2*K-1)*r)*l)/(1-r)**2)
 return ml,mh,hi(max(0,e2-ml*ml))
def I(d,r):
 assert d>0 and r%2==0
 b=hi(F(887,1000)/sqrtlo(d))
 for j in range(1,r//2+1):b=hi(b*(2*j-1)/(2*d))
 return b
def lower_tail(d,a,r):
 b=F(0);e=ex(d*a*a)[0]
 for k in range(2,r+1,2):b=lo((a**(k-1)*e+(k-1)*b)/(2*d))
 return b
def truncated(d,a,r):
 return max(F(0),hi(I(d,r)-lower_tail(d,a,r)))
def tailgauss(d,a,r):
 assert d>0 and a>0
 b=hi(1/(2*d*a))
 for k in range(2,r+1,2):b=hi((a**(k-1)+(k-1)*b)/(2*d))
 return hi(ex(d*a*a)[1]*b)
def finite(d,a,b,r):
 assert d>0 and 0<=a<=b and r%2==0
 ea=ex(d*a*a)[1];eb=ex(d*b*b)[0]
 j=hi((b-a)*ea)
 if a>0:j=min(j,hi((ea-eb)/(2*d*a)),tailgauss(d,a,0))
 else:j=min(j,I(d,0))
 for k in range(2,r+1,2):
  j=max(F(0),hi(((k-1)*j+a**(k-1)*ea-b**(k-1)*eb)/(2*d)))
 j=min(j,truncated(d,b,r))
 if a>0:j=min(j,tailgauss(d,a,r),max(F(0),hi(tailgauss(d,a,r)-lower_tail(d,b,r))))
 return j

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
 return (sqrthi(A2)+F(1,40), max(F(0),(mh-S+sqrthi(var+max((ml-S)**2,(mh-S)**2)))/2)+F(1,40))
def verify(a,b,N,U,S,q,sharp=1,mesh=0,debug=False):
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
 bounds=[dominator(rs,U,cut,S,q) for cut in range(1,5)]
 A=min(x[0] for x in bounds); Aneg=min(x[1] for x in bounds)
 av=1+D/(vl*N);H=1/(av*sqrthi(av));T=A*A/(N*vl*amin**2*sqrtlo(amin))
 base=max(lo(ex(x/2)[0]*br) if br>=0 else lo(ex(x/2)[1]*br) for x in (F(0),F(1,32),F(1,16),F(1,8),F(1,4),F(1,2)) for br in [(1+x/2-x*x/2)*H-(3-x)/2*T])
 if base<=0:return F(-100),F(100)
 gaussian=F(6,5)*base
 err4=hi((Aneg*B3/6+B4/24)/(vl*vl*N));err6=hi(B3**2/(72*vl**3*N))
 s1=sqrtlo(N*vl);s2=sqrthi(U*vu);s0=s1/4
 if mesh:
  ll=[F(i,4*mesh) for i in range(mesh+1)]
  errs=[F(0),F(0)]
  for al,bu in zip(ll,ll[1:]):
   dd=lo(damp(rs,N,bu,q+2)/vu)
   for i,r in enumerate((6,8)):errs[i]+=finite(dd,al*s1,bu*s2,r)
  error=err4*errs[0]+err6*errs[1]
  error=min(error,err4*truncated(d,s2/4,6)+err6*truncated(d,s2/4,8))
 else:error=err4*truncated(d,s2/4,6)+err6*truncated(d,s2/4,8)
 tails=[]
 slabs=[F(1,4),F(3,8),F(1,2),F(3,4),F(1),F(3,2),F(2)]
 if mesh:slabs=sorted(set(slabs+[F(i,16) for i in range(4,33)]))
 for r in (0,2):
  tails.append(sum(finite(lo(damp(rs,N,bu,q)/vu),al*s1,bu*s2,r) for al,bu in zip(slabs,slabs[1:]))+tailexp(sqrtlo(N)/25,2*s1,r)+2*tailexp(sqrtlo(N)/80,8*s1,r))
 reference=tailgauss(amin/2,s0,2)+I(amin/2,4)/(768*N*vl)
 if debug:print('parts',*[float(x) for x in [gaussian,error,tails[1],reference,vl,vu,amin,d,A,Aneg,B3,B4]],flush=True)
 return lo(gaussian-error-tails[1]-reference),hi(I(d,0)+tails[0])
def run(start,end,ucells,ncells,ilo,ihi,S,q,mesh=0,sharp=1):
 Ns=[];cur=start
 while cur<end:
  nxt=min(end,cur+max(1,cur//ncells));Ns.append((cur,nxt));cur=nxt
 worst=None;maxupper=F(0);count=0;t0=time.time();failed=0
 for i in range(ilo,ihi):
  a=F(ucells+i,2*ucells);b=F(ucells+i+1,2*ucells)
  for N,U in Ns:
   l,u=verify(a,b,N,U,F(S),q,sharp,mesh)
   count+=1
   if worst is None or l<worst[0]:worst=(l,i,N,U)
   maxupper=max(maxupper,u)
   if l<=0 or u>3:failed+=1
  if (i-ilo)%16==0:print('progress',i,count,float(worst[0]),round(time.time()-t0,1),flush=True)
 print('RESULT',count,'failed',failed,'worst',str(worst[0]),float(worst[0]),worst[1:],'maxupper',str(maxupper),float(maxupper),'seconds',round(time.time()-t0,1),flush=True);return not failed
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))
```

## Verification status

Lean/Lake/gh are not available in the local execution environment and direct git DNS access failed; connector commits were used. Local required research check could not be executed. CI is required on the exact head. The PR is deliberately draft; no terminal result, no protected changes, no new axiom, and no external numeric result accepted as kernel evidence. Dependencies needing further proof: actual centered bit product and signs, actual dominating distribution and variance bounds, deterministic damping and all frequency-integral budget instantiations including directed rational interval checks, saddle/region coverage and final coefficient inequality.
