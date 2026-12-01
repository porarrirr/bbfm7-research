# Literal logistic signs and signed curvature boxes down to N=196

## Status and dependencies

This is a partial outer-region result, **not** a proof of RevisedConjecture7, nor a kernel-certified interval calculation. Scope: the original source polynomial, q=0, 0 < lambda <= 1/8, integral shifted saddle k=mu-4/lambda, 196 <= N=m lambda <= 228. No claim for the deleted/positive-core cases, for N<196, or for an all-row theorem.

The generic one-sided product estimate was independently developed in concurrent PR #334. This PR deliberately stacks on its inspected head 2fba44e9da61c0358a1e01034f91077656556885 rather than duplicating it. It copies the exact GoodPathDamping module from #310 (c267c352e798719ff1ce523798e6f765f2eddb3b). The source-law and centered-bit equalities in #322/#325/#327 still need a successful integrated proof. The stronger Taylor constants and all other analytic estimates in the external replay are from #329 (629032aea68fef9369e40b6d4fe96daf2be6c445 as inspected), which is not a verified Lean dependency. The Lean candidate here uses the older verified #307 factor costs, not the sharper costs of the numerical replay. No existing protected definitions are altered.

## Why a one-sided bound works for the actual path

For each original or merged Bernoulli bit of width w>0 let x=lambda*w, p=1/(1+exp(x)), t=theta*w=beta*x, beta=theta/lambda. On 0<=beta<=1/4 we have 0<=p<=1/2 and

    p*t <= p*x <= 1-2*p <= 1

because exp(x)>=1+x. Let b(t)=(1-p)exp(-i*p*t)+p exp(i*(1-p)*t). Its real part is nonnegative: using cos(pt)>=1-(pt)^2/2 and cos((1-p)t)>=-1,

    Re b >= 1-2*p - (1-p)*(p*t)^2/2 >= 0.

Its imaginary part is nonpositive even when t is large. For 0<=t<=4,

    (Im b)'(t) = -2*p*(1-p)*sin(t/2)*sin((1-2*p)*t/2) <= 0,

and Im b(0)=0. For t>=4, 0<=pt<=1, hence sin(pt)>=pt/2 by the cubic sine bound. Then (1-p)sin(pt)>=p*(1-p)*t/2>=p, so Im b<=0. This avoids truncating the actual large dyadic strides. Both original and merged bits have exactly the logistic parameter at their own width: z^w/(1+z^w) with z=exp(-lambda).

The one-sided product theorem of #334 keeps the first imaginary term rather than estimating its absolute value. Writing f_j=r_j+i b_j, R=prod r_j and L=sum_j b_j prod_{i!=j}r_i, we get L<=0. The remainder after R+iL has the two-omission retained damping bound D2*sum_{i<j} I_i I_j. Thus, with G the product of matching Gaussians,

    Re(exp(i phi) prod f_j) >= cos(phi) G
      - D1 sum E_j - D2 sum_{i<j} I_i I_j
      - D1 sum I_j max(0,-sin(phi)).

In the actual dyadic law define X=lambda*(mu-mu_J)>=0, where mu_J is the conditional mean. The actual phase at k=mu-4/lambda is phi=beta*(4-X). Consequently phi<=1 on the low arc, and

    max(0,-sin(phi)) <= beta*(X-4)_+.

Unlike a two-sided estimate this charges nothing for X<=4. It does not presume any independence of the actual path lags. The actual conditional variance is kept inside G.

For the dominating variable Z and residual R0 of #329/#149, X<=Z+R0 with E|R0|<=1/40. If ml<=E Z<=mh and Var(Z)<=v then

    E[(X-4)_+] <= E[(Z-4)_+]+1/40
      <= (mh-4+sqrt(v+max((ml-4)^2,(mh-4)^2)))/2 +1/40.

This follows from y_+=(y+|y|)/2, Cauchy-Schwarz, and the 1-Lipschitz monotonic positive part. The existing RMS budget A for X-4 also bounds the positive-part expectation. Take the minimum B of A and the four valid dominating-variable bounds. The domination is for the reference construction only; no independence assumption on real lags is introduced.

Put s=theta sqrt(V), L0=1/lambda and v_l<=V/(N L0^2). With the notation C3,C4 and d of #329, this changes only the cubic-phase cross error:

    Re psi(s) >= Re G(s) - exp(-d*s^2)*
       [ (B*C3/6+C4/24)/(v_l^2*N) * s^4
         + C3^2/(72*v_l^3*N) * s^6 ].

The second term is unchanged, and the signed Gaussian tangent lower bound, retained damping, lattice correction and high-frequency/outer slab payments are unchanged from the conservative #329 calculation. In particular we did NOT use the additional improvements of #334/#335 to claim the new threshold. All enclosures use the same normalized actual path and reference variance assumptions as #329. The scale cutoff j=-3,...,6 remains valid for N>=196 (t_6<=64); in the high-frequency range m/w>=196 implies m_i-2>=7m/(8w) whenever m_i>=m/w-1. The old omitted-level and finite-N paddings apply on this subset of the N<=400 envelope.

## Exact-rational external replay

The following complete script was run with Python's Fraction arithmetic (the float casts are diagnostic displays only). It uses #329's stronger local Taylor constants. Rounding is outward on a 10^-20 grid. As in #149/#329 the K>=4096 geometric branch means replacing that capped dominator by the uncapped geometric, not treating its mean as the exact capped mean. The accepted cells include their boundaries. The variable u ranges over [1/2,1], and the N intervals are contiguous.

Commands and observed results:

    python one_sided.py 216 228 128 96 0 128 4 0
      768/768, min 27224157673720787/500000000000000000
    python one_sided.py 204 216 128 96 0 128 4 0
      768/768, min 364311918652110871/50000000000000000000
    python one_sided.py 196 204 256 192 0 256 4 0
      2048/2048, min 757760622516652193/100000000000000000000
    python one_sided.py 204 216 128 96 0 128 4 0 0
      absolute-value control: 437/768 fail,
      min -6203965800348382497/50000000000000000000

Total 3584/3584 distinct accepted cells. A failed bound in the control is not a counterexample to the conjecture. All positive bounds concern the signed normalized curvature quantity pi*V^(3/2)*(2 h(k)-h(k-1)-h(k+1)). For positive h, this yields the direct source log-concavity inequality by AM-GM and detilting. The new boxes adjoin #329 at N=228 with the identical saddle shift and q=0. This is not a verified overlap with the shoulder. The theorem for all m>=2048 is not established: N>=196 and lambda<=1/8 alone do not ensure complete saddle coverage.

## Reproducer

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
 b=F(0);e=ex(d*a*a)[0]
 for k in range(2,r+1,2):b=lo((a**(k-1)*e+(k-1)*b)/(2*d))
 return max(F(0),hi(I(d,r)-b))
def tailgauss(d,a,r):
 assert d>0 and a>0
 return hi(ex(d*a*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1)))
def tailexp(d,a,r):
 return hi(ex(d*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/d**(j+1) for j in range(r+1)))
@lru_cache(maxsize=512)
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
 B=hi((mh-S+sqrthi(var+max((ml-S)**2,(mh-S)**2)))/2)+F(1,40)
 return sqrthi(A2)+F(1,40),B

def verify(a,b,N,U,S,q,one_sided=1):
 rs=rows(a,b)
 vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/N)) for r in rs if r['j']>=-3)
 vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
 assert vl>1 and vu<F(25,16)
 det=sum(lo(r['tl']*min(2*r['vl'],4*r['v2l'])*(1-r['tu']/N)) for r in rs if r['j']>=-3)-F(q,256*N)
 amin=lo(det/vu)
 d=lo(damp(rs,N,F(1,4),q+2)/vu)
 assert d>0 and amin>0
 B3=sum(r['b3'] for r in rs)+F(1,10**6);B4=sum(r['b4'] for r in rs)+F(1,10**6)
 D=F(1,10**5)
 for r in rs:
  if r['vd']:
   cap=U/r['tl']
   if r['pl']>0:cap=min(cap,F(3,2)/r['pl'])
   D+=hi(r['vd']*cap)
 dom=[dominator(rs,U,cut,S,q) for cut in range(1,5)]
 A=min(x[0] for x in dom);B=min([A]+[x[1] for x in dom]) if one_sided else A
 av=1+D/(vl*N);H=1/(av*sqrthi(av));T=A*A/(N*vl*amin**2*sqrtlo(amin))
 base=max(lo(ex(x/2)[0]*br) if br>=0 else lo(ex(x/2)[1]*br) for x in (F(0),F(1,32),F(1,16),F(1,8),F(1,4),F(1,2)) for br in [(1+x/2-x*x/2)*H-(3-x)/2*T])
 if base<=0:return F(-100),F(100),A,B
 gaussian=F(6,5)*base
 err4=hi((B*B3/6+B4/24)/(vl*vl*N));err6=hi(B3**2/(72*vl**3*N));error=err4*truncated(d,sqrthi(U*vu)/4,6)+err6*truncated(d,sqrthi(U*vu)/4,8)
 s0=sqrtlo(N*vl)/4;s1=sqrtlo(N*vl)
 slabs=[F(1,4),F(3,8),F(1,2),F(1,2)+F(1,4),F(1),F(3,2),F(2)]
 tails=[sum(tailgauss(lo(damp(rs,N,b,q)/vu),a*s1,r) for a,b in zip(slabs,slabs[1:]))+tailexp(sqrtlo(N)/25,2*s1,r)+2*tailexp(sqrtlo(N)/80,8*s1,r) for r in (0,2)]
 reference=tailgauss(amin/2,s0,2)+I(amin/2,4)/(12*N*vl)
 return lo(gaussian-error-tails[1]-reference),hi(I(d,0)+tails[0]),A,B

def run(start,end,ucells,ncells,ilo,ihi,S,q,one_sided=1):
 Ns=[];cur=start
 while cur<end:
  nxt=min(end,cur+max(1,cur//ncells));Ns.append((cur,nxt));cur=nxt
 worst=None;maxupper=F(0);count=0;t0=time.time();failed=0
 for i in range(ilo,ihi):
  a=F(ucells+i,2*ucells);b=F(ucells+i+1,2*ucells)
  for N,U in Ns:
   l,u,A,B=verify(a,b,N,U,F(S),q,one_sided);count+=1
   if worst is None or l<worst[0]:worst=(l,i,N,U,A,B)
   maxupper=max(maxupper,u)
   if l<=0 or u>3:failed+=1
  if i%16==0:print('progress',i,count,float(worst[0]),round(time.time()-t0,1),flush=True)
 print('RESULT',count,'failed',failed,'worst',str(worst[0]),float(worst[0]),worst[1:4],'A,B',float(worst[4]),float(worst[5]),'maxupper',str(maxupper),float(maxupper),'seconds',round(time.time()-t0,1),flush=True);return not failed
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))
```

## Remaining proof obligations

1. Finish the Lean source-law/centered-bit equality (#322/#325/#327), including the normalization and actual conditional mean and variance. The present new Lean candidate only instantiates signs and the shifted rotated lower bound on the literal dyadic list.
2. Derive and integrate the positive-part moment payment under that same finite joint law; instantiate the stronger #329 Taylor costs and exact retained damping, and certify the Gaussian and tail integral estimates for the actual law.
3. Kernel-replay every interval enclosure and acceptance (not just soundness of a checker), or replace that calculation by a uniform analytic proof. Python arithmetic is not a proof oracle.
4. Join the entire outer regime to the shoulder and large-N/medium-tilt/large-tilt regimes, including exact shifted-saddle existence and all remaining rows. Do not use a q=0 certificate to claim q>0.

Local environment did not contain Lean/lake/gh and could not resolve github.com for a checkout. Consequently the mandatory local research verifier could not run; this is a draft for independent CI review, not a declaration of a successful kernel proof. The mathematical argument, exact external computation, and uncompiled Lean candidate are distinct. Claim #194 is released with this partial result.
