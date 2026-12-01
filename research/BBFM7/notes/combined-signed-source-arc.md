# Combined one-sided actual-source arc curvature: effective count 160

Refs #1, #194, #314, #149, #303, #307, #317, #318, #322, #325, #326, #327, #328, #329, #334, #335, #339. Claim 7299908572. Base #307 head 45f286bac1e24e58e47402fb8acfb3ec8d91ac00; reuse byte-identical exact inversion from #318 head 53e4a06ce6b335e99fd8fab86f6a003afdd86dc5, blob 52437ba2686d80dee95645af2f0e400724524677, Research run 46564357408 success. No claim that the newer one-sided or signed Bernoulli branches are kernel-verified.

## Mathematical scope and actual path law

Let P=numB(2m), q=0 (no root deletion), z=exp(-lambda), L=1/lambda, N=m*lambda, 0<lambda<=1/8, 160<=N<=208, and k=mu-4L integral, with the same reference mu,V as #149/#322/#329. Use the actual conditional joint distribution of dyadic paths (not independent actual lag coordinates). Its conditional centered Bernoulli product has original or merged strides w and tilt p=1/(1+exp(lambda*w)); the phase is phi=beta*(4-X) with X=lambda*(mu-mu_J)>=0 and beta=theta*L. The actual normalized tilted coefficient is h_j=P[j]z^j/P(z). Set s=theta*sqrt(V), and let F(s) be the real shifted normalized characteristic, G(s)=E[exp(-a_J*s^2/2) cos(b_J*s)], a_J=V_J/V and b_J=(mu_J-k)/sqrt(V).

The signed first imaginary term of each path is nonpositive before rotation for beta<=1/4. For x=lambda*w>=0, t=beta*x, p=(1+exp x)^(-1), we have pt<=1/4 since x*exp(-x)<=1. For t<=1, both cosine arguments in the centered factor have absolute value <=1, giving nonnegative real part. For t>1, x>4, p<=1/3 and cos(pt)>=1/2, again giving nonnegative real part. Its imaginary derivative in t is -2p(1-p)sin(t/2)sin((1-2p)t/2), nonpositive on [0,4]. For t>=4, sin(pt)>=pt/2 and 1-p>=1/2 give Im f<=p-(1-p)pt/2<=0. This handles all actual dyadic strides, including merged ones. Concurrent #334/#339 derive the same sign mechanism; do not duplicate their telescope modules.

Using the retained two-omission complex telescope, the signed first-order term can only harm curvature by D*T*max(0,-sin phi) where D bounds retained damping, T bounds the sum of imaginary costs, and the pair remainder is charged once by D*T^2/2. Since phi<=1 on the low arc, max(0,-sin phi)<=min(1,beta*(X-4)_+). Write A>=||X-4||_2 for the original Gaussian mixture payment and B>=E[(X-4)_+] for the adverse cross term. The #149/#322 domination X<=Z+R, ||R||_2<=1/40, gives B <= (mh-4+sqrt(var+max((ml-4)^2,(mh-4)^2)))/2+1/40 for a mean interval [ml,mh] and variance upper bound var of the independent capped-geometric dominating variables Z. This uses Cauchy-Schwarz on Z only, not independence of the actual lags. Take the minimum with A and over the four cutoffs.

## Integrated budget

Use #329's signed costs B3,B4 and #335's sharper angular reserve. On a low beta slab with damping exp(-d*s^2), the actual one-sided error F>=G-E satisfies
    E <= exp(-d*s^2) [c4*s^4+c6*s^6+min(cphase*s^4,cclip*s^3)]
where c4=B4/(24*v_l^2*N), c6=B3^2/(72*v_l^3*N), cphase=B*B3/(6*v_l^2*N), cclip=B3/(6*(v_l*N)^(3/2)). The same actual probability law underlies all quantities; a_J,b_J are retained in G. The signed Gaussian mixture lower bound from #322 uses A, not B.

The actual lattice multiplier M=2V(1-cos(s/sqrt(V))) is nonnegative, <=s^2, and s^2-M<=s^4/(12V). For F>=G-E and E>=0, the signed product inequality is
    M*F >= s^2*G - s^2*E - (s^2-M)*|G|
           >= s^2*G - s^2*E - s^4/(12V)*|G|.
No absolute F-G assumption is needed and no sign of G is assumed. The new Lean candidate SignedSourceArc.source_arc_lower integrates this pointwise statement on the actual low arc, adds the signed remaining arc, and uses ExactFourier.scaled_curve_integral for the literal polynomial. It is an analytic transport theorem with phase/tail premises, not a claim those premises or the certificate are yet Lean-proved.

Since V>=v_l*N/lambda^2>=64*v_l*N, the lattice defect payment is I_(amin/2)(4)/(768*v_l*N). The Gaussian tail beyond the low cutoff is bounded using T2(amin/2,s0). Integrate low error on four beta slabs [i/16,(i+1)/16], i=0..3, using the smaller of cphase*J6 and cclip*J5 on each enlarged s interval. Also use the whole low-arc bound with the truncated moments from #329 and take the minimum of the two valid upper bounds. The conditional phase and variance contribution is not double-counted.

Use the sharper sin lower polynomial 1-x^2/6+x^4/120-x^6/5040 on [0,2], and per omitted factor at most 9*beta^2/32, from #335. The actual outer slabs [i/8,(i+1)/8], i=2..15, pay finite Gaussian integrals from a*sqrt(N_lower*v_l) to b*sqrt(N_upper*v_u) using the damping at upper beta b. For J_r(d;a,b), use T_r^upper(d,a)-T_r^lower(d,b) and Mills/recurrence from #335. The beta>=2 and theta>=1 tails remain the conservative linear-exponential #329 bounds. All omitted-level bounds in #149/#322 remain valid: relative levels -3..6 exist because lambda<=1/8 and t_6<=64<N; m/w>=N>=160 on the chosen outer-arc group, so m_i-2>=7m/(8w); high omitted-level paddings for N<=400 still apply. The geometric branch K>=4096 chooses the untruncated dominator, as permitted in #149. No approximation of a capped lower moment by an uncapped one is claimed.

The lower budget targets the literal normalized signed curvature pi*V^(3/2)*(2h_k-h_(k-1)-h_(k+1)). If positive, AM-GM yields h_k^2>=h_(k-1)h_(k+1) and the positive tilt cancels. No density bound is needed for this direct source conclusion; the diagnostic also checks density<=3. For the entire new interval the proposed sufficient budgets are positive by the external continuous-box comparisons below. At N=208 the saddle and all definitions match #335, whose 208..228 extension joins #329 at 228 and #322 at 264. This is not a proof of the other tilt regimes, core/deleted-root families, row cutoff 2048, or the terminal theorem.

## Executed external exact arithmetic

The first coarse run on 160..184 had 31 failing boxes, not counterexamples to LC. Bisect u on failing boxes up to depth 3. All accepted children cover the corresponding closed parent. Exact executed batches, using Fraction comparisons and outward rounding (floats display only):

- 160..184, u indices 0..15: 192 boxes pass, minimum 6678533964592630021/50000000000000000000.
- 160..184, u indices 16..39: 298 accepted leaves, 10 splits, no failing leaves, minimum 66985691322852647/100000000000000000000.
- 160..184, u indices 40..63: 309 accepted leaves, 21 splits, no failing leaves, minimum 20154901847811761/50000000000000000000.
- 184..208, u indices 0..15: 160 boxes pass, minimum 3471258250753298353/12500000000000000000.
- 184..208, u indices 16..63: 480 boxes pass, minimum 7673256292965778843/50000000000000000000.

Total: 1439 accepted closed boxes, worst lower >0.000403, density upper <1.6. The external arithmetic is not a Lean oracle. The combined evaluator below is reconstructed from the executed version and #329; original local combined.py SHA256 61d87072cbea4d0470bc7da747d5ae206430b57f228ac0ac5c24c9fed57d1e02 (whitespace/comment differences in the reconstructed listing possible). Adaptive script SHA256 fc295ef0f1e70b212c0cbf0662b4779f1f1fecbacd8ee822f8ae6c15586c321c.

Save as combined.py and adaptive.py, and reproduce:
    python combined.py 160 184 64 64 0 16 4 0
    python adaptive.py 160 184 16 40
    python adaptive.py 160 184 40 64
    python combined.py 184 208 64 64 0 16 4 0
    python combined.py 184 208 64 64 16 64 4 0

## Remaining proof obligations

Local Lean/Lake/gh absent, direct Git DNS failed; pinned local check_research.py not run. The actual path-bit identities, signed costs, domination, one-sided list instantiation, finite arc and Gaussian integral evaluation, and the full parameter-box replay require kernel verification. #334/#339 are concurrent mathematical candidates, and their own CI must be checked. No protected changes, axioms, placeholders or native shortcuts. Draft only; do not close #1 or #194. The precise next step is to discharge the phase and tail hypotheses of source_arc_lower for actual P using #325/#327/#339, then replay the rational inequalities and connect to the other verified coverage theorems.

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
def tl(d,a,r,upper):
 if a==0:
  if r==0:return hi(F(887,1000)/sqrtlo(d)) if upper else lo(F(886,1000)/sqrthi(d))
  if r==1:return F(1)/(2*d)
  return (hi if upper else lo)((r-1)*tl(d,a,r-2,upper)/(2*d))
 e=ex(d*a*a)[int(upper)]
 if r==0:return (hi(e/(2*d*a)) if upper else lo(a*e/(1+2*d*a*a)))
 if r==1:return (hi if upper else lo)(e/(2*d))
 return (hi if upper else lo)((a**(r-1)*e+(r-1)*tl(d,a,r-2,upper))/(2*d))
def jarc(d,a,b,r):return max(F(0),hi(tl(d,a,r,True)-tl(d,b,r,False)))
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
def poly(x):return 1-x*x/6+x**4/120-x**6/5040
def damp(rs,N,B,omit):
 ans=F(0)
 for r in rs:
  j,t,u,v,v2=r['j'],r['tl'],r['tu'],r['vl'],r['v2l']
  if j< -3 or B*u>2:continue
  m=min(2*v*poly(B*u/2)**2,4*v2*poly(B*u)**2)
  ans+=lo(t*m*(1-u/N)/2)
 return ans-F(9*omit,32*N)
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
 gaussian=F(1253,1000)*base
 err4=hi((B*B3/6+B4/24)/(vl*vl*N));err6=hi(B3**2/(72*vl**3*N));error=err4*truncated(d,sqrthi(U*vu)/4,6)+err6*truncated(d,sqrthi(U*vu)/4,8)
 s0=sqrtlo(N*vl)/4;s1=sqrtlo(N*vl);smax=sqrthi(U*vu)
 slabs=[F(i,8) for i in range(2,17)]
 tails=[sum(jarc(lo(damp(rs,N,b,q)/vu),a*s1,b*smax,r) for a,b in zip(slabs,slabs[1:]))+tailexp(sqrtlo(N)/25,2*s1,r)+2*tailexp(sqrtlo(N)/80,8*s1,r) for r in (0,2)]
 reference=tl(amin/2,s0,2,True)+I(amin/2,4)/(768*N*vl)
 low=[F(i,16) for i in range(5)]
 c4=hi(B4/(24*vl*vl*N)); c6=err6; cphase=hi(B*B3/(6*vl*vl*N)); cclip=hi(B3/(6*vl*N*sqrtlo(vl*N)))
 part=F(0)
 for a,b in zip(low,low[1:]):
  dj=lo(damp(rs,N,b,q+2)/vu)
  j6=jarc(dj,a*s1,b*smax,6); j8=jarc(dj,a*s1,b*smax,8); j5=jarc(dj,a*s1,b*smax,5)
  part+=c4*j6+c6*j8+min(cphase*j6,cclip*j5)
 return lo(gaussian-min(error,part)-tails[1]-reference),hi(I(d,0)+tails[0]),A,B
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

```python
from combined import *

def replay(start,end,ilo,ihi,ucells=64,nstep=2):
 worst=None; upper=F(0); n=0; bad=[]; splits=0
 def check(a,b,N,U,depth):
  nonlocal worst,upper,n,splits
  l,h,A,B=verify(a,b,N,U,F(4),0)
  if l>0 and h<=3:
   n+=1;upper=max(upper,h)
   if worst is None or l<worst[0]:worst=(l,a,b,N,U,A,B)
   return
  if depth==0:
   bad.append((a,b,N,U,l));return
  splits+=1
  c=(a+b)/2
  check(a,c,N,U,depth-1);check(c,b,N,U,depth-1)
 for i in range(ilo,ihi):
  for N in range(start,end,nstep):check(F(ucells+i,2*ucells),F(ucells+i+1,2*ucells),N,min(end,N+nstep),3)
 print('RESULT',n,'failed',len(bad),'splits',splits,'min',worst,'max upper',upper,'bad first',bad[:3],flush=True)
 return not bad
if __name__=='__main__':sys.exit(not replay(*map(int,sys.argv[1:])))

```
