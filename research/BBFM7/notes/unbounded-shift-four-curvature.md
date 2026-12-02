# Unbounded effective-count signed source curvature at shift four

Root #1; task #314; claim 7300944497. Refs #292, #322, #325,
#329, #334, #339, #344, #350, #352, #354. This is a mathematical
source-specific certificate candidate, not a kernel-replayed terminal
theorem. Base pinned #292 (60e9350f6ed9461e51e9a2a73148423f2acfbe94,
Research 46556041934 success).

## Result and precise scope

For the original P=numB(2m), q=0, 0<lambda<=1/8, N=m*lambda>=400,
let V and mu be the finite literal reference variance and mean as in
#354, k=mu-4/lambda an integer >=1, and
h_j=P[j]*exp(-lambda*j)/P(exp(-lambda)). The following signed-source
lower bound follows mathematically from the analytic derivation in
#354 and the new uniform certificate below:

    pi V^(3/2) (2 h_k-h_(k-1)-h_(k+1))
       >= 4337869584017696777 / 25000000000000000000 > 17/100.

No upper bound on N, dyadic depth, or m. In particular this overlaps
#322 at N=400 with exactly the same saddle and extends that small-tilt
candidate to infinity. This is not a statement for root-deleted
polynomials or moderate/large tilts, nor is it yet verified in Lean.
The finite candidates #344/#354, #335, #329 and #322 cover N=128..400
with the same saddle; their own formal certificates are still required.

## 1. Remove the dependence on an upper N by interpolation

Use the same literal normalized path law throughout, as in #325/#354.
Write t_i=lambda*2^i, p_i=1/(1+exp(t_i)), v_i=p_i(1-p_i), and
Q_i=||p_i*l_i||_2. The kernel-verified #292 yields

    Q_i <= C_i = min(7/4, 7/8+(45/32)exp(-t_i/2)+(1/2)exp(-t_i)).
    E[p_i*l_i] <= min(C_i,3/2).

The latter also uses Cauchy--Schwarz under the normalized law.
The literal capacity gives Q_i<=p_i*N/t_i (no approximation of
floors). If x>=0, x<=A*N, x<=C, N>=N0>0, then multiply the two
caps to obtain x^2<=A*C*N, so

    x/sqrt(N) <= min(C/sqrt(N0),sqrt(A*C)).

Apply with A=p_i/t_i and x=Q_i (and separately the first moment).
The new Lean candidate actual_normalized_scaled_lag formalizes
this using #292, with exact capacity instead of its looser z_i
capacity. No independence, no N-interval upper endpoint.

For displacement a_i=2t_i(p_i-p_(2i)), where p_(2i) means p(2*t_i),
we have a_i<=2t_i*p_i and

    a_i ||l_i||_2 / sqrt(N)
      <= min(a_i*C_i/(p_i*sqrt(N0)),
             a_i*sqrt(C_i/(p_i*t_i)),
             2*t_i*C_i/sqrt(N0),
             3*sqrt(t_i*exp(-t_i))).

The last term follows C_i<2 and p_i<=exp(-t_i). The same formula
for the first moment uses min(C_i,3/2).
This is the key replacement for the N_upper/t_lower coarse caps
in the finite #344/#354 checker. It also gives a summable bound
on every omitted coarse level: beyond relative level 6 the first
t is in [64,128]. The ratio of successive sqrt(t exp(-t)) terms
is sqrt(2) exp(-t/2)<1/2. Thus their sum including factor 3 is at
most 6 sqrt(128) exp(-32)<10^-8. This pad is UNIFORM in N, unlike
a bound proportional to N exp(-64).

## 2. Signed deficit, not monotone-square substitution

As in #354 take pivot u in [1/2,1], relative strides t=u*2^j,
and X=sum a_j*l_j. For each cut h=1,2,3,4 retain the low portion
j=-12..h. The actual conditional excess is tail-dominated by a
geometric with ratio 1-2v_i, conditional on every prior choice.
Sequential coupling gives independent UNTRUNCATED comparison
geometrics with the outward upper ratios rho_j; only these
comparison variables are independent. The actual lags are not.
In the retained range, propagate
l_j <= (l_(j-1)+1)/2+e_j. In each pivot box define

    Z = sum A_j + sum G_i * sum_(j>=i through h) A_j/2^(j-i),

where A_j is an upper bound on a_j, G_i has ratio rho_i.
For absent fine levels use l=e=0. The low displacement is bounded
by Z plus a predecessor remainder whose L2 is at most
8 sum A_j/2^(j+13) since the preceding t<=1/8192 and
||l||_2<=8. Include the omitted finer displacement by
a_j<=t_j^2/2 and ||l_j||_2<=8, giving the additional
4/(3*4096^2). No unbounded omitted-level assumption.

Use the exact independent comparison means rho/(1-rho), variances
rho/(1-rho)^2. For S=4, the endpoint identity for 0<=Y<=Z is

    (Y-S)^2 <= S^2 + max(0,Z*(Z-2*S)).

Use max(0,z)=(z+abs z)/2 and Cauchy--Schwarz to bound its expectation
by S^2+(E Z^2-2S E Z+sqrt(E Z^2 E(Z-2S)^2))/2.
The positive-part bounds are
E(Y-S)_+ <= (E Z-S+||Z-S||_2)/2 and
||(Y-S)_+||_2 <= ||Z-S||_2. Apply to Y=min(actual low X,Z);
pay the predecessor/fine remainder by Minkowski and the
remaining high displacement using section 1. Divide by sqrt(N0)
only for the N-independent low comparison payments; high payments
are already divided by sqrt(N). Take the minimum over cuts
separately. The resulting A,An,Ap bound respectively
||X-S||_2/sqrt(N), E(X-S)_+/sqrt(N), ||(X-S)_+||_2/sqrt(N).
No equality of actual and comparison moments is asserted.

## 3. Uniform variance and angle budgets

Keep the variance interval and Taylor coefficient construction of
#354 with every lower floor using N0, since
floor(N/t)/N >= 1/t-1/N0. The upper floors use 1/t. For the
positive variance shift D now use the normalized quantity
sum t^2*(4v(2t)-2v(t))_+ E l/N, paying each E l/N by
min(1/t,3/(2p*N0)). Beyond j=6 the variance shift is nonpositive:
v(2t)/v(t) <= 4 exp(-t) < 1/2 for t>=64. Thus the inherited
fine positive shift pad 10^-5/N0 suffices. All reference and
Taylor tail pads from #354 apply for every N by the upper floor
bound, not the finite upper endpoint. If vl <= lambda^2 V/N <= vu,
the #344 supporting plane with deterministic a_min>=16/25
gives normalized full Gaussian curvature at least

    sqrt(pi/2)*(1 - 3D/(2vl) - 13 A^2/(5vl)).

For each angular group use exactly the nonnegative original and
merged lower bounds o,g of #344/#354. With beta=theta/lambda,
s=theta sqrt(V), the group reserve is at least beta^2*t^2/2
times [m_i min(o,g)+(m_i-l_i)(o-g)_+].
The deterministic coefficient of s^2, including omissions, is
bounded below by damp(gs,N0,k,vu) exactly as in #344.
For s>=a>=0, beta^2>=s^2/(N vu), hence the additional original
group exponent c*m_i is at least

    a^2*t_lower*(o-g)_+*(1-t_upper/N0)/(2vu).

The actual fraction E l_i/m_i is at most
min(1,3/(2p_lower*(N0/t_upper-1))). Use the convex exponential
chord with these two bounds, raising the exponent to twice its
value for the square. Take the minimum of single-level rewards,
never their product. This is reward_s. Cauchy--Schwarz controls
the adverse sine term even under dependence.

## 4. Fixed s slabs, no truncation in N

Set smin to a rational lower square-root enclosure of N0*vl.
Then beta=s/(lambda sqrt(V))<=s/smin for every N>=N0.
For the signed low arc beta<=B=9/32 use fixed s slabs
[i*B*smin/8,(i+1)*B*smin/8], i=0..7, and a FINAL HALF-LINE
[B*smin,infinity). In a finite slab use groups selected for
beta<=min(B,(i+1)*B/8), and in the last half-line use B.
Intersecting each slab with the actual arc can only reduce the
nonnegative error payments. All integrals thus use fixed real
intervals or explicit half-lines, unlike the moving upper
endpoints in #344. The positive phase is at most 9/8 and the
adverse part is at most beta*(X-S)_+. The normalized error is

    B4*e6/(24*vl^2*N0)
    +B3^2*e8/(72*vl^3*N0)
    +B3*ep/(6*vl^2*sqrt(N0)),

with ep using the normalized An,Ap above and reward_s at
the lower s endpoint. For beta in [B,2] bound the actual
tail by the same angular groups on fixed s slabs beginning
B*smin up to 2*smin and another final half-line with groups(2).
The beta>=2 and theta>=1 tails are bounded by the #354 linear
exponential payments with N0 and respective lower limits
2*smin and 8*smin; these cover even arbitrarily large s.
The Gaussian tail uses groups without angular clipping,
reward_s at B*smin and a_min/2. The lattice correction uses
V>=64*vl*N0 and the absolute Gaussian envelope. These are the
only integration extensions, all of nonnegative costs; there
is no assumption that curvature itself is monotone in N.

## 5. Exact external replay

The reproducer below uses the exact Fraction primitives of
#344/#354 (pinned c376747b4ca246d3439207fd048f51b70b8fe15e) and the
new normalized checker. Save the fenced block and run
python3 unbounded-shift-four.py 400 128. The local run used identical
active functions (unused capped-geometric primitives omitted) and
printed:

    RESULT 400 128 accepted 128 bad [] minimum 4337869584017696777/25000000000000000000 (Fraction(181, 256), Fraction(91, 128)) seconds 28.32
    DETAIL (Fraction(49886076598148251993, 100000000000000000000), Fraction(32531816332672246067, 100000000000000000000), Fraction(23901907010181, 20000000000000000000), Fraction(2662419870167913, 100000000000000000000), Fraction(11309801715798485113, 20000000000000000000), Fraction(11176972828787909391, 25000000000000000000), Fraction(984112613963654693, 2000000000000000000), Fraction(6518730279939585507, 10000000000000000000))

Exit 0, exact closed pivot cover [1/2,1] of length 1/2,
128 accepted cells and zero failed cells. All acceptance decisions
are rational, with outward-rounded exponential/square-root
enclosures. Each cell represents the ENTIRE half-line N>=400.
This supplies a candidate source-level mathematical positivity
statement for the remaining unbounded small-tilt range; it does
not by itself constitute Lean verification.

## 6. Evidence boundary

The source-specific Lean interpolation lemma is new and uncompiled
locally. This is stacked on verified #292 so the new module does
not inherit the presently failed #354 Gaussian elaboration.
Local Lean/Lake/gh are absent and direct git DNS fails; mandatory
local verifier could not run. The independent Research CI must
check the exact head. The exact-source Gaussian integral repair,
outward interval lemmas, all 128-cell replay and the finite 2651
cells and other ranges still require kernel transport. Keep
#314/#1 open; do not claim RevisedConjecture7 or close the root.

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


# All subsequent quantities are for every N >= N0, not for a box of N.
def reward_s(gs,N0,s,power,vu):
 ans=F(1)
 for r,o,g in gs:
  diff=max(F(0),o-g)
  if not diff:continue
  m0=N0/r['tu']-1
  assert m0>0
  frac=F(1) if r['pl']==0 else min(F(1),hi(F(3,2)/(r['pl']*m0)))
  e=ex(power*s*s*r['tl']*diff*(1-r['tu']/N0)/(2*vu))[1]
  ans=min(ans,hi(e+(1-e)*frac))
 return ans

def coarse_norm(r,N0,first):
 C=min(F(7,4),F(7,8)+F(45,32)*ex(r['tl']/2)[1]+F(1,2)*ex(r['tl'])[1])
 if first:C=min(C,F(3,2))
 ans=min(hi(2*r['tu']*C/sqrtlo(N0)),hi(3*sqrthi(r['tu']*ex(r['tl'])[1])))
 if r['pl']>0:
  ans=min(ans,hi(r['ac']*C/(r['pl']*sqrtlo(N0))),hi(r['ac']*sqrthi(C/(r['pl']*r['tl']))))
 return ans

def normalized_dominator(rs,N0,cut,S):
 selected=[r for r in rs if r['j']<=cut]
 ml=mh=sum(r['ac'] for r in selected);var=F(0)
 for i,r in enumerate(selected):
  c=sum(s['ac']*F(1,2)**j for j,s in enumerate(selected[i:]))
  rho=r['r'];assert 0<=rho<1
  ml+=lo(c*rho/(1-rho));mh+=hi(c*rho/(1-rho));var+=hi(c*c*rho/(1-rho)**2)
 e2=hi(var+mh*mh);d2=hi(var+max((ml-2*S)**2,(mh-2*S)**2));cross=hi(var+max((ml-S)**2,(mh-S)**2)-S*S)
 A2=hi(S*S+(cross+sqrthi(e2*d2))/2)
 Ap=sqrthi(var+max((ml-S)**2,(mh-S)**2))
 fine=F(4,3*4096**2)+8*sum(r['ac']*F(1,2)**(r['j']+13) for r in selected)
 high=F(1,10**8)+sum(coarse_norm(r,N0,False) for r in rs if r['j']>cut)
 high1=F(1,10**8)+sum(coarse_norm(r,N0,True) for r in rs if r['j']>cut)
 rt=sqrtlo(N0)
 return (hi((sqrthi(A2)+fine)/rt+high),hi((max(F(0),(mh-S+Ap)/2)+fine)/rt+high1),hi((Ap+fine)/rt+high))

def verify_unbounded(a,b,N0=F(400),S=F(4),B=F(9,32),cuts=8,step=16):
 rs=[dict(x) for x in rows(a,b)]
 vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/N0)) for r in rs if r['j']>=-3)
 vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
 if not (vl>1 and vu<F(25,16)):return F(-100),None
 g0=groups(rs);amin=lo(2*damp(g0,N0,0,vu))
 if amin<F(16,25):return F(-101),None
 B3=sum(r['b3'] for r in rs)+F(1,10**6);B4=sum(r['b4'] for r in rs)+F(1,10**6)
 D=F(1,10**5)/N0
 for r in rs:
  if r['vd']:
   cap=1/r['tl']
   if r['pl']>0:cap=min(cap,F(3,2)/(r['pl']*N0))
   D+=hi(r['vd']*cap)
 bounds=[normalized_dominator(rs,N0,cut,S) for cut in range(1,5)]
 A=min(x[0] for x in bounds);An=min(x[1] for x in bounds);Ap=min(x[2] for x in bounds)
 base=1-F(3,2)*D/vl-F(13,5)*A*A/vl
 if base<=0:return F(-102),None
 G=lo(F(1253,1000)*base)
 smin=sqrtlo(N0*vl);s0=B*smin
 e6=e8=ep=F(0)
 for i in range(cuts+1):
  al=B*F(i,cuts);bu=min(B,B*F(i+1,cuts));gs=groups(rs,bu);d=damp(gs,N0,2,vu)
  if d<=0:return F(-103),None
  aa=al*smin;bb=bu*smin;w=reward_s(gs,N0,aa,1,vu);w2=reward_s(gs,N0,aa,2,vu)
  cc=arc(d,aa,bb,6) if i<cuts else tail(d,aa,6,True)
  c8=arc(d,aa,bb,8) if i<cuts else tail(d,aa,8,True)
  e6+=hi(w*cc);e8+=hi(w*c8);ep+=hi(min(An,Ap*sqrthi(w2))*cc)
 d=damp(groups(rs,B),N0,2,vu)
 e6=min(e6,I(d,6));e8=min(e8,I(d,8));ep=min(ep,hi(An*I(d,6)))
 error=hi(B4*e6/(24*vl*vl*N0)+B3*B3*e8/(72*vl**3*N0)+B3*ep/(6*vl*vl*sqrtlo(N0)))
 slabs=[B]+[F(i,step) for i in range(1,2*step+1) if F(i,step)>B]
 t2=F(0)
 for i,al in enumerate(slabs):
  bu=slabs[i+1] if i+1<len(slabs) else F(2)
  gs=groups(rs,bu);dd=damp(gs,N0,0,vu)
  if dd<=0:return F(-104),None
  aa=al*smin;bb=bu*smin
  cc=arc(dd,aa,bb,2) if i+1<len(slabs) else tail(dd,aa,2,True)
  t2+=hi(reward_s(gs,N0,aa,1,vu)*cc)
 t2+=tailexp(sqrtlo(N0)/25,2*smin,2)+2*tailexp(sqrtlo(N0)/80,8*smin,2)
 ref=hi(reward_s(g0,N0,s0,1,vu)*tail(amin/2,s0,2,True)+I(amin/2,4)/(768*N0*vl))
 return lo(G-error-t2-ref),(G,error,t2,ref,A,An,Ap,amin)

def run_unbounded(N0=400,ucells=128):
 worst=None;bad=[];t0=time.time();area=F(0)
 for i in range(ucells):
  a,b=F(ucells+i,2*ucells),F(ucells+i+1,2*ucells)
  l,ds=verify_unbounded(a,b,F(N0));area+=b-a
  if worst is None or l<worst[0]:worst=(l,a,b,ds)
  if l<=0:bad.append((i,l))
 assert area==F(1,2)
 print('RESULT',N0,ucells,'accepted',ucells-len(bad),'bad',bad,'minimum',worst[0],worst[1:3],'seconds',round(time.time()-t0,2),flush=True)
 print('DETAIL',worst[3],flush=True)
 return not bad
if __name__=='__main__':sys.exit(not run_unbounded(*map(int,sys.argv[1:])))

```
