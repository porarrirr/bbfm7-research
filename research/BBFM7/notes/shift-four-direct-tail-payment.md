# Direct truncated-geometric signed-deficit payment and four-band curvature certificate

Root #1, task #314, claim 7302622984. Original source only, q=0, shift four.
Base #354 exact successful head d7914d5e334f289f1d1854edf50fd321609ed2cf,
Research 46579110039. Reuse the mathematical signed-arc comparison in
#354 and normalized fixed-s slabs in #359. No source-law independence,
prior-row LC/PC, upper bound on row size, or finite scan of integer rows.

## Result, evidence boundary

For P=numB(2m), 0<lambda<=1/8, N=m lambda in [128,400], k=mu-4/lambda an
integer >=1, V the literal finite reference variance, and
h_j=P[j] exp(-lambda*j)/P(exp(-lambda)), the new mathematical certificate gives

    pi V^(3/2) (2 h_k-h_(k-1)-h_(k+1))
      >= 164419054908363537/100000000000000000000 > 1/1000.

This replaces four different finite-range numerical methods and their
14,397 combined reported accepted boxes (#354 2651, #335 1762, #329
2304, #322 7680) by ONE budget construction and just 192 boxes in four
N bands. Every box covers a continuous rectangle, not a sample.
The #359 128-cell unbounded certificate covers N>=400 with the
identical saddle, yielding 320 boxes/cells as a mathematical candidate
for the entire N>=128 domain. The cost of a new box is different (it
contains integer convolution); the count is not a claim of 75x kernel
runtime improvement. No new upper endpoint or saddle shift introduced.

Executed exact rational computations (all batches of 16 exit 0):
| N band | pivot cells | minimum exact lower bound |
| --- | ---: | --- |
| 128..144 | 64 | 164419054908363537/100000000000000000000 |
| 144..192 | 64 | 8528960317942428511/100000000000000000000 |
| 192..320 | 32 | 322495607023386801/1562500000000000000 |
| 320..400 | 32 | 3605647366878909007/6250000000000000000 |

192 accepted, 0 rejected, exact closed pivot covers [1/2,1], adjacent
closed N bands overlap at endpoints. Worst box u=[11/16,89/128],
N=[128,144]. At that box G=442061135250869621/625000000000000000,
Taylor payment=6856985164025869789/12500000000000000000,
actual outside payment=11463753515909238771/100000000000000000000,
Gaussian tail/lattice payment=212286387855728937/5000000000000000000.
All four are outward enclosures, not floating acceptance tests.
The reserve checks described in section 3 were separately executed
on the same 192 rectangles; the reproducer combines the two runs.

This is an external exact arithmetic certificate with a mathematical
source derivation, not a Lean-accepted curvature theorem. The new Lean
module formalizes candidate likelihood-ratio and actual-excess product
transport, and fine group equality; interval soundness, independent
product arithmetic, integrated budgets and full kernel replay remain.
Do not close #314/#1.

## 1. Stronger finite conditional comparison

Write t_j=u*2^j, p(t)=1/(1+exp(t)), v=p(1-p), m_j=floor(N/t_j),
l_j=m_j-j_j for the actual selected prefix path.
The actual conditional excess e_j above the smallest feasible lag has
weights w_i supported on [0,K_actual] with w_(i+1)<=rho*w_i,
rho=1-2v(t_j), by SourcePathKernel.excessWeight_step (#292/#354).
For any K>=K_actual and R>=rho, compare with q_i=R^i on 0..K,
where 0<R<1. Extend w by zeros; then for i<=j,
w_j q_i<=w_i q_j by iterating the one-step ratio bound.

For every increasing f, symmetrize the difference of normalized sums:
    2 ((sum w_i f_i)(sum q_i)-(sum q_i f_i)(sum w_i))
      = sum_(i,j) (w_i q_j-w_j q_i)(f_i-f_j) <=0.
This proves stochastic ordering by the *normalized truncated geometric*
Pr(G=i)=R^i/(sum_(j=0)^K R^j), not the clipped infinite geometric
which concentrates its remaining probability at K. The argument applies
under every actual prior history. A backwards induction for any
coordinatewise increasing payoff of the whole excess sequence now
replaces each conditional law by this fixed comparison kernel; its
future expectation remains increasing in each already fixed excess.
The comparison product may be independent; actual lags need not be.

Candidate Lean endpoints in BBFM7TruncatedGeometricComparison:
weighted_lr_compare, actual_conditional_excess_le,
actualExcessJoint_eq, literal_joint_excess_product_le.
The last endpoint is stated on the actual normalized jointExpect
rather than an abstract assumed stochastic model. Its remaining
R and K inputs are deterministic outward bounds.

## 2. Direct signed-square payoff; exact integer convolution

In a rectangle u in [a,b], N in [N0,U], use #354/#359's interval
enclosures A_j >= 2 t_j(p(t_j)-p(2t_j)), r_j >= rho_j,
M_j=floor(U/t_lower). For selected j=-12..h, h=2 or 3, the
literal floor transition gives l_j <= (l_(j-1)+1)/2+e_j.
Propagating gives the pointwise nonnegative displacement upper bound
for X=lambda*(mu-mu_J):
    X <= C + sum_(i=-12)^h c_i e_i + E,
    c_i=sum_(j=i)^h A_j/2^(j-i),
    C=10^-8+sum_(j>h through 6) A_j U/t_lower+sum_(j=-12)^h A_j.
Here ||E||_2 <= 4/(3*4096^2)+8 sum A_j/2^(j+13).
The predecessor lag has ||l||_2<=8 on fine t<=1/8192 by #292.
The fine omitted displacement uses a(t)<=t^2/2, geometric sum of
squared strides, and the same lag bound. Absent fine levels are
zero actual contributions; comparison variables may still be included.
Beyond j=6, a(t)l<=2U exp(-t) and t>=64, so its full dyadic tail is
<=4U exp(-64)<10^-8 for U<=400. No truncation in row size or depth.

Apply the exact conditional comparison to the nondecreasing payoffs
of C+sum c_i e_i. For M_i<=512 use the exact truncated geometric
comparison. For M_i>512 use the untruncated geometric with parameter
r_i, which stochastically dominates its finite truncation. Clip it
at 64, and pay the omitted part in L2 by memorylessness:
    ||c_i(G-64)_+||_2
      = c_i sqrt(r_i^64 * r_i(1+r_i)/(1-r_i)^2).
The finite distribution after clipping has masses (1-r)r^g for g<64,
r^64 at 64. For a finite true truncated geometric no such clipping or
remainder is necessary. Add these L2 residuals to the fine remainder.

Use grid 1/32: round C and every c_i*g upwards independently to grid
points, producing Z. Its nonnegative functions of interest are
    F2(z)=max(16,(z-4)^2), H1(z)=(z-4)_+, H2(z)=H1(z)^2.
All three are nondecreasing for z>=0 (F2 is constant for 0<=z<=8).
For Y=min(X,Z) under the comparison (or use the preceding monotone
payoff ordering directly before clipping), |Y-4|^2<=F2(Z).
The positive-part map is 1-Lipschitz, as is X->|X-4|.
Thus with residual L2 norm E0, the required bounds are
    A  = (sqrt(E F2(Z))+E0)/sqrt(N0),
    An = (E H1(Z)+E0)/sqrt(N0),
    Ap = (sqrt(E H2(Z))+E0)/sqrt(N0).
These respectively bound ||X-4||_2/sqrt(N), E(X-4)_+/sqrt(N),
||(X-4)_+||_2/sqrt(N). Take min across cuts separately.
This replaces Cauchy-Schwarz on Z(Z-8) by direct expectations of
the actual signed upper-envelope function. It also avoids replacing
coarse truncations by a deterministic capacity except for the paid
tail after the selected cut.

Integer enclosure algorithm: R=r*10^20 is integer. Starting at
L_0=H_0=10^20, update L_(g+1)=floor(L_g R/10^20),
H_(g+1)=ceil(H_g R/10^20). For truncated comparison, each upper
probability is ceil(10^9 H_g/sum L_g)/10^9. For the clipped infinite
comparison use ceil(10^9 H_g(10^20-R)/10^40)/10^9, with the
final mass upper ceil(10^9 H_64/10^20)/10^9. Sum masses mapping
to the same grid index ceil(32*c_i*g). All nonnegative.

Convolve upper coefficient arrays and round every output upwards to
multiples of 10^-9. The true probability polynomial is coefficientwise
bounded inductively because its coefficients are nonnegative. The
integer convolution uses packing into base 2^64, with an assertion
(sum a)(sum b)<2^64 before multiplication. Each convolution
coefficient is at most that product, so no digit carries; unpacking
and ceiling division by 10^9 are exact integer operations. This is
only an efficient external reproducer: a kernel implementation can
use exact polynomial coefficients or verified natural arithmetic.
No FFT, floating acceptance, unverified executable proof shortcut,
or equality of actual and independent comparator moments is used.

## 3. Discharge the deterministic reserve separately, without #398

The original certificate lower-bounds R_min/V by discarding fine
levels from R_min but including them in the upper V. This is avoidable.
For x=exp(-t) in [1/2,1], direct algebra gives
    2x(1+x)^2 >= (1+x^2)^2
since x^4<=x^3 and 2x>=1. Therefore
    min(2 v(t),4 v(2t))=2 v(t).
Every fine level j<-3 has t<=1/16 and x>=1/2. Its exact contribution
to the minimum-group variance equals its reference variance.
If Rc>=c Vc for the remaining coarse terms, Rf=Vf>=0 implies
Rf+Rc>=c(Vf+Vc) for 0<=c<=1. Thus the denominator for the reserve
ratio can omit *all* fine terms j<-3, even when actually present.
For the coarse denominator use the same upper floors/intervals
j=-3..6 and the 10^-8 coarse variance pad. Numerator lower floors
and group min remain unchanged. No #398 theorem is required.

Executed separately on all 192 rectangles, minimum outward coarse
ratios per band:
  128..144: 16511204274331673487/25000000000000000000
  144..192: 33047706001682068867/50000000000000000000
  192..320: 6328172215265527/9765625000000000
  320..400: 2028729046717045699/3125000000000000000
Every ratio exceeds 16/25. Hence the exact signed Gaussian supporting
plane in #354 applies, with G=sqrt(pi/2) times
1-3D/(2vl)-13 A^2/(5vl). The new module's fine_group_no_loss is a
candidate local algebraic step, not the finished all-box Lean proof.

For Gaussian-tail recovery do NOT multiply the stronger reserve
with the recovered-original-group reward: the latter belongs to
the old group-minimum exponent. Take the minimum of the independent
valid upper bounds from the stronger deterministic 16/25 reserve
alone and the old raw group reserve times the reward. Lattice defect
uses max(raw reserve,16/25) only without reward.

## 4. Disjoint fixed normalized frequency slabs and actual integral

Retain #354's signed Taylor costs, #359's normalized reference
variance and variance-shift sums, and the actual recovered one-level
angular reward and arbitrary-dependence Cauchy-Schwarz for its
product with the adverse positive part. Let
  s=theta sqrt(V), beta=theta/lambda, B=9/32,
  smin <= lambda sqrt(V) <= smax
from N0*vl and U*vu, using outward square roots. Within the actual
low arc beta<=B use fixed s slabs [i B smin/8,(i+1) B smin/8]
for i=0..7 plus [B smin,B smax]. The angular group bounds for
beta<=min(B,(i+1)B/8) are valid on each slab intersected with the
actual arc, as beta<=s/smin. Reward lower endpoints use s and the
same source first moment. These are disjoint slabs, not independent
overlapping moving endpoint enclosures. All integrated costs are
nonnegative, so extending each intersection to its fixed slab is
valid. The outer arc retains #359's fixed s slabs and final half-line
for beta in [B,2], followed by the proven linear exponential tails
of #354 for theta>=2 lambda and theta>=1. The Gaussian arc primitive
uses four convex secants in squared frequency (or the inherited
upper-minus-lower Mills tail difference). Everything else including
the fine/coarse Taylor/variance pads, source Fourier identity,
lattice correction and supporting plane is the mathematical
derivation of #354/#359. In particular the source integral lower
bound is exactly for the normalized second difference, not a
comparison surrogate. Arithmetic-geometric mean and detilting give
the literal coefficient LC inequality.

## 5. Reproduction and audit boundary

Save the fenced block as shift-four-tail-payment.py. Run:
    python3 shift-four-tail-payment.py 128 144 64
    python3 shift-four-tail-payment.py 144 192 64
    python3 shift-four-tail-payment.py 192 320 32
    python3 shift-four-tail-payment.py 320 400 32

Optional arguments ilo ihi specify batches of consecutive pivot
cells; the executed computations used batches of 16. The combined
reserve check was executed separately from the curvature replay,
and inserted unchanged as an assertion in the full reproducer below.
Exact interval area/coverage follows from adjacent closed bands
and adjacent closed pivot cells, and each batch checks exact length.
All arithmetic used for acceptance is Fraction or integer.
The scalar interval routines are reused from #359, with four
subdivisions in arc secants, and the new direct comparator.
The Lean module is uncompiled locally (Lean/Lake/gh missing, git DNS
failure), so check_research.py --base origin/main could not run.
Request exact-head Research CI. The new proof does not purport to
kernel-replay the 192 boxes, the #359 128 unbounded cells, or the
integrated source endpoint. The remaining work is to formalize the
outward arithmetic and distribution convolution and instantiate
the signed source integral, not further threshold reduction.

```python
from fractions import Fraction as F
from math import factorial,isqrt,comb
from functools import lru_cache
import sys,time,struct
Q=10**20
P=10**9
GRID=32

def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sqrtlo(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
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
 return min(max(F(0),hi(tail(d,a,r,True)-tail(d,b,r,False))), sum(secant(a+(b-a)*j/4,a+(b-a)*(j+1)/4) for j in range(4)))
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


def ceil(x):x=F(x);return -(-x.numerator//x.denominator)

def convolve(a,b):
 # Exact integer polynomial multiplication via base 2^64.
 assert sum(a)*sum(b)<2**64
 A=int.from_bytes(struct.pack('<'+'Q'*len(a),*a),'little')
 B=int.from_bytes(struct.pack('<'+'Q'*len(b),*b),'little')
 c=struct.unpack('<'+'Q'*(len(a)+len(b)-1),(A*B).to_bytes(8*(len(a)+len(b)-1),'little'))
 return [(x+P-1)//P for x in c]

@lru_cache(maxsize=100000)
def geom_dist(r,M,c):
 # Integer outward power bounds, then integer coefficientwise ceiling.
 assert 0<=r<1 and M>=0 and c>=0
 H=M if M<=512 else 64
 R=r*Q;assert R.denominator==1;R=int(R)
 vals=[];l=h=Q
 for g in range(H+1):
  vals.append((l,h));l,h=l*R//Q,(h*R+Q-1)//Q
 cg=c*GRID;cn,cd=cg.numerator,cg.denominator
 dist=[0]*((cn*H+cd-1)//cd+1)
 if M<=512:
  den=sum(x[0] for x in vals);assert den>0
  for g,(_,v) in enumerate(vals):dist[(cn*g+cd-1)//cd]+=(P*v+den-1)//den
  rem=F(0)
 else:
  for g,(_,v) in enumerate(vals):
   num,den=(P*v*(Q-R),Q*Q) if g<H else (P*v,Q)
   dist[(cn*g+cd-1)//cd]+=(num+den-1)//den
  rem=hi(c*sqrthi(F(vals[-1][1],Q)*r*(1+r)/(1-r)**2))
 return tuple(dist),rem

def direct_dom(rs,N,U,cut,S):
 sel=[r for r in rs if r['j']<=cut]
 K=F(1,10**8)+sum(hi(r['ac']*U/r['tl']) for r in rs if r['j']>cut)+sum(r['ac'] for r in sel)
 fine=F(4,3*4096**2)+8*sum(r['ac']*F(1,2)**(r['j']+13) for r in sel)
 d=[P]
 for i,r in enumerate(sel):
  c=sum(s['ac']*F(1,2)**j for j,s in enumerate(sel[i:]));M=int(U/r['tl'])
  q,rem=geom_dist(r['r'],M,c);fine+=rem
  d=convolve(d,q)
 base=ceil(K*GRID);ss=int(S*GRID);a2=an=ap=0
 for j,v in enumerate(d):
  x=base+j-ss
  a2+=v*max(ss*ss,x*x);an+=v*max(0,x);ap+=v*max(0,x)**2
 rt=sqrtlo(N)
 return (hi((sqrthi(F(a2,P*GRID**2))+fine)/rt),hi((F(an,P*GRID)+fine)/rt),hi((sqrthi(F(ap,P*GRID**2))+fine)/rt))

def verify(a,b,N0,U,S=F(4),B=F(9,32),cuts=8,step=16):
 rs=[dict(x) for x in rows(a,b)]
 vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/N0)) for r in rs if r['j']>=-3)
 vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
 if not (vl>1 and vu<F(25,16)):return F(-100),None
 g0=groups(rs);amin=lo(2*damp(g0,N0,0,vu))
 if amin<=0:return F(-101),None
 # Fine relative levels j<-3 have exactly zero reserve loss.
 # This separate check was executed on all 192 boxes.
 vuc=sum(hi(2*r['tu']*r['vh']) for r in rs if r['j']>=-3)+F(1,10**8)
 assert lo(2*damp(g0,N0,0,vuc))>=F(16,25)
 B3=sum(r['b3'] for r in rs)+F(1,10**6);B4=sum(r['b4'] for r in rs)+F(1,10**6)
 D=F(1,10**5)/N0
 for r in rs:
  if r['vd']:
   cap=1/r['tl']
   if r['pl']>0:cap=min(cap,F(3,2)/(r['pl']*N0))
   D+=hi(r['vd']*cap)
 bounds=[direct_dom(rs,N0,U,cut,S) for cut in (2,3)]
 A=min(x[0] for x in bounds);An=min(x[1] for x in bounds);Ap=min(x[2] for x in bounds)
 base=1-F(3,2)*D/vl-F(13,5)*A*A/vl
 if base<=0:return F(-102),None
 G=lo(F(1253,1000)*base)
 smin=sqrtlo(N0*vl);smax=sqrthi(U*vu);s0=B*smin
 e6=e8=ep=F(0)
 for i in range(cuts+1):
  al=B*F(i,cuts);bu=min(B,B*F(i+1,cuts));gs=groups(rs,bu);d=damp(gs,N0,2,vu)
  if d<=0:return F(-103),None
  aa=al*smin;bb=bu*smin if i<cuts else B*smax;w=reward_s(gs,N0,aa,1,vu);w2=reward_s(gs,N0,aa,2,vu)
  cc=arc(d,aa,bb,6);c8=arc(d,aa,bb,8)
  e6+=hi(w*cc);e8+=hi(w*c8);ep+=hi(min(An,Ap*sqrthi(w2))*cc)
 d=damp(groups(rs,B),N0,2,vu)
 e6=min(e6,arc(d,F(0),B*smax,6));e8=min(e8,arc(d,F(0),B*smax,8));ep=min(ep,hi(An*arc(d,F(0),B*smax,6)))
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
 ref=hi(min(tail(F(8,25),s0,2,True),reward_s(g0,N0,s0,1,vu)*tail(amin/2,s0,2,True))+I(max(amin,F(16,25))/2,4)/(768*N0*vl))
 return lo(G-error-t2-ref),(G,error,t2,ref,A,An,Ap,amin)

def run(N,U,n=128,ilo=0,ihi=None):
 if ihi is None:ihi=n
 worst=None;bad=[];t=time.time();leaves=[]
 for i in range(ilo,ihi):
  a,b=F(n+i,2*n),F(n+i+1,2*n)
  v,ds=verify(a,b,F(N),F(U));leaves.append((a,b,v))
  if worst is None or v<worst[0]:worst=(v,a,b,ds)
  if v<=0:bad.append((a,b,v))
 assert sum(b-a for a,b,v in leaves)==F(ihi-ilo,2*n)
 print('RESULT',N,U,n,ilo,ihi,'accepted',len(leaves)-len(bad),'bad',bad,'minimum',worst[0],float(worst[0]),worst[1:3], 'detail',worst[3], 'seconds',round(time.time()-t,2),flush=True)
 return not bad
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))

```
