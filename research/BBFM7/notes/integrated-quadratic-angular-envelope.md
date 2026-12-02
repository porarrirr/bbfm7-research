# Integrated all-level quadratic angular reserve for the entire small-tilt domain

Root #1; task #314; claim 7302614897. Pinned verified #354 d7914d5e334f289f1d1854edf50fd321609ed2cf (Research 46579110039), #292 60e9350f6ed9461e51e9a2a73148423f2acfbe94 (46556041934). The four shared source/path modules have byte-identical blobs. #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 has now passed Research 46587606637 and covers N>=100000 independently; its finite-window hlow_margin is still a premise.

## Scope and new result

For original P=numB(2m), q=0, 0<lambda<=1/8, N=m*lambda>=128,
integer k=mu-4/lambda>=1, use precisely the reference mean, variance,
finite normalized law, signed Taylor bounds and source identity of
#354, with the unbounded displacement payments of #359 on N>=400.
Write h_j=exp(-lambda*j)P[j]/P(exp(-lambda)).
The new mathematical interval-certificate lower bound is

    pi V^(3/2) (2 h_k-h_(k-1)-h_(k+1))
       >= 3014267051984458701 / 50000000000000000000 > 3/50.

The same saddle and normalization are used throughout. This is a
candidate mathematical conclusion from the inherited analytic payments
and new argument below, with independently executed exact arithmetic;
it is NOT a kernel-verified source-level positivity theorem. There is
no claimed resolution of the root or #314.

The key structural improvement is to retain simultaneous original-group
reserve under the literal path measure and integrate its second-moment
envelope *inside* the Gaussian integral, in fixed normalized frequency
slabs. No increase in Taylor order, no product of marginal reward bounds,
no equality between actual lags and independent lags, and no extrapolation
from sampled rows. The old #354 finite arc error sums overlapping enlarged
s-intervals when the N box has appreciable width. The new fixed s
partition removes that loss and permits a single nonadaptive 128-cell
pivot grid on each of three broad finite N bands plus an entire half-line.

## 1. Deterministic recovered reserve and actual moments

Use the notation of #354: t_i=lambda*2^i, M_i=floor(m/2^i),
L_i the actual lag, p_i=p(t_i), v_i=p_i(1-p_i), s=theta*sqrt(V),
beta=theta/lambda, u in [1/2,1]. All relative levels -3..6 actually
exist at the stated lambda and N. On a fixed frequency slab with beta
at most B, choose the exact rational outward lower bounds o_i,g_i
for the original and merged angular group payments as in #354.
The retained exponent with at most k omissions is at least

    d*s^2 + beta^2/2 * sum t_i^2 (o_i-g_i)_+ (M_i-L_i).

Here d is the same deterministic minimum-group and omission payment as
in #354/#359. For Gaussian (rather than angular) damping use B absent,
the original/merged variance lower payments, no omissions, d=amin/2.

For a pivot box with lower count N0 and reference bound
lambda^2 V <= N*v_u, choose any subset of the selected levels with
o_i>g_i. Use deterministic rational lower coefficients

    c_i = round_down(t_i_lower*(o_i-g_i)*(1-t_i_upper/N0)/(2*v_u)) >= 0.

Indeed beta^2 >= s^2/(N*v_u) and M_i >= N/t_i-1, hence the
extra exponent is at least s^2*c_i*(1-L_i/M_i) on each selected
level. The same statement for the square of the recovered reward uses
twice the coefficient before rounding. Omitting nonnegative contributions
is always allowed.

For C=sum c_i>0 set

    Q_path=sum (c_i/C)*(L_i/M_i).

Then 0<=Q_path<=1 on every supported path, and the recovered reward is
bounded by exp(-C*s^2*(1-Q_path)). In the SAME finite normalized
jointExpect law, #292 gives

    E[p_i L_i] <= 3/2,
    ||p_i L_i||_2 <= min(7/4, 7/8+(45/32)exp(-t_i/2)+(1/2)exp(-t_i)).

The identity joint_marginal from #240/#354 transports these verified
pathExpect moments without any separate-law assumption. The capacity
and p_i>=p_lower give outward upper bounds f_i on E[L_i/M_i], and
q_i on ||L_i/M_i||_2, clipped to one. In particular, with normalized
deterministic weights alpha_i=c_i/C,

    E Q_path <= a = min(1, sum alpha_i*f_i),
    E Q_path^2 <= b = min(a, (sum alpha_i*q_i)^2).

The second inequality is finite weighted L2 triangle inequality under
the actual joint law (or expand the square and bound each cross term
by Cauchy--Schwarz); also Q_path^2<=Q_path. All a,b are rounded up.
No independence of any actual coordinate is needed.

## 2. New integrated quadratic exponential envelope

For 0<=x<=1 and y>=0, compare the nonnegative exponential Taylor
series termwise, using x^n<=x^2 for n>=2:

    exp(y*x) <= 1+y*x+(exp(y)-1-y)*x^2.

After multiplication by exp(-y), the coefficients of x and x^2
are both nonnegative (exp(y)>=1+y). Taking the actual joint
expectation and y=C*s^2 gives

    E exp(-C*s^2*(1-Q_path))
      <= b+(1-b)*exp(-C*s^2)+(a-b)*C*s^2*exp(-C*s^2).

The coefficients are nonnegative because 0<=b<=a<=1.
For exact moments a,b, the improvement over the linear secant is
(a-b)*(1-(1+y)*exp(-y))>=0. With outward upper moment envelopes,
take the minimum of the new bound, the old chord, and one. This
always remains safe. All subset choices (single levels, prefixes,
suffixes, entire selected set) are alternative upper bounds, not
products of marginal estimates.

Define J_r(d;I)=integral_I s^r exp(-d*s^2) ds on a nonnegative
interval or half-line I. Multiplying the new envelope by
s^r exp(-d*s^2) and integrating yields the exact upper payment

    b J_r(d;I) + (1-b) J_r(d+C;I) + (a-b) C J_(r+2)(d+C;I).

The first-order alternative is a J_r(d;I)+(1-a) J_r(d+C;I).
All J enclosures use the outward Gaussian integration primitives
already derived in #354/#359. This avoids both loss from evaluating
the recovered reward at the bottom of a frequency slab and the
need to certify a transcendental function of frequency pointwise
on a new grid.

For D=(X-4)_+ and recovered angular reward W(s,path) in [0,1],
let H(s)=s^6 exp(-d*s^2). By Cauchy--Schwarz in the product of
the actual finite path probability and the nonnegative weighted
frequency measure H(s)ds,

    integral_I H(s) E[D W(s)] ds
       <= min(An J_6(d;I), Ap sqrt(J_6(d;I)*J^W2_6(d;I))),

where J^W2_6 is the new integrated bound using doubled recovered
coefficients; An>=E D, Ap>=||D||_2 from #354. In the unbounded
case use D/sqrt(N), An,Ap as in #359. This is the same-law
adverse signed cubic payment, not an independence assumption.
The Gaussian outer tail and lattice-defect Gaussian moment also
use the new integrated envelope.

## 3. Fixed normalized slabs, all N

Let smin be a rational lower sqrt enclosure of N0*v_l.
Then beta<=s/smin, and actual beta<=B0=9/32 on the low arc.
Partition s by i*B0*smin/8 (i=0..8). On the eight finite slabs use
B=(i+1)*B0/8; on the final piece use B0. For finite N<=U, end
the final piece at B0*smax where smax is an upper sqrt enclosure
of U*v_u; for N>=400 without upper endpoint use the full half-line.
Intersecting with the actual arc only decreases these nonnegative
payments. This partitions the enclosing s region rather than summing
over overlapping beta-box images.

For the mid arc B0<=beta<=2, start at B0*smin, use successive
fixed boundaries i*smin/16 for i/16>B0 through 2, and the last
piece ending at 2*smax or infinity. In each piece use the next
upper beta cut, or 2 on the last piece. All angular estimates remain
valid at every actual point in the piece. The two higher arcs and
the signed Gaussian lower supporting plane are exactly those of
#354/#359. The inherited finite displacement pad uses U<=400
instead of U<=208: 4*400 exp(-64)<10^-8, and the omitted positive
variance shift pad remains valid (coarse t>=64, fine pad unchanged).
The unbounded normalized coarse pad is unchanged. The Gaussian
tail begins B0*smin and the lattice loss uses V>=64*v_l*N0;
both are bounded via the variance (unclipped-angle) reserve.

Use the fixed 128 closed pivot intervals
[(128+i)/256,(129+i)/256] for i=0..127, on each of N bands
[128,144], [144,208], [208,400], [400,infinity).
The finite and infinite bands cover all real N>=128, including
boundaries; no requirement for integer N, or a finite upper m/depth.

## 4. Executed exact replay

Executed four batches of 32 pivot cells on each band, 512 exact
Fraction acceptance decisions, zero failures. Minima across batches:

    N [128,144]: 3014267051984458701/50000000000000000000
                  at u=[209/256,105/128]
    N [144,208]: 14855254406694980063/100000000000000000000
                  at u=[109/128,219/256]
    N [208,400]: 38848868611347806077/100000000000000000000
                  at u=[255/256,1]
    N [400,inf]: 32768978568117862737/100000000000000000000
                  at u=[181/256,91/128]

Global minimum >3/50, compared with #354's
601881613375653/20000000000000000000 (~0.000030094).
This is a change of proof envelope and a broad simplification of
the complete continuous parameter cover, not a finite threshold
extension or an adjustment of the final target. The four equal
pivot grids require 512 rectangles/half-lines in total rather than
2651 leaves on the first old finite band alone. The separate
#359 128 unbounded cells are also superseded mathematically by the
same integrated structure here.

Save the Python block below and run

    python3 integrated-angular.py 128 144 128
    python3 integrated-angular.py 144 208 128
    python3 integrated-angular.py 208 400 128
    python3 integrated-angular.py 400 0 128

For parallel batches append e.g. "0 32", "32 64", "64 96",
"96 128". Zero for upper N means an entire half-line. All acceptance
comparisons are exact rational, decimal output is diagnostic only.
The active functions are the same as the executed local checker;
an unused earlier endpoint-reward prototype was omitted.

## 5. Lean status

BBFM7IntegratedAngularEnvelope adds the positive series quadratic
envelope, the actual joint law moment transport, the cross-term
square bound, and the integrated three-Gaussian-moment payment.
It is a candidate, not yet compiled locally. The exact #292
SmallTiltLagPayment and AllTiltDisplacement are copied unchanged
on the byte-identical shared source dependencies of #354.
The remaining work is kernel validation, angular lower transport
with the rational coefficient selection, the weighted integral
Cauchy--Schwarz payment, all interval primitive soundness and
closed 512-cell replay, and connection to the signed source
integral and final LC. Local Lean/Lake/gh absent and direct Git DNS
failed, so mandatory local check_research.py cannot run. Require
the exact-head Research CI and independent audit. Do not count
the external replay as kernel verification or close #314/#1.

## Exact reproduction source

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
  v=(b**(r+1)-a**(r+1))/(r+1);v2=(b**(r+3)-a**(r+3))/(r+3);w=(v2-a*a*v)/(b*b-a*a)
  assert 0<=w<=v
  return hi(ex(d*a*a)[1]*(v-w)+ex(d*b*b)[1]*w)
 return min(max(F(0),hi(tail(d,a,r,True)-tail(d,b,r,False))),secant(a,(a+b)/2)+secant((a+b)/2,b))
def tailexp(d,a,r):
 return hi(ex(d*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/d**(j+1) for j in range(r+1)))
@lru_cache(maxsize=2048)
def rows(a,b):
 ans=[]
 for j in range(-12,7):
  tl,tu=a*F(2)**j,b*F(2)**j
  yl,yh=ex(tu)[0],ex(tl)[1]
  pl,ph=lo(yl/(1+yl)),hi(yh/(1+yh));p2l,p2h=lo(yl*yl/(1+yl*yl)),hi(yh*yh/(1+yh*yh))
  vl,vh=lo(pl*(1-pl)),hi(min(F(1,2),ph)*(1-min(F(1,2),ph)));v2l,v2h=lo(p2l*(1-p2l)),hi(min(F(1,2),p2h)*(1-min(F(1,2),p2h)))
  ac=max(F(0),hi(2*tu*min(ph-p2l,yh*(1-yl)/((1+yl)*(1+yl*yl)),tu/4)))
  r=hi(1-2*vl);vh=min(F(1,4),vh);v2h=min(F(1,4),v2h)
  c3=min(vh*(1-2*pl),vh*(1-2*vh));c32=min(v2h*(1-2*p2l),v2h*(1-2*v2h))
  c=max(vl,min(vh,F(1,6)));c2=max(v2l,min(v2h,F(1,6)))
  c4=min(vh,max(c*(1-3*c),3*vh*vh));c42=min(v2h,max(c2*(1-3*c2),3*v2h*v2h))
  b3=hi(tu**2*max(2*c3,8*c32));b4=hi(tu**3*max(2*c4,16*c42));vd=hi(tu**2*max(0,4*v2h-2*vl))
  ans.append(dict(j=j,tl=tl,tu=tu,pl=pl,ph=ph,vl=vl,vh=vh,v2l=v2l,v2h=v2h,ac=ac,r=r,b3=b3,b4=b4,vd=vd))
 return tuple(tuple(x.items()) for x in ans)
def snc(x):return 1-x*x/6+x**4/120-x**6/5040
def groups(rs,B=None):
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
def Cbound(r):return min(F(7,4),F(7,8)+F(45,32)*ex(r['tl']/2)[1]+F(1,2)*ex(r['tl'])[1])

def rawint(d,a,b,r):
 return arc(d,a,b,r) if b is not None else tail(d,a,r,True)

def integrated_reward(gs,N,a,b,d,r,vu,power=1,mode=1):
 J=rawint(d,a,b,r);ans=J;ps=[]
 for row,o,g in gs:
  diff=max(F(0),o-g)
  if not diff:continue
  m0=N/row['tu']-1;assert m0>0
  f=F(1) if row['pl']==0 else min(F(1),hi(F(3,2)/(row['pl']*m0)))
  q=F(1) if row['pl']==0 else min(F(1),hi(Cbound(row)/(row['pl']*m0)))
  c=lo(power*row['tl']*diff*(1-row['tu']/N)/(2*vu))
  if c>0:ps.append((c,f,q))
 def bound(ps):
  c=sum(x[0] for x in ps);f=min(F(1),hi(sum(x[0]*x[1] for x in ps)/c));q=min(F(1),hi((sum(x[0]*x[2] for x in ps)/c)**2),f)
  J1=rawint(d+c,a,b,r)
  chord=hi(f*J+(1-f)*J1)
  if mode==0:return chord
  J2=rawint(d+c,a,b,r+2)
  return min(chord,hi(q*J+(1-q)*J1+(f-q)*c*J2))
 if ps:
  for p in ps:ans=min(ans,bound([p]))
  for j in range(2,len(ps)+1):ans=min(ans,bound(ps[:j]),bound(ps[-j:]))
 return ans

def coarse_norm(r,N,first):
 C=Cbound(r)
 if first:C=min(C,F(3,2))
 ans=min(hi(2*r['tu']*C/sqrtlo(N)),hi(3*sqrthi(r['tu']*ex(r['tl'])[1])))
 if r['pl']>0:ans=min(ans,hi(r['ac']*C/(r['pl']*sqrtlo(N))),hi(r['ac']*sqrthi(C/(r['pl']*r['tl']))))
 return ans

def dominator(rs,N,cut,S,U=None):
 selected=[r for r in rs if r['j']<=cut];ml=mh=sum(r['ac'] for r in selected);var=F(0)
 if U is not None:
  K=F(1,10**8)+sum(hi(r['ac']*U/r['tl']) for r in rs if r['j']>cut);ml+=K;mh+=K
 for i,r in enumerate(selected):
  c=sum(s['ac']*F(1,2)**j for j,s in enumerate(selected[i:]));rho=r['r'];assert 0<=rho<1
  if U is None:a,b,v=rho/(1-rho),rho/(1-rho),rho/(1-rho)**2
  else:a,b,v=geom(rho,int(U/r['tl']))
  ml+=lo(c*a);mh+=hi(c*b);var+=hi(c*c*v)
 e2=hi(var+mh*mh);d2=hi(var+max((ml-2*S)**2,(mh-2*S)**2));cross=hi(var+max((ml-S)**2,(mh-S)**2)-S*S)
 A2=hi(S*S+(cross+sqrthi(e2*d2))/2);Ap=sqrthi(var+max((ml-S)**2,(mh-S)**2))
 if U is not None:return sqrthi(A2)+F(1,40),max(F(0),(mh-S+Ap)/2)+F(1,40),Ap+F(1,40)
 fine=F(4,3*4096**2)+8*sum(r['ac']*F(1,2)**(r['j']+13) for r in selected)
 high=F(1,10**8)+sum(coarse_norm(r,N,False) for r in rs if r['j']>cut);high1=F(1,10**8)+sum(coarse_norm(r,N,True) for r in rs if r['j']>cut);rt=sqrtlo(N)
 return hi((sqrthi(A2)+fine)/rt+high),hi((max(F(0),(mh-S+Ap)/2)+fine)/rt+high1),hi((Ap+fine)/rt+high)

def verify(a,b,N,U=None,S=F(4),B=F(9,32),cuts=8,step=16,mode=1):
 rs=[dict(x) for x in rows(a,b)];vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/N)) for r in rs if r['j']>=-3);vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
 if not (vl>1 and vu<F(25,16)):return F(-100),None
 g0=groups(rs);amin=lo(2*damp(g0,N,0,vu)) if U is None else lo(sum(lo(r['tl']*min(o,m)*(1-r['tu']/N)) for r,o,m in g0)/vu)
 if amin<F(16,25):return F(-101),None
 B3=sum(r['b3'] for r in rs)+F(1,10**6);B4=sum(r['b4'] for r in rs)+F(1,10**6);D=F(1,10**5)
 for r in rs:
  if r['vd']:
   cap=1/r['tl'] if U is None else U/r['tl']
   if r['pl']>0:cap=min(cap,F(3,2)/(r['pl']*N) if U is None else F(3,2)/r['pl'])
   D+=hi(r['vd']*cap)
 if U is None:D-=F(1,10**5);D+=F(1,10**5)/N
 bs=[dominator(rs,N,cut,S,U) for cut in range(1,5)];A=min(x[0] for x in bs);An=min(x[1] for x in bs);Ap=min(x[2] for x in bs)
 base=1-F(3,2)*D/(vl*(N if U is not None else 1))-F(13,5)*A*A/(vl*(N if U is not None else 1))
 if base<=0:return F(-102),(base,A,An,Ap,D,vl)
 G=lo(F(1253,1000)*base);smin=sqrtlo(N*vl);smax=sqrthi(U*vu) if U is not None else None;s0=B*smin;e6=e8=ep=F(0)
 for i in range(cuts+1):
  al=B*F(i,cuts);bu=min(B,B*F(i+1,cuts));gs=groups(rs,bu);d=damp(gs,N,2,vu)
  if d<=0:return F(-103),None
  aa=al*smin;bb=bu*smin if i<cuts else (B*smax if U is not None else None)
  cc=rawint(d,aa,bb,6);w6=integrated_reward(gs,N,aa,bb,d,6,vu,1,mode);w8=integrated_reward(gs,N,aa,bb,d,8,vu,1,mode);w26=integrated_reward(gs,N,aa,bb,d,6,vu,2,mode)
  e6+=w6;e8+=w8;ep+=hi(min(An*cc,Ap*sqrthi(cc*w26)))
 d=damp(groups(rs,B),N,2,vu)
 bb=B*smax if U is not None else None
 e6=min(e6,integrated_reward(groups(rs,B),N,F(0),bb,d,6,vu,1,mode));e8=min(e8,integrated_reward(groups(rs,B),N,F(0),bb,d,8,vu,1,mode));ep=min(ep,hi(An*rawint(d,F(0),bb,6)))
 error=hi(B4*e6/(24*vl*vl*N)+B3*B3*e8/(72*vl**3*N)+B3*ep/(6*vl*vl*(N if U is not None else sqrtlo(N))))
 slabs=[B]+[F(i,step) for i in range(1,2*step+1) if F(i,step)>B];t2=F(0)
 for i,al in enumerate(slabs):
  bu=slabs[i+1] if i+1<len(slabs) else F(2);gs=groups(rs,bu);dd=damp(gs,N,0,vu)
  if dd<=0:return F(-104),None
  aa=al*smin;bb=bu*smin if i+1<len(slabs) else (2*smax if U is not None else None)
  t2+=integrated_reward(gs,N,aa,bb,dd,2,vu,1,mode)
 t2+=tailexp(sqrtlo(N)/25,2*smin,2)+2*tailexp(sqrtlo(N)/80,8*smin,2)
 ref=hi(integrated_reward(g0,N,s0,None,amin/2,2,vu,1,mode)+integrated_reward(g0,N,F(0),None,amin/2,4,vu,1,mode)/(768*N*vl))
 return lo(G-error-t2-ref),(G,error,t2,ref,A,An,Ap,amin)

if __name__=='__main__':
 N,U,C=map(int,sys.argv[1:4]);U=None if U==0 else F(U)
 start=int(sys.argv[4]) if len(sys.argv)>4 else 0;end=int(sys.argv[5]) if len(sys.argv)>5 else C
 mode=int(sys.argv[6]) if len(sys.argv)>6 else 1
 cuts=int(sys.argv[7]) if len(sys.argv)>7 else 8;step=int(sys.argv[8]) if len(sys.argv)>8 else 16
 worst=None;bad=[];area=F(0);starttime=time.time()
 for i in range(start,end):
  a,b=F(C+i,2*C),F(C+i+1,2*C);l,ds=verify(a,b,F(N),U,mode=mode,cuts=cuts,step=step);area+=b-a
  if worst is None or l<worst[0]:worst=(l,a,b,ds)
  if l<=0:bad.append((i,l))
  if i%16==0:print('PROGRESS',i,'minimum',float(worst[0]),'bad',len(bad),flush=True)
 assert area==F(end-start,2*C)
 print('RESULT',N,U,C,start,end,mode,cuts,step,'bad',len(bad),bad,'minimum',worst[0],float(worst[0]),worst[1:3],'seconds',time.time()-starttime,flush=True)
 print('DETAIL',worst[3],flush=True)
 sys.exit(bool(bad))
```
