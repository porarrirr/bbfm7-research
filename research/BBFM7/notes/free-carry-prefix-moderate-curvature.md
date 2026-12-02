# Moderate tilt via a carry-constrained free prefix

Root #1; task #446; claim 7306007419. Related #347, #353, #397, #410,
#447, #452. Base exact Research-successful #410 head
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (run 46587606637).
Independent method: retain the carry constraints in the comparison law.
Unlike the independent geometric-excess dominators in #353/#397, the
comparison has the same binary carry parities and correlations. Unlike
#452, the lower row threshold is 2048, not 10^12.

## Result (mathematical candidate, external exact rational replay)

For P=numB(2m), m>=2048, 1/3<=z<=8/9, integral k>=1 satisfying
k=refMean(z)-4/(1-z), let h_j=P[j]z^j/P(z), V=refVariance. The signed
full curvature lower budget is

    pi V^(3/2) (2h_k-h_(k-1)-h_(k+1))
      >= 2142944243132331659/12500000000000000000 > 17/100.

All 256 continuous closed z boxes accepted, each covering the entire
unbounded integer half-line m>=2048; no row sampling or upper m bound.
The selected free-prefix depths are h=3:24, h=4:124, h=5:80, h=6:28.
All 256 selected cutoffs satisfy a<=1-z_upper and
4a/(1-z_upper)<=3. No prior-row LC or PC, independent actual lags,
external curvature hypothesis, or finite-row assertion is used in the
mathematical argument. This is NOT a completed Lean source theorem.
The scalar replay and the analytic proof must be independently reviewed
and formalized before any claim of a kernel-verified moderate domain.

## 1. Exact constrained free-prefix domination

Write w_i=2^i, M_i=floor(m/w_i), eps_i=M_i mod 2, p_i=z^w_i/(1+z^w_i),
v_i=p_i(1-p_i), r_i=1-2v_i, A_i=2w_i(p_i-p_(i+1)).
The actual law from #410's literal paths, or #347's jointExpect identity,
has product weights prod r_i^L_i, 0<=L_i<=M_i, and exact constraints

    L_i <= 2 L_(i+1)+eps_i.

Indeed j_(i+1)<=floor(j_i/2), j_i=M_i-L_i and M_i=2M_(i+1)+eps_i.
The next lag lower cutoff is (L_i+1-eps_i)//2.

Fix h<=6. Marginalizing the actual suffix after h retains exactly
a positive completion weight g(L_(h-1)); it is nonincreasing because
larger lag reduces the available next retained index. For the first
h-1 coordinates the unary weight is r_i^l 1_(l<=M_i); at the last
coordinate multiply by g(l). Compare with the free-prefix law on
all nonnegative l with the SAME h-1 carry inequalities and weights
prod R_i^l, where r_i<=R_i<1. Enlarge nonnegative score coefficients
A_i to B_i>=A_i. The comparison is not a product probability measure.

Here is the finite proof (also the Lean candidate chain_compare).
Work first in a common box [0,K]^h, K>=m. For nonnegative unary
weights u,v write u<=_lr v when
u(j)v(i)<=u(i)v(j) for i<=j. The following three facts give an
induction entirely in finite sums.

1. For increasing f, U*sum(v f) >= V*sum(u f), U=sum u,V=sum v.
   Twice the difference is
   sum_(i,j)(u(i)v(j)-u(j)v(i))(f(j)-f(i)), nonnegative termwise.
2. Gating both weights at lower cutoff lo preserves LR. Gating
   v at a higher cutoff also preserves LR. Taking f=1_(j>=hi)
   in 1 proves the tail-mass ratios are LR-ordered as functions
   of lower cutoff. Products of nonnegative LR-ordered pairs
   preserve LR.
3. Induct from the final layer. Given current lag j, the effective
   unary weight is its unary weight times the suffix partition
   at carry(j,eps). The carry cutoff is monotone, so 2 implies
   LR-order for the effective weights. The normalized expectation
   of an increasing additive payoff under the larger law is
   monotone in the lower cutoff and the initial score: prove
   simultaneously by comparing the larger law to itself at two
   cutoffs. The tail induction compares the smaller conditional
   payoff to the larger one at the same j. Then 1 compares the
   effective weighted averages. Equivalently prove the
   cross-multiplied assertion, avoiding division by zero for
   unsupported branches of the smaller law.

For the actual unary weights, LR-order follows from r_i<=R_i,
the upper capacity indicator, and antitonicity of g. All free
weights are strictly positive. Thus every increasing nonnegative
payoff of D_low=sum_(i<h) A_i L_i is bounded by that of
Z=sum_(i<h) B_i L_i under the free law. The actual law is unchanged
for every K>=m. Let K tend to infinity. The free partition and
all polynomial moments converge absolutely, being dominated by the
product of geometric series times a polynomial, since each R_i<1.
The normalizer is >=1 (all-zero path). This justifies the infinite
free-prefix comparison for the two payoffs below. All h-1 parity
patterns are enumerated, so no m-dependent parity premise remains.

## 2. Exact finite rational moment evaluation

For fixed parity pattern replace R_i by R_i exp(t B_i). The weight
of a last lag l after summing all earlier lags is a finite signed
geometric expansion W(l)=sum_(c,b) c b^l. Initially W(l)=R_0(t)^l.
Adding row i with parity eps from the preceding row sends every
term (c,b) to

    (c/(1-b), R_i(t))
    (-c*b^(eps+1)/(1-b), R_i(t)*b^2),

by the exact finite geometric sum up to 2l+eps. Combine the
first terms with the same base. Hence only h distinct terms are
needed. At t=0 all bases lie strictly between 0 and 1; this
continues on some open interval about 0. The total partition
is H(t)=sum c/(1-b). It is the MGF normalizer of Z on the free
law, so mu=H'(0)/H(0), E Z^2=H''(0)/H(0). Termwise
differentiation is justified on a smaller interval by geometric
domination of moments. No numerical differentiation or infinite
array of paths. In the executable evaluator the three Taylor
coefficients of each expression are propagated with signed
directed integer intervals at scale 10^48, including every
multiplication, reciprocal and subtraction. For each reciprocal
the lower constant coefficient is checked strictly positive.
The variance upper is E Z^2 upper minus mu_lower^2; mu_lower>=0
is checked. The recurrence holds for every choice of the finite
ratios, not just for evaluated cell endpoints.

## 3. Preserve the signed deficit rather than pay both sides

S=4/(1-z), D=D_low+D_high is the actual nonnegative mean loss.
For every x>=0 define H_S(x)=max(0,x(x-2S)); this is nondecreasing
and (x-S)^2<=S^2+H_S(x). For 0<=c<=S,
H_S(x)<=(x-c)^2 (subtract: 2(S-c)x+c^2>=0 on the positive branch).
Choose c=min(S,E Z). The new comparison therefore proves

    E(D_low-S)^2 <= S^2+Var Z+max(0,E Z-S)^2.

The adverse (negative phase) moment satisfies

    E(D_low-S)_+ <= E(Z-S)_+
      <= (sqrt(Var Z+(E Z-S)^2)+E Z-S)/2.

The last bound is Cauchy-Schwarz; its right side increases with
variance and with the signed mean difference. In a z cell use
S_upper in the first constant square, S_lower in both signed
mean differences, and the maximum over all parity patterns.

For the remaining levels #410/#292 give E[p_i L_i]<=3/2 and
E[(p_i L_i)^2]<=3. Capacity gives p_i L_i<=p_i m/w_i, so

    ||p_i L_i||_2 / sqrt(m)
      <= min(sqrt(3/2048), sqrt((3/2)p_i/w_i)),
    E[p_i L_i]/sqrt(m)
      <= min((3/2)/sqrt(2048), sqrt((3/2)p_i/w_i)).

The second follows from the minimum of the mean cap and capacity,
bounded by their geometric mean. Multiply by A_i/p_i, bounded by
min(2w_i,B_i/p_lower) when p_lower>0, and sum. By Minkowski the
resulting A bounds ||D-S||_2/sqrt(m); the corresponding An bounds
E(D-S)_+/sqrt(m). For w>=512 use ratio of successive square-root
terms <=1/2 and pad 4sqrt((3/2)*512*(8/9)^512)<10^-9.
These are uniform in all m>=2048. There is no upper count endpoint.

## 4. Clipped Gaussian plane: independent proof

For a>0, B=b^2, x=B/a, g(a,b)=(1-x)e^(-x/2)/(a sqrt(a)).
For a>=16/25,

    g(a,b) >= 1-(3/2)(a-1)_+-(8/5)b^2.

Here is a direct proof, so no dependence on an unverified #447
module is needed. For a>=1 use (1-x)e^(-x/2)>=1-3x/2
(for x<=1 multiply the tangent exp(-x/2)>=1-x/2 by 1-x;
for x>=1 use exp<=1), and the tangent to a^(-3/2) at 1.
For 16/25<=a<=1, B>=3, use (x-1)e^(-x/2)<=1, from
exp(x/2)>=1+x/2+x^2/8>=x-1; then g>=-125/64>1-8B/5.
For B<=3, derivative in a has sign of -3+6x-x^2,
since dg/da=e^(-x/2)(-3+6x-x^2)/(2a^(5/2)).
Here 0<=x<=75/16<3+sqrt(6). As a increases x decreases:
the derivative is first nonnegative, then nonpositive (or
has constant sign). Thus the minimum on [16/25,1] is at an
endpoint. The a=1 endpoint follows from the tangent inequality.
At a=16/25, need
(125/64)(1-x)e^(-x/2)>=1-(128/125)x. For x<=1 the difference
is bounded below by
125*x^2/128-30491*x/16000+61/64,
a positive quadratic (negative discriminant). For x>=1 use
exp(x/2)>=P=1+x/2+x^2/8+x^3/48. With y=x-1>=0,
((128/125)x-1)P-(125/64)(x-1) equals
8y^4/375+77y^3/400+1673y^2/2000-5959y/24000+79/2000.
The last three terms are a positive quadratic (negative
discriminant) and the others are nonnegative. This proves
the endpoint and the clipped plane.

For the actual a=V_path/V, deterministic floor reserve amin,
positive variance displacement E[(V_path-V)_+]/m<=DV, and
vl<=V/m<=vu, put c=min(1,amin/(16/25)). Then a/c>=16/25 and
E[(a/c-1)_+] <= (1/c-1)+DV/(vl*c). Importantly this is a
bound on the positive part, NOT a claim that it commutes with
expectation. It follows pathwise from the sum of positive
per-layer variance shifts; their expectation is paid using
the actual first lag moments and capacity. At w>=512 the
variance shift is nonpositive since 2z^w<1/4.
Rescale the clipped plane: the normalized full Gaussian mixture
curvature is bounded below by sqrt(pi/2) times

    c^(-3/2) [1-3/2*(1+DV/vl)/c+3/2- (8/5)*A^2/(vl*c)].

For a positive bracket use sqrt(pi/2)>5/4 and an outward
upper sqrt(c) in the denominator. No assumed independence.

## 5. Signed low arc, integration and remaining arc

For theta<=lambda=-log z and S theta<=pi, the signed-factor
argument of #410 applies to every bit: p_i*w_i*theta<=1-2p_i.
The real part is nonnegative and the imaginary part nonpositive.
Since the conditional phase is (S-D)theta<=S theta<=pi,
max(0,-sin((S-D)theta))<=theta(D-S)_+. The full literal
Gaussian mixture minus actual signed product is thus bounded
above by retained_1*sumE + retained_2*pairI +
theta(D-S)_+*retained_1*sumI (same joint law, no absolute
phase cost). The new Lean candidate actual_source_signed_wide
makes this source-specific bound with theta<=lambda. A rational
cutoff a<=1-z_upper and 4a/(1-z_upper)<=3 suffices; every
selected cell passes these requirements.

J3,J4 bound the deterministic cubic/fourth cost sums divided
by m: use max across the two choices of each binary group,
with signed costs v(1-2p) and max(v(1-3v),3v^2), and divide
by 6,24 at the end. The omitted tail w>=512 is <10^-12
using 16*2*512^3*(8/9)^512 and a geometric dyadic ratio <=1/2.

For theta<=a, s=theta sqrt(V), the retained-two and retained-one
product is bounded by exp(-d s^2), with

    d = sum_(w a<=2) w max(0,1-3w/2048) *
        min(2 v_lower sincLower(wa/2)^2,
            4 v2_lower sincLower(wa)^2)/(2 vu),

where sincLower(t)=1-t^2/6, nonnegative and antitone for
0<=t<=2. Floor capacity M_i>=m/w_i-1, remove at most two
groups per layer (one per omitted factor), and apply
1-cos u=2sin(u/2)^2. The deterministic variance reserve
amin is the same sum with no cutoff or sinc factors and
with the floor factor 1-w/2048. The normalized low arc error
integral is bounded by

    [(An J3/(6 sqrt(2048))+J4/(24*2048))/vl^2] I(d,6)
      + J3^2/(72 vl^3*2048) I(d,8),

where I(d,r)=int_0^infty s^r exp(-d s^2) ds. This follows
by pairI<=sumI^2/2, the deterministic group costs and the
adverse first moment. The exact lattice multiplier 2V(1-cos theta)
lies between s^2-s^4/(12V) and s^2. Use sign-aware comparison
by writing its product with phase as Gaussian mixture minus
nonnegative error, paying the multiplier defect against the
absolute Gaussian mixture. The total defect is <=I(amin/2,4)/(12 vl*2048).
Pay the missing Gaussian tail beyond a sqrt(V) by
TG(amin/2,a sqrt(vl*2048),2).

For the middle arc a<=theta<=1, subdivide at doubling cutoffs
and use the same group bound with the upper endpoint and
no omissions. For the arc 1<=theta<=pi, on L0<=m/2 there
are >=m unit bits; their norm is at most
exp(-2(m-2)v0*(23/48)^2) by sin(1/2)>=23/48.
The actual geometric root tail bounds the exceptional probability
by exp(-m v0). Multiply each by the full s^2 volume
(pi sqrt(V))^3/3. For c0*2048>=2, m^(3/2) exp(-c0*m)
decreases for m>=2048, by m/2048<=exp((m-2048)/2048).
Thus all tail costs hold on the entire unbounded half-line.
The recurrence I(d,0)=sqrt(pi)/(2sqrt(d)),
I(d,r+2)=(r+1)I(d,r)/(2d) and tangent Gaussian tail
TG(d,a,r)=exp(-d*a*a)*sum binom(r,j) j! a^(r-j)/(2da)^(j+1)
have only positive terms. Use outward rational upper sqrt,
pi<22/7, and upper exp by reciprocal Taylor lower bounds.

Finally the exact Fourier inversion and AM-GM bridge of #410
gives strict original coefficient LC from a strictly positive
signed full curvature. This completes the paper-level route
on the requested moderate domain; the proof obligations below
remain for kernel verification.

## 6. Exact replay (executed)

Python 3, no dependencies. The 256 cells are closed and exactly
partition [1/3,8/9]. Search order and acceptance use rational
arithmetic; float is used only to print diagnostics. The actual
executed replay (including the signed-only cutoff guard) printed:

    RESULT 256 0 256 bad [] min 2142944243132331659/12500000000000000000

An earlier 128-cell uniform grid missed the last cell
(-45244803033218593/10^20); this is a sufficient-bound failure,
not a counterexample. The 256-cell replay resolves it.
The scalar code follows below.

```python
from fractions import Fraction as F
from math import isqrt,comb,factorial
from functools import lru_cache
import sys
G=10**48
Q=10**20
M=2048
pad=F(1,10**12)
def down(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def up(x):return -down(-x)
def sl(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
def iv(x):
 x=F(x);a=x.numerator*G;b=x.denominator;return (a//b,-((-a)//b))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[1],-a[0])
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 c=[x*y for x in a for y in b];return (min(c)//G,-((-max(c))//G))
def inv(a):
 assert a[0]>0,a;return (G*G//a[1],-((-G*G)//a[0]))
zero=(0,0);one=(G,G)
J0=(zero,zero,zero);J1=(one,zero,zero)
def ja(a,b):return tuple(add(x,y) for x,y in zip(a,b))
def jn(a):return tuple(neg(x) for x in a)
def js(a,b):return ja(a,jn(b))
def jm(a,b):
 return (mul(a[0],b[0]),add(mul(a[0],b[1]),mul(a[1],b[0])),add(add(mul(a[0],b[2]),mul(a[1],b[1])),mul(a[2],b[0])))
def ji(a):
 v=inv(a[0]);d=neg(mul(mul(a[1],v),v));c=neg(mul(add(mul(a[1],d),mul(a[2],v)),v));return v,d,c
def jet(r,a):return iv(r),iv(r*a),iv(r*a*a/2)
def moments_prefix(rs,acs,eps):
 terms=[(J1,jet(rs[0],acs[0]))]
 for i in range(1,len(rs)):
  r=jet(rs[i],acs[i]);nxt=[];base=J0
  for c,b in terms:
   a=jm(c,ji(js(J1,b)));base=ja(base,a)
   b2=jm(b,b);bp=b2 if (eps>>(i-1))&1 else b
   nxt.append((jn(jm(a,bp)),jm(r,b2)))
  terms=[(base,r)]+nxt
 total=J0
 for c,b in terms:total=ja(total,jm(c,ji(js(J1,b))))
 assert total[0][0]>0,total
 nm=jm(total,ji((total[0],zero,zero)))
 ml,mh=F(nm[1][0],G),F(nm[1][1],G)
 sec=F(2*nm[2][1],G)
 assert ml>=0 and sec>=ml*ml
 return down(ml),up(mh),up(sec-ml*ml)
@lru_cache(None)
def ex(x):
 x=F(x);assert x>=0
 if x>=64:return up(F(10,27)**min(100,int(x)))
 k=0
 while x>1:x/=2;k+=1
 v=t=F(1)
 for j in range(1,25):t*=x/j;v+=t
 v=up(1/v)
 for _ in range(k):v=up(v*v)
 return v
@lru_cache(None)
def I(d,r):
 assert d>0 and r%2==0
 v=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):v=up(v*(j-1)/(2*d))
 return v
@lru_cache(None)
def TG(d,a,r):
 assert d>0 and a>0
 return up(ex(d*a*a)*sum(comb(r,j)*factorial(j)*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1)))
def volume(c,n,vu):
 assert c*n>=2
 return up(ex(c*n)*(F(22,7)*su(vu*n))**3/3)
def rows(zl,zu):
 rs=[]
 for i in range(9):
  w=2**i;x,y=zl**w,zu**w
  pl,ph=down(x/(1+x)),up(y/(1+y));ql,qh=down(x*x/(1+x*x)),up(y*y/(1+y*y));vl,vh=down(pl*(1-pl)),up(ph*(1-ph));ul,uh=down(ql*(1-ql)),up(qh*(1-qh))
  ac=up(2*w*min(ph-ql,y*(1-x)/((1+x)*(1+x*x))))
  rs.append(dict(w=w,pl=pl,ph=ph,ql=ql,qh=qh,vl=vl,vh=vh,ul=ul,uh=uh,ac=ac,r=up(1-2*vl)))
 return rs
def bounds(zl,zu):
 rs=rows(zl,zu)
 vl=down(sum(2*r['w']*r['vl']*(1-F(r['w'],M)) for r in rs))
 vu=up(sum(2*r['w']*r['vh'] for r in rs)+pad)
 amin=down(sum(r['w']*min(2*r['vl'],4*r['ul'])*(1-F(r['w'],M)) for r in rs)/vu)
 D=J3=J4=F(0)
 for r in rs:
  w=r['w'];pl=r['pl'];cap=F(1,w) if pl==0 else min(F(1,w),F(3,2)/(pl*M))
  D+=up(w*w*max(0,4*r['uh']-2*r['vl'])*cap)
  J3+=up(w*w*max(2*r['vh']*(1-2*pl),8*r['uh']*(1-2*r['ql'])))
  J4+=up(w**3*max(2*max(r['vh']*(1-3*r['vl']),3*r['vh']**2),16*max(r['uh']*(1-3*r['ul']),3*r['uh']**2)))
 J3+=pad;J4+=pad
 Slo,Shi=4/(1-zl),4/(1-zu)
 options=[]
 for h in range(2,7):
  rhos=[r['r'] for r in rs[:h]];acs=[r['ac'] for r in rs[:h]]
  if max(rhos)>=F(9999,10000):continue
  ns=[];ads=[]
  for eps in range(2**(h-1)):
   ml,mh,var=moments_prefix(rhos,acs,eps)
   ns.append(su(Shi**2+var+max(0,mh-Slo)**2));diff=mh-Slo
   ads.append(up((su(var+diff*diff)+diff)/2))
  tail=F(1,10**9);tailmean=tail
  for r in rs[h:]:
   w=r['w'];pl=r['pl'];p=zu**w/(1+zu**w)
   mult=2*w if pl==0 else min(2*w,r['ac']/pl)
   tail+=up(mult*min(su(F(3,M)),su(F(3,2)*p/w)))
   tailmean+=up(mult*min(F(3,2)/sl(M),su(F(3,2)*p/w)))
  A=up(max(ns)/sl(M)+tail);An=up(max(ads)/sl(M)+tailmean)
  options.append((A,An,h))
 return rs,vl,vu,amin,D,J3,J4,options
def check(b,zl,zu,a):
 rs,vl,vu,amin,D,J3,J4,opts=b
 def damp(t,omit):
  return down(sum(r['w']*max(0,1-F((1+omit)*r['w'],M))*min(2*r['vl']*(1-(t*r['w']/2)**2/6)**2,4*r['ul']*(1-(t*r['w'])**2/6)**2)/2 for r in rs if t*r['w']<=2)/vu)
 d=damp(a,2)
 if d<=0:return F(-100),None
 av=1+D/vl
 c=min(F(1),amin/F(16,25));assert c>0
 tail=F(0);t=a
 while t<1:
  y=min(2*t,F(1));dh=damp(y,0);assert dh>0
  tail+=TG(dh,t*sl(vl*M),2);t=y
 v0=rs[0]['vl'];c0=2*(1-F(2,M))*v0*F(23,48)**2
 tail+=volume(c0,M,vu)+volume(v0,M,vu)
 ref=TG(amin/2,a*sl(vl*M),2)+I(amin/2,4)/(12*vl*M)
 signed=a<=1-zu and 4*a/(1-zu)<=3
 if not signed:return F(-100),None
 vals=[]
 for A,An,h in opts:
  bracket=1-F(3,2)*max(0,av/c-1)-F(8,5)*A*A/(vl*c)
  base=bracket/(c*su(c)) if bracket>0 else bracket/(c*sl(c))
  if base<=0:continue
  G0=down(F(5,4)*base)
  err4=up((An*J3/(6*sl(M))+J4/(24*M))/vl**2);err6=up(J3*J3/(72*vl**3*M))
  err=up(err4*I(d,6)+err6*I(d,8))
  vals.append((down(G0-err-tail-ref),h))
 return max(vals,default=(F(-100),None))
if __name__=='__main__':
 assert 16*2*512**3*F(8,9)**512<pad
 assert 2*F(8,9)**512<F(1,4)
 assert 16*512*F(3,2)*F(8,9)**512<F(1,10**18)
 nb=int(sys.argv[1]) if len(sys.argv)>1 else 256
 l=int(sys.argv[2]) if len(sys.argv)>2 else 0;u=int(sys.argv[3]) if len(sys.argv)>3 else nb
 aa=[F(i,256) for i in range(6,49)]
 worst=F(100);bad=[];selected=[]
 for j in range(l,u):
  zl=F(1,3)+F(5*j,9*nb);zu=F(1,3)+F(5*(j+1),9*nb)
  b=bounds(zl,zu)
  a0=F(round(F(32)/sl(b[1])),256)
  vals=[]
  for a in sorted(aa,key=lambda a:abs(a-a0)):
   v,h=check(b,zl,zu,a);vals.append((v,a,h))
   if v>F(1,50):break
  v,a,h=max(vals,key=lambda q:q[0]);worst=min(worst,v)
  if v<=0:bad.append((j,float(v)))
  selected.append((j,h,a,v))
  print(j,h,a,float(v),flush=True)
 print('RESULT',nb,l,u,'bad',bad,'min',worst,flush=True)
 if nb==256:
  assert not bad and worst>F(17,100)
```

## 7. Lean status and evidence boundary

New Lean files:

- BBFM7FreeCarryDominance: finite cross-product MLR inequality,
  tail-mass ratio, carry identity, full chain comparison with two
  simultaneous cutoff/score orderings, literal source suffix weights,
  and monotone centered-square-tail payment.
- BBFM7FreeCarryMoments: exact finite geometric expansion and
  partition recurrence; clipped Gaussian endpoint proof.
- BBFM7FreeCarryModerate: actual jointExpect signed low-arc
  comparison with theta<=lambda and S theta<=pi, rational cutoff.

The modules are uncompiled proof candidates. Local Lean/Lake/gh
absent and direct git DNS fails; mandatory local
python3 scripts/check_research.py --base origin/main cannot run.
The external 256-cell computation is not a Lean replay. Remaining:
formalize the exact finite lag-coordinate expansion of jointExpect
using #347's identity; the infinite limit and rational jet soundness;
the full clipped plane and scalar-to-literal angular/variance
integral assembly; and the closed directed 256-cell kernel replay
and final detilting. No changes to protected or preexisting source
files, no intended placeholder or new axiom. Keep #446/#1 open.
