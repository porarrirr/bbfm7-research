# Full moderate-tilt domain: finite two-scale survival and signed payoff

Root #1, task #454; refs #353, #397, #410, #441, #446, #452. Base exact #410
Research-successful head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
(run 46587606637). The new modules are BBFM7TruncatedModerateLaw and
BBFM7TruncatedModerateSigned. This is a mathematical source-level certificate
candidate and actual external rational replay; no kernel certification or
terminal solution is claimed.

## Correction and result

The earlier 112-cell / 0.10737 figure in the initiating chat was not
supported by a persisted executable calculation and was not reproduced.
Do not use that figure. A new two-step unbounded-only comparison actually
failed near z=8/9 at m=2048. The capacity-aware construction below repairs
the failures.

Let P=numB(2m), m>=2048, 1/3<=z<=8/9, lambda=-log z, d exhausting the
binary depth, V=refVariance(d,m,z), and integer k>=1 with
k=refMean(d,m,z)-4/(1-z). Define C as V^(3/2) times the signed integral
of 2(1-cos theta) phase(P,z,k,theta) on [0,pi].
The following uniform rational lower-bound calculation passes every cell:
three row bands [2048,2560], [2560,4096], [4096,infinity), and adaptive
closed z intervals. The minimum computed lower bound is
546210542134391507/100000000000000000000 > 1/200.
All 109 chosen low-arc cutoffs satisfy the signed condition, not the
fallback absolute-error condition.

Conditional on the source-level analytic inequalities described below
being formally instantiated and the directed certificate being kernel
replayed, this proves strict original-source log-concavity throughout
the required moderate branch. The external result is not a Lean theorem.

## 1. Exact two-step survival, preserving the literal dependent law

For the conditional source excess e above the current offset m-a,
#410's actual_excess_multiscale_tail with comparison depth 1 gives

  Pr(e >= h | current state) <= rho(z)^h rho(z^2)^floor(h/2).

This includes the literal positive completion weights, not a surrogate
independent path. For a closed tilt cell choose outward r>=rho(z),
s>=rho(z^2), 0<=r,s<=1. Set T(h)=r^h s^floor(h/2), q=r^2 s.
If the current row capacity is bounded by U, cap the comparison at K=U:
weights T(i)-T(i+1) for i<K and T(K) at K. This is the law of min(G,K),
not the normalized truncation of G. For any increasing real payoff f,
finite tail summation gives

  E f(e) = f(0)+sum_{h>=1}(f(h)-f(h-1)) Pr(e>=h)
        <= f(0)+sum_{1<=h<=K}(f(h)-f(h-1)) T(h).

The comparison is valid for every actual predecessor. It can therefore
be iterated without assuming actual lag independence. In the Lean
candidate, joint_payoff_le_dom applies the conditional bound recursively
using the literal child cutoff (m-l)/2. The next offset is at most
(l+1)/2. With independent comparison excesses G_i chosen only for the
upper law,

  L_i <= 1-2^-i + sum_{j<=i} 2^(j-i) G_j

in a monotone coupling, or equivalently for every increasing payoff
under the explicit recursively defined comparison expectation dom.
Thus no coupling formalism is needed in the Lean construction.

Let w_i=2^i, p_i=z^w_i/(1+z^w_i) and
A_i=2 w_i(p_i-p_(i+1)). For a prefix of the actual nonnegative mean loss,
put outward A_i^+ in the expression above. The upper law is the scalar

  Z = sum_i A_i^+(1-2^-i)+sum_j c_j G_j,
  c_j=sum_{i>=j} A_i^+ 2^(j-i).

Only the comparison variables G_j are independent, so the mean and
variance of Z are simple affine sums. The Lean candidate
literal_meanLoss_le_dom instantiates the monotone test on the actual
meanLoss; zero coefficients beyond the prefix permit the same argument
at full depth.

## 2. Exact capped moments

For q<1, uncapped G has tail T(2n)=q^n, T(2n+1)=r q^n.
It is distributed as 2H+B, H geometric on {0,1,...} with ratio q,
B independent Bernoulli with parameter b=(r-q)/(1-q). In particular

  EG=2q/(1-q)+b, VarG=4q/(1-q)^2+b(1-b).

For K=2n let A=sum_{j<n}q^j, B0=sum_{j<n}j q^j.
Then E min(G,K)=(r+q)A, E min(G,K)^2=4(r+q)B0+(r+3q)A,
where the latter notation means expectation of the square.
For odd K=2n+1 add r q^n and (4n+1)r q^n respectively.
Compute A=(1-q^n)/(1-q) and
B0=[q-(n-(n-1)q)q^n]/(1-q)^2 with outward rational powers.
When q=1 the capped law is the deterministic K. Variance subtraction
uses a lower mean for the SAME capped law. The four finite identities
are in cap_mean_even/odd and cap_second_even/odd.

For a bounded row band M<=m<=U, use capacities floor(U/w_i).
For the unbounded band m>=4096 use the uncapped two-step law on a
prefix and the all-tilt marginal L2/capacity interpolation of #397 on
the remaining levels. In either case an admissible coarse normalized
norm bound is the minimum of

  2w C/sqrt(M), 2 sqrt(w C z_upper^w),
  A_i^+ C/(p_lower sqrt(M)), A_i^+ sqrt(C/(w p_lower)),

where C=7/4 and the last two terms are used only for p_lower>0.
In a bounded band also include A_i^+ sqrt(U)/w.
These follow from E(p_i L_i)^2<=3, p_i L_i<=m p_i/w and
E(p_i L_i)<=||p_i L_i||_2. The dyadic tail w>=512 contributes
less than 10^-9 in normalized norm by the geometric ratio bound.

## 3. The signed rather than absolute mixed error

Write X=meanLoss and S=4/(1-z). For the prefix X_f dominated
by Z, and coarse remainder X_c>=0, the monotone tests give

  ||X_f-S||_2 <= sqrt(S^2 + Var Z + (EZ-S)^2),
  E[(X_f-S)_+] <= E[(Z-S)_+]
     <= (sqrt(Var Z+(EZ-S)^2)+EZ-S)/2.

The first inequality follows from (X_f-S)^2<=S^2+(X_f-S)_+^2,
then increasing squared positive part and (Z-S)_+^2<=(Z-S)^2.
It does NOT falsely compare expectations of the nonmonotone shifted
square by stochastic dominance. Add the coarse norm for both normalized
bounds using Minkowski and (X_f+X_c-S)_+ <= (X_f-S)_++X_c.
The script minimizes the two certified upper bounds independently over
all prefix cuts. Call the normalized bounds A>=||X-S||_2/sqrt(m) and
P>=E[(X-S)_+]/sqrt(m).

For 0<=theta<=lambda all centered Bernoulli factors have nonnegative
real and nonpositive imaginary parts (the proof in #410
actual_valid_signed already uses only theta<=lambda). For
S theta<=pi the clipped phase inequality replaces the usual absolute
phase norm by theta*(X-S)_+. The new source candidate
actual_source_signed_moderate proves this comparison with S in
coefficient units; unlike #410's small-tilt endpoint it does not assume
lambda*S<=5. For every chosen cutoff a<=3(1-z_upper)/4,
theta<=a implies theta<=lambda and S theta<=3<pi.

## 4. Real integral budget and uniformity

The remaining scalar envelopes are the source group and Gaussian
comparison formulas of #353/#397, specified here to make the exact
external calculation auditable. Let vl<=V/m<=vu and amin<=V_J/V for
every actual path J. For each dyadic w<=256 use the outward p,q,v,u
intervals in the code (q here denotes next-stride probability).
The group of capacity floor(m/w) is either two original bits or one
merged bit, so the variance reserve uses min(2v,4u), and the third
and fourth Taylor budgets per m use

  J3=sum w^2 max(2v(1-2p),8u(1-2q)),
  J4=sum w^3 max(2 fourthCost(v),16 fourthCost(u)),

with outward interval arithmetic and fourthCost(v)=max(v(1-3v),3v^2).
The variance displacement D>=E(V_J-V)/m pays only positive shifts,
using E L_i/m<=min(1/w,3/(2 p_lower M)).
For w>=512 the variance shift is nonpositive; the omitted reference
variance and Taylor tails are less than 10^-12, as checked below.
All lower capacities use floor(m/w)>=m/w-1.

For t<=1 and w t<=2 the quadratic sine bound gives retained damping
exp(-d s^2), s=sqrt(V) theta, with d the sum of group minima in the
code divided by 2vu, using at most two omitted groups at each level.
No root deletion. Put av=1+D/vl. The normalized signed full Gaussian
integral lower bound is sqrt(pi/2) times the larger of

  av^(-3/2)-3 A^2/(2 vl amin^(5/2)),
  c^(-3/2)(5/2-3 av/(2c)-13 A^2/(5 vl c)),
  c=min(1,amin/(16/25)).

The first follows from (1-y)exp(-y/2)>=1-3y/2 for y>=0
and convexity of a^(-3/2), and the second from rescaling the verified
Gaussian supporting plane. Use only a positive base and multiply
by the lower 6/5 for sqrt(pi/2).
The integrated signed low-arc error is at most

  [(P J3/(6 sqrt(M))+J4/(24 M))/vl^2] I(d,6)
    + J3^2/(72 vl^3 M) I(d,8),

where I(d,r) is the half-line Gaussian moment. Here P replaces the
absolute A and all factors retain their actual same-law expectation.
The signed factors have the same retained damping as the unsiged
factors. The lattice correction is I(amin/2,4)/(12 vl M); to
truncate the full Gaussian integral also subtract a Gaussian tail
from a sqrt(vl M). These are valid even when the Gaussian integrand
is signed: its absolute magnitude before averaging is bounded by the
variance-reserve Gaussian.

For the intervening arcs [t,min(2t,1)] use zero omissions and bound
the whole tail integral from t sqrt(vl M). For theta>=1 use good
root L_0<=m/2, retaining at least m singleton bits, and
sin(theta/2)>=23/48; the complementary mass is at most exp(-m v_0)
by the literal geometric tail. The conservative high-arc bound is
exp(-2(m-2)v_0(23/48)^2)+exp(-m v_0). Since cM>=2 in each volume
payment, m^(3/2)exp(-cm) is bounded by M^(3/2)exp(-cM) on the full
half-line. Thus no upper m is used in the third row band.
The external result still needs formalization of directed elementary
arithmetic, uniform group/moment transport and the actual integral
endpoint; no assertion of kernel acceptance is made.

## 5. Reproduction (executed Python 3 exact Fraction)

All comparisons below are rational; only diagnostic conversions of
failed bounds use float. The following is the full standalone replay
used for the new computation, with final coverage checks added.

```python
from fractions import Fraction as F
from math import isqrt, comb, factorial
from functools import lru_cache
Q=10**20
pad=F(1,10**12)
def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sl(x):
 x=F(x);return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
@lru_cache(None)
def ex(x):
 x=F(x);assert x>=0
 if x>=64:return hi(F(10,27)**min(100,int(x)))
 k=0
 while x>1:x/=2;k+=1
 v=t=F(1)
 for j in range(1,25):t*=x/j;v+=t
 v=hi(1/v)
 for _ in range(k):v=hi(v*v)
 return v
@lru_cache(None)
def I(d,r):
 assert d>0 and r%2==0
 v=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):v=hi(v*(j-1)/(2*d))
 return v
@lru_cache(None)
def TG(d,a,r):
 assert d>0 and a>0
 return hi(ex(d*a*a)*sum(comb(r,j)*factorial(j)*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1)))
def volume(c,n,vu,r=2):
 assert c*n>=2
 return hi(ex(c*n)*(F(22,7)*su(vu*n))**(r+1)/(r+1))
def rows(zl,zu):
 out=[]
 for w in [2**i for i in range(9)]:
  x,y=zl**w,zu**w
  pl,ph=lo(x/(1+x)),min(F(1,2),hi(y/(1+y)))
  ql,qh=lo(x*x/(1+x*x)),min(F(1,2),hi(y*y/(1+y*y)))
  vl,vh=lo(pl*(1-pl)),hi(ph*(1-ph));ul,uh=lo(ql*(1-ql)),hi(qh*(1-qh))
  ac=hi(2*w*min(ph-ql,y*(1-x)/((1+x)*(1+x*x))))
  out.append(dict(w=w,pl=pl,ph=ph,ql=ql,qh=qh,vl=vl,vh=vh,ul=ul,uh=uh,ac=ac,r=min(F(1),hi(1-2*vl)),s=min(F(1),hi(1-2*ul))))
 return out
def moments(r,s):
 q=r*r*s
 assert 0<=q<1 and q<=r
 b=(r-q)/(1-q)
 return 2*q/(1-q)+b,4*q/(1-q)**2+b*(1-b)
@lru_cache(None)
def pow_bounds(q,n):
 l=h=F(1);a=b=q
 while n:
  if n&1:l,h=lo(l*a),min(F(1),hi(h*b))
  n//=2
  if n:a,b=lo(a*a),min(F(1),hi(b*b))
 return l,h
@lru_cache(None)
def capmom(r,s,K):
 q=r*r*s
 if q==1:return F(K),F(K),F(0)
 n=K//2
 L,H=pow_bounds(q,n)
 aL=max(F(0),lo((1-H)/(1-q)));aH=min(F(n),hi((1-L)/(1-q)))
 bH=min(F(n*(n-1),2),hi((q-(n-(n-1)*q)*L)/(1-q)**2))
 mL=lo((r+q)*aL);mH=hi((r+q)*aH)
 eH=hi(4*(r+q)*bH+(r+3*q)*aH)
 if K%2:
  mL+=lo(r*L);mH+=hi(r*H);eH+=hi((4*n+1)*r*H)
 return mL,mH,max(F(0),hi(eH-mL*mL))
def modbounds(M,zl,zu,U=None):
 rs=rows(zl,zu)
 vl=lo(sum(2*r['w']*r['vl']*(1-F(r['w'],M)) for r in rs))
 vu=hi(sum(2*r['w']*r['vh'] for r in rs)+pad)
 amin=lo(sum(r['w']*min(2*r['vl'],4*r['ul'])*(1-F(r['w'],M)) for r in rs)/vu)
 assert vl>0 and amin>0
 D=F(0);J3=J4=pad
 for r in rs:
  w=r['w'];pl=r['pl'];cap=F(1,w) if pl==0 else min(F(1,w),F(3,2)/(pl*M))
  D+=hi(w*w*max(0,4*r['uh']-2*r['vl'])*cap)
  J3+=hi(w*w*max(2*r['vh']*(1-2*pl),8*r['uh']*(1-2*r['ql'])))
  J4+=hi(w**3*max(2*max(r['vh']*(1-3*r['vl']),3*r['vh']**2),16*max(r['uh']*(1-3*r['ul']),3*r['uh']**2)))
 sL,sU=4/(1-zl),4/(1-zu)
 A=P=F(10**6)
 for cut in range(len(rs)):
  if U is None and any(r['r']>=1 for r in rs[:cut+1]):break
  muL=muH=sum(r['ac']*(1-F(1,2**j)) for j,r in enumerate(rs[:cut+1]));var=F(0)
  for j,r in enumerate(rs[:cut+1]):
   c=sum(s['ac']/2**i for i,s in enumerate(rs[j:cut+1]))
   if U is None:
    mg,vg=moments(r['r'],r['s']);ml=mh=mg
   else:ml,mh,vg=capmom(r['r'],r['s'],U//r['w'])
   muL+=c*ml;muH+=c*mh;var+=c*c*vg
  coarse=F(1,10**9)
  for r in rs[cut+1:]:
   w,p,C=r['w'],r['pl'],F(7,4)
   b=min(hi(2*w*C/sl(M)),hi(2*su(w*C*zu**w)))
   if p>0:b=min(b,hi(r['ac']*C/(p*sl(M))),hi(r['ac']*su(C/(w*p))))
   if U is not None:b=min(b,hi(r['ac']*su(F(U))/w))
   coarse+=b
  v=var+max((mu-sh)**2 for mu in [muL,muH] for sh in [sL,sU])
  A=min(A,hi(su(v+sU*sU)/sl(M)+coarse))
  P=min(P,hi((su(var+max((muL-sL)**2,(muH-sL)**2))+muH-sL)/(2*sl(M))+coarse))
 return rs,vl,vu,amin,D,J3,J4,A,P
def modcheck(b,M,a,zhi):
 rs,vl,vu,amin,D,J3,J4,A,P=b
 def damp(t,omit):
  return lo(sum(r['w']*max(0,1-F((1+omit)*r['w'],M))*min(2*r['vl']*(1-(t*r['w']/2)**2/6)**2,4*r['ul']*(1-(t*r['w'])**2/6)**2)/2 for r in rs if t*r['w']<=2)/vu)
 d=damp(a,2)
 if d<=0:return F(-1)
 av=1+D/vl
 base=1/(av*su(av))-F(3,2)*A*A/(vl*amin*amin*sl(amin))
 c=min(F(1),amin/F(16,25));jb=F(5,2)-F(3,2)*av/c-F(13,5)*A*A/(vl*c)
 if jb>0:base=max(base,jb/(c*su(c)))
 if base<=0:return F(-1)
 G=lo(F(6,5)*base)
 Aerr=P if a<=F(3,4)*(1-zhi) else A
 err4=hi((Aerr*J3/(6*sl(M))+J4/(24*M))/(vl*vl));err6=hi(J3*J3/(72*vl**3*M))
 err=hi(err4*I(d,6)+err6*I(d,8))
 t=a;tail=F(0)
 while t<1:
  y=min(2*t,F(1));dh=damp(y,0);assert dh>0
  tail+=TG(dh,t*sl(vl*M),2);t=y
 v0=rs[0]['vl'];c0=2*(1-F(2,M))*v0*F(23,48)**2
 tail+=volume(c0,M,vu)+volume(v0,M,vu)
 ref=TG(amin/2,a*sl(vl*M),2)+I(amin/2,4)/(12*vl*M)
 return lo(G-err-tail-ref)
def scan(M=2048,nb=16,maxdepth=7,U=None):
 assert 16*2*512**3*F(8,9)**512<pad
 assert 4*512*F(8,9)**512<pad
 assert 16*512*F(7,4)*F(8,9)**512<F(1,10**18)
 assert 2*F(8,9)**512<F(1,4)
 aa=[F(1,8),F(1,16),F(1,32),F(1,64),F(1,4),F(1,2),F(3,16),F(3,32),F(3,64),F(5,64),F(7,64),F(1,10),F(1,12),F(1,6)]
 stack=[(F(1,3)+F(5*j,9*nb),F(1,3)+F(5*(j+1),9*nb),0) for j in range(nb)]
 good=[];bad=[];nodes=0
 while stack:
  zl,zu,k=stack.pop();nodes+=1
  b=modbounds(M,zl,zu,U)
  best,a=max((modcheck(b,M,a,zu),a) for a in aa)
  if best>0:good.append((zl,zu,best,a));continue
  if k>=maxdepth:bad.append((zl,zu,best,a));continue
  mid=(zl+zu)/2
  stack.extend([(zl,mid,k+1),(mid,zu,k+1)])
 print('M',M,'good',len(good),'bad',len(bad),'nodes',nodes,'min',min((x[2] for x in good),default=None),flush=True)
 return good,bad
if __name__=='__main__':
 for r,s in [(F(1,2),F(2,3)),(F(3,4),F(5,6)),(F(99,100),F(1)),(F(1),F(1))]:
  for K in range(25):
   ts=[r**h*s**(h//2) for h in range(1,K+1)]
   mu=sum(ts,F(0));v=sum((2*h-1)*t for h,t in enumerate(ts,1))-mu*mu
   ml,mh,vh=capmom(r,s,K);assert ml<=mu<=mh and v<=vh
 print('100 exact capped-moment enclosure checks passed')
 allcells=[]
 for M,U in [(2048,2560),(2560,4096),(4096,None)]:
  g,b=scan(M,16,7,U);assert not b;g.sort()
  assert g[0][0]==F(1,3) and g[-1][1]==F(8,9)
  assert all(x[1]==y[0] for x,y in zip(g,g[1:]))
  assert min(x[2] for x in g)>F(1,200)
  assert all(a<=F(3,4)*(1-zu) for zl,zu,margin,a in g)
  allcells.extend(g)
 print('COVER',len(allcells),'MIN',min(x[2] for x in allcells))
```

Observed output (separate coverage and signed-cutoff checks also executed):

```
100 exact capped-moment enclosure checks passed
M 2048 good 37 bad 0 nodes 58 min 403416283840820059/12500000000000000000
M 2560 good 33 bad 0 nodes 50 min 546210542134391507/100000000000000000000
M 4096 good 39 bad 0 nodes 62 min 1037424639071680421/100000000000000000000
COVER 109 MIN 546210542134391507/100000000000000000000
signed leaves: 37/37, 33/33, 39/39
```

## 6. Evidence and remaining obligations

The comparison theorem and wide-arc signed phase endpoint are new Lean
proof scripts, not just external cell data. They are not locally compiled:
command -v lean, lake, gh found no binaries; git ls-remote failed to
resolve github.com. AGENTS.md's mandatory local verification command
could not be executed. The board claim and branch use GitHub connector
fallback. Draft PR requires exact-head Research CI, axiom replay, and
independent mathematical review. No placeholder, added axiom, native
proof shortcut, protected change, or terminal declaration is intended.
Do not close #454 or #1. The principal missing work is the directed
cell soundness and closed kernel replay, including finite independent
comparison mean/variance transport, sharper group maxima and the
normalized integral budget. The external certificate is not a
replacement for these proofs.
