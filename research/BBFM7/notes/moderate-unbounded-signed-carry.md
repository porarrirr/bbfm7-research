# Unbounded moderate-tilt signed curvature via a finite carry adjoint

Refs #1, #446, #353, #397, #410, #416, #452. Claim 7305789560.
Exact verified common base #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
(Research run 46587606637). The module BBFM7TruncatedGeometricComparison is
copied byte-identically from #416 7d2e5826cb262819aa1f253c3faf90ecfef01390
(Research run 46590379697); its imported BBFM7ActualGaussianIntegral
blob is identical on both bases. No existing/protected files modified.

## Result and evidence level

The entire required moderate saddle domain, with no upper row limit:
`m >= 2048, 1/3 <= z <= 8/9, k = refMean - 4/(1-z)`
has a one-dimensional rational budget candidate. Exact external replay below
accepts all 77 closed intervals, with minimum normalized curvature budget

    1367160176628387811 / 100000000000000000000 > 1/100.

This is not a proof of Lean evaluator acceptance or a kernel-verified
curvature theorem. The actual Lean candidates new in this branch are
BBFM7ModerateSignedWide, BBFM7ModerateCarry, BBFM7ModerateLiteralBudget.
They address literal source transport and the unbounded moment caps;
real interval/damping/integration instantiation and kernel replay remain.
The previously mentioned 116-cell result lacked a reproducible artifact;
this independently executed 77-cell result supersedes it, not an assertion
that the old computation was verified.

## Mathematical advance

Write w_i=2^i, u_i=z^w_i, p_i=u_i/(1+u_i), v_i=p_i(1-p_i),
M_i=floor(m/w_i), L_i the actual dependent lag. The actual signed
displacement is X-S with X=sum A_i L_i, A_i=2 w_i(p_i-p_(i+1)),
S=4/(1-z). The exact conditional excess e_i satisfies
L_0=e_0 and L_i <= (L_(i-1)+1)/2+e_i. No assumption of independent true
lags is made.

For any selected prefix through index h, its affine upper score is

    X_prefix <= sum_(j=1)^h c_j/2 + sum_(j=0)^h c_j e_j,
    c_j=sum_(i=j)^h A_i/2^(i-j)=2 w_j (p_j-p_(h+1)).

The last identity is an exact telescope; rounding each A_i separately
before summing loses this property. BBFM7ModerateCarry.actual_carry_eval
is a direct induction on the actual conditional prefix, not an assumed
decoder or product-law identity. The finite normalized geometric
comparison from verified #416 bounds every monotone conditional excess
payoff. Its clipped geometric comparator has mass (1-r)r^i at i<K,
r^K at K. For the finite clipped variable C with r<1,

    E C = r/(1-r) - r^(K+1)/(1-r),
    Var(C) = r/(1-r)^2
             - r^(K+1)*((2K+1)*(1-r)+r^(K+1))/(1-r)^2.

Translate C upward by r^(K+1)/(1-r). It then has the exact unbounded
geometric mean and at most the unbounded variance, and dominates C.
This is an entirely finite comparison for every actual finite cap,
not a limit or an independent true path law. Applied separately to the
comparison coordinates, it gives a dominating affine score Z with
known mean mu and variance at most Vg. The proof is direct nested
conditional expectation, so no coupling premise remains in the
source transport candidate.

For S>=0, the monotone square envelope max(S^2,((x-S)_+)^2)
dominates (x-S)^2 on x>=0 and is bounded by S^2+(x-S)^2.
Also, for t>0,

    (x-S)_+ <= (x-S)^2/(4t) + t/4 + (x-S)/2.

Consequently the actual prefix squared displacement is at most
S^2+(mu-S)^2+Vg; its adverse first moment is at most
(sqrt(Vg+(mu-S)^2)+mu-S)/2. These are the same comparator,
not a variance of one law combined with a mean of another. Outward
upper adjoint coefficients and ratios define one fixed comparator
per interval, whose mean is evaluated EXACTLY, not merely upper-rounded
inside a signed square.

For the remaining coarse scales use the exact #410 actual_child_payment
recursion for Y_i=p_i L_i. If R=p_(i+1)/(2p_i) and B=p_(i+1)/2, valid
upper moment caps are

    L1'=min(3/2, R L1+B+1/2),
    L2'=min(3, R^2 L2+(2RB+R)L1+B^2+B+3/4),

initialized at (1/2,3/4). The literal capacity gives
E Y_i^2 <= p_i M_i E Y_i, so the variance cap uses L1, not sqrt(L2).
For m>=M=2048 and A_i>=0 the coarse normalized L2 cost is bounded by
the minimum of

    2 w_i sqrt(L2)/sqrt(M),
    2 sqrt(w_i L1 u_i),
    A_i sqrt(L2)/(p_i sqrt(M)),
    A_i sqrt(L1/(w_i p_i)).

The coarse first moment divided by m is bounded by the minimum of
2 w_i L1/M, 2 u_i, A_i L1/(p_i M), A_i/w_i.
If p_i has zero lower endpoint the divisions by p_i are simply omitted.
Minkowski and (X+Y-S)_+ <= (X-S)_+ + Y give the full costs A and E,
where A >= ||X-S||_2/sqrt(m), E >= E[(X-S)_+]/m. Prefix selection
may minimize these separately. Omitted w>=512 L2 tail is less than
4 sqrt(512*(7/4)*(8/9)^512) < 10^-9 by dyadic ratio <=1/2, and the
omitted first-moment tail <=4*(8/9)^512 < 10^-9.

## Signed Fourier and exact interval comparison

The centered Bernoulli real/imaginary signs hold for theta<=lambda
where z=exp(-lambda), not just theta<=9lambda/32. This follows directly
from the verified logistic inequality p*lambda*w <= 1-2p.
Choose the low arc a <= (1-z_upper)/2. Then theta<=lambda and
S theta <= 2 <= pi; the rotated signed-product lower bound of #410
therefore charges ONLY theta*(X-S)_+, not theta*|X-S|.
BBFM7ModerateSignedWide.moderate_source_signed_lower instantiates
the exact literal numB(2*m) phase and joint law with this shift.

Use the signed Bernoulli third and fourth sums J3*m and J4*m,
with each dyadic group either 2 original or 1 merged bit.
Let vl<=V/m<=vu, a_min<=V_path/V, and D>=E[V_path-V]/m,
as in #397. D is bounded by the positive per-layer displacement
and the new L1 cap; omitted w>=512 variance displacement is nonpositive
because u<=1/8. With av=1+D/vl and c=min(1,a_min/(16/25)),
the integrated signed Gaussian lower bound is sqrt(pi/2) times
the maximum of

    av^(-3/2) - 3 A^2/(2 vl a_min^(5/2)),
    c^(-3/2)*(5/2 - 3 av/(2c) - 13 A^2/(5 vl c)).

These are the #353/#397 signed Gaussian comparisons (only positive
brackets are multiplied by the lower bound 6/5 for sqrt(pi/2)).
For retained damping exp(-d V theta^2) the signed low-arc error
is at most

    ((E J3/6+J4/(24 M))/vl^2) I(d,6)
       + (J3^2/(72 vl^3 M)) I(d,8),

where I(d,j)=integral_0^infty s^j exp(-d*s^2) ds. This replaces the
absolute mixed phase error by the actual one-sided first moment; one
may also take min(E,A/sqrt(M)). The retained deterministic group
reserve and the dyadic middle/high arc bounds, lattice loss and
omitted Gaussian reference tail are precisely those of #397.
In particular the high-arc volume is paid uniformly at M by
(x/M)^2 exp(-c*x)<=exp(-c*M) for c*M>=2. No upper m endpoint.
All these inherited inequalities still need formal real-to-rational
transport and integral closure in Lean. A positive accepted budget
would give the source Turan inequality by the exact Fourier identity
and AM-GM; this branch does not assert that final Lean theorem.

## Executed exact replay

Copy the following Python code to moderate_replay.py and execute
python3 moderate_replay.py. The program starts with 32 closed intervals,
bisects failures of the strict 1/100 margin (not coefficient failures)
and checks adjacency, both domain endpoints, every cutoff and acceptance.
All comparisons use Fraction/integer operations. Float prints only
on failure, not on acceptance. The same scalar upper/lower recurrences
as #397 are used for exp, Gaussian moments and tails.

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
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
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
def rows(zl,zu,ws):
 out=[]
 for w in ws:
  x,y=zl**w,zu**w
  pl,ph=lo(x/(1+x)),min(F(1,2),hi(y/(1+y)))
  ql,qh=lo(x*x/(1+x*x)),min(F(1,2),hi(y*y/(1+y*y)))
  vl,vh=lo(pl*(1-pl)),hi(ph*(1-ph));ul,uh=lo(ql*(1-ql)),hi(qh*(1-qh))
  ac=hi(2*w*min(ph-ql,y*(1-x)/((1+x)*(1+x*x))))
  out.append(dict(w=w,pl=pl,ph=ph,ql=ql,qh=qh,vl=vl,vh=vh,ul=ul,uh=uh,ac=ac,r=min(F(1),hi(1-2*vl)),x=x,y=y))
 return out

def bounds(M,zl,zu):
 rs=rows(zl,zu,[2**i for i in range(9)])
 vl=lo(sum(2*r['w']*r['vl']*(1-F(r['w'],M)) for r in rs))
 vu=hi(sum(2*r['w']*r['vh'] for r in rs)+pad)
 amin=lo(sum(r['w']*min(2*r['vl'],4*r['ul'])*(1-F(r['w'],M)) for r in rs)/vu)
 assert vl>0 and amin>0
 D=F(0);J3=J4=pad
 # refine actual scaled lag moments by the exact recursive first/second payments
 prev1=prev2=F(0)
 for i,r in enumerate(rs):
  w=r['w'];pl=r['pl'];ph=r['ph'];rl=r['r'];
  if i:
   v=rs[i-1]['y'];R=hi(v*(1+v)/(2*(1+v*v)));B=ph/2
  else:R=B=F(0)
  # scaled geometric first and second moment caps: use universally valid 1/2,3/4
  L1=min(F(3,2),hi(R*prev1+B+F(1,2)))
  L2=min(F(3),hi(R*R*prev2+(2*R*B+R)*prev1+B*B+B+F(3,4)))
  r['L1']=L1;r['L2']=L2;prev1,prev2=L1,L2
  cap=F(1,w) if pl==0 else min(F(1,w),L1/(pl*M))
  D+=hi(w*w*max(0,4*r['uh']-2*r['vl'])*cap)
  J3+=hi(w*w*max(2*r['vh']*(1-2*pl),8*r['uh']*(1-2*r['ql'])))
  J4+=hi(w**3*max(2*max(r['vh']*(1-3*r['vl']),3*r['vh']**2),16*max(r['uh']*(1-3*r['ul']),3*r['uh']**2)))
 sL,sU=4/(1-zl),4/(1-zu)
 A=E=F(10**6)
 # For a prefix through cut, use exact deterministic affine comparison coefficients.
 # coarse part uses moments of actual dependent paths, not independent comparison lags.
 for cut in range(-1,len(rs)):
  if any(r['r']>=1 for r in rs[:cut+1]):break
  # upper weights c_j = 2*w_j*(p_j-p_{h+1}), exact telescoping.
  ql=rs[cut]['ql'] if cut>=0 else F(0)
  coeff=[hi(2*r['w']*(r['ph']-ql)) for r in rs[:cut+1]]
  var=F(0)
  for r,c in zip(rs,coeff):
   rho=r['r'];var+=hi(c*c*rho/(1-rho)**2)
  # Exact mean of the fixed outward coefficient and ratio comparator.
  mu=sum(coeff[1:],F(0))/2+sum((c*r['r']/(1-r['r']) for r,c in zip(rs,coeff)),F(0))
  coarse=F(1,10**9);coarse1=F(1,10**9)
  for r in rs[cut+1:]:
   w,p=r['w'],r['pl'];L1,L2=r['L1'],r['L2'];
   C=su(L2)
   # E (pL)^2 <= cap * E(pL); sharper than L2 sqrt bound
   b=min(hi(2*w*C/sl(M)),hi(2*su(w*L1*r['y'])))
   if p>0:b=min(b,hi(r['ac']*C/(p*sl(M))),hi(r['ac']*su(L1/(w*p))))
   coarse+=b
   b1=min(hi(2*w*L1/M),hi(2*r['y']))
   if p>0:b1=min(b1,hi(r['ac']*L1/(p*M)),hi(r['ac']/w))
   coarse1+=b1
  # shift-square: prefix error bound and Minkowski; mean loss prefix <= Z
  # (X-S)^2 <= S^2+(Z-S)^2; if prefix empty use exact S
  sq=max((mu-sL)**2,(mu-sU)**2)+var+sU*sU
  prefix=hi(su(sq)/sl(M)) if cut>=0 else hi(sU/sl(M))
  A=min(A,hi(prefix+coarse))
  # adverse mean: positive part bound for Z; divide by m>=M, tail first moments normalized by m
  if cut>=0:
   h=mu-sL
   pre=hi(max(0,(su(var+h*h)+h)/2)/M)
  else:pre=F(0)
  E=min(E,hi(pre+coarse1))
 return rs,vl,vu,amin,D,J3,J4,A,E

def check(b,M,a,zU):
 rs,vl,vu,amin,D,J3,J4,A,E=b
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
 # sign only if a <= 1-z and shift*S theta <= pi (2 is enough)
 cross=min(E,A/sl(M)) if a<=(1-zU)/2 else A/sl(M)
 err4=hi((cross*J3/6+J4/(24*M))/(vl*vl));err6=hi(J3*J3/(72*vl**3*M))
 err=hi(err4*I(d,6)+err6*I(d,8))
 t=a;tail=F(0)
 while t<1:
  y=min(2*t,F(1));dh=damp(y,0);assert dh>0
  tail+=TG(dh,t*sl(vl*M),2);t=y
 v0=rs[0]['vl'];c0=2*(1-F(2,M))*v0*F(23,48)**2
 tail+=volume(c0,M,vu)+volume(v0,M,vu)
 ref=TG(amin/2,a*sl(vl*M),2)+I(amin/2,4)/(12*vl*M)
 return lo(G-err-tail-ref)

def scan(M=2048,nb=32,maxdepth=8):
 assert 16*2*512**3*F(8,9)**512<pad
 assert 16*512*F(7,4)*F(8,9)**512<F(1,10**18)
 assert 2*F(8,9)**512<F(1,4)
 assert 4*F(8,9)**512<F(1,10**9)
 aa=[F(i,128) for i in range(2,65)]
 pending=[(F(1,3)+F(5*j,9*nb),F(1,3)+F(5*(j+1),9*nb),0) for j in range(nb)]
 leaves=[];bad=[]
 while pending:
  zl,zu,dep=pending.pop();b=bounds(M,zl,zu)
  v,a=max((check(b,M,a,zu),a) for a in aa if a<=(1-zu)/2)
  if v>F(1,100):leaves.append((zl,zu,a,v));continue
  if dep>=maxdepth:bad.append((zl,zu,v,b[-2:]));continue
  mid=(zl+zu)/2;pending.extend([(zl,mid,dep+1),(mid,zu,dep+1)])
  if len(leaves)%20==0:print('progress',len(leaves),len(pending),len(bad),flush=True)
 print('MOD',M,'good',len(leaves),'bad',len(bad),'pending',len(pending),'worst',min((x[-1] for x in leaves),default=0),flush=True)
 if bad:print('bad',[(float(x),float(y),float(v),tuple(float(a) for a in e)) for x,y,v,e in bad],flush=True)
 return leaves,bad,pending
if __name__=='__main__':
 leaves,bad,pending=scan(2048,32,8)
 leaves.sort()
 assert not bad and not pending
 assert leaves[0][0]==F(1,3) and leaves[-1][1]==F(8,9)
 assert all(x[1]==y[0] for x,y in zip(leaves,leaves[1:]))
 assert all(a<=(1-zu)/2 and v>F(1,100) for zl,zu,a,v in leaves)
 print('coverage',len(leaves),'minimum',min(x[-1] for x in leaves))
 print('worst',min(leaves,key=lambda x:x[-1]))
```

Actual executed output (Python exit code 0):
```
MOD 2048 good 77 bad 0 pending 0 worst 1367160176628387811/100000000000000000000
coverage 77 minimum 1367160176628387811/100000000000000000000
worst (Fraction(661, 768), Fraction(3971, 4608), Fraction(5, 128), Fraction(1367160176628387811, 100000000000000000000))
```
Source SHA256 of the executed Python file:
d9938cc61dedd67b99ee1c8428acb5f8d204c0059e4a5d7fea207f314d9334c2.

## Verification boundary and next goal

Local lean/lake/gh absent; git ls-remote fails DNS. Thus the board CLI
is emulated through its exact comment protocol, and the mandatory
local check_research.py --base origin/main, leanchecker and axiom audit
cannot run here. All three new Lean modules are uncompiled proof
candidates. No new axioms or placeholders are intended. Exact head
Research verification and independent review required. The scalar
code above is exact external computation, not kernel replay.
Next: formalize the outward rational evaluator and the inherited
real arc/variance/higher-moment integration estimates, then instantiate
the actual source curvature positivity and run the full verifier.
No terminal theorem, no issue closing keyword; keep #446 and #1 open.
