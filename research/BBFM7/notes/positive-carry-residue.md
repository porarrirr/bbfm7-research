# Positive residue law and reverse conditional carry cut

Refs #1, #446, #347, #397, #410, #458, #459. Claim 7306521889.
Base: exact Research-successful #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6.
This contribution follows the positive residue attempt already recorded on
#446, rather than the later signed-jet/finite-remainder attempts. It uses
neither an assumed independent actual lag law nor an inflated reference
ratio vector.

## Results and verification boundary

Executed Python integer/Fraction replay (not Lean kernel acceptance):

* Positive residue DP at the same inflated ratios as #458, 256/256
  accepted: minimum 2142944243132331659/12500000000000000000,
  exactly matching #458's signed jet result.
* Directed interval DP at the actual ratio intervals, 256/256 accepted.
  With the uniform 32-square exponential bound, minimum
  16655936418195067759/10^20.
* Adaptive binary subdivision of the original grid [0,256]:
  109 proposals, 55 accepted closed leaves, no failures or gaps,
  minimum 251674661418719387/5000000000000000000 > 1/20.
  Independent selected-depth replay: 55/55 accepted and exactly the same
  margins. All chosen low-arc cutoffs pass a<=1-z_upper and
  4a/(1-z_upper)<=3. The scalar estimates inherited from #458 apply to
  the whole unbounded m>=2048 half-line, not a sample of rows.
* Exact enumeration for depths 1..4, every binary parity pattern and
  final caps 0..3: 60 cases, 12,752 paths; the encoded and original path
  sets and all three raw moments coincide. The antitone reweighting
  g(l)=1/(1+l) lowers first and second moments in every case.
* 70 independent rational comparisons of directed interval outputs
  with exhaustive residue moment formulas at midpoint ratios pass.

These are external computations and mathematical proof candidates. They
are not an unconditional Lean source curvature endpoint. Local
Lean/Lake/gh were absent; direct Git DNS failed; mandatory local
check_research.py --base origin/main and kernel/axiom audit were not run.
The new Lean modules are draft candidates pending exact-head Research CI.
Keep #446/#1 open. The previous session's unsubstantiated computation
claim is superseded by the executed results above.

## 1. Exact positive carry coordinates

For depth h (coordinates 0,...,h), d_i=2^(h-i), write l_i=d_i q_i+a_i,
0<=a_i<d_i. Since d_i=2*d_(i+1) and eps_i in {0,1}, the exact carry
constraint l_i<=2*l_(i+1)+eps_i is equivalent to
q_(i+1)>=q_i+delta_(i+1), where delta_(i+1)=1 if
a_i>2*a_(i+1)+eps_i and zero otherwise. Put delta_0=0,
g_0=q_0, g_(i+1)=q_(i+1)-q_i-delta_(i+1). These are all nonnegative
integers. The inverse is q_i=sum_(j<=i)(g_j+delta_j),
l_i=d_i*q_i+a_i. The last residue is zero. This is a bijection,
with no approximation to binary carries or parities.

For positive ratios r_i<1 and additive nonnegative coefficients B_i,
define P_j=prod_(i>=j) r_i^d_i and C_j=sum_(i>=j) B_i*d_i. Reorder
the finite triangular sum/product to obtain

    prod r_i^l_i = [prod r_i^a_i * prod P_j^delta_j] * prod P_j^g_j
    sum B_i*l_i = [sum B_i*a_i + sum C_j*delta_j] + sum C_j*g_j.

The unconstrained comparison law therefore factors into a FINITE
residue law and independent ordinary geometric increments, not
independent actual lags. All normalizers are positive (the zero path
exists). For each j the geometric increment has mean P_j/(1-P_j)
and variance P_j/(1-P_j)^2. These follow from ordinary geometric
series by finite telescoping and passage to the limit, not MGF
differentiation. Variance adds across the independent factors.

The residue raw moments (W,T,U) of its score are computed with positive
arithmetic. At the next digit b, split the previous digit states at
2*b+eps_i. The lower part gets weight r_(i+1)^b and score shift
B_(i+1)*b. The upper part gets weight r_(i+1)^b*P_(i+1) and shift
B_(i+1)*b+C_(i+1). For any such branch weight w and shift c the
exact update is (w W,w(T+c W),w(U+2c T+c^2 W)). Add the two
triples. Prefix/suffix sums make each step linear in the digit-state
count. No signed term cancellation or derivative exchange.

## 2. Remove all intermediate caps and the ratio inflation premise

M_i=floor(m/2^i), eps_i=M_i mod 2. Because
M_i=2*M_(i+1)+eps_i, l_(i+1)<=M_(i+1) implies l_i<=M_i
under the carry constraint. Thus the ONLY capacity condition is
l_h<=M_h, i.e. sum(g_j+delta_j)<=M_h. The source continuation
mass is g(l_h)=mass(r,tail,M_h/2,(M_h-l_h)/2,next_stride)
for l_h<=M_h and 0 otherwise. It is antitone by the verified
LiteralDyadicPaths.mass_mono. This factor depends on one scalar.

Fix l_h=k and construct the earlier path backwards:
Z_0(k)=1,
Z_(i+1)(k)=sum_(j<=2k+eps_i) r_i^j Z_i(j).
For increasing payoff F of the additive score and initial score x,
P_0(k,x)=F(x),
P_(i+1)(k,x)=sum_(j<=2k+eps_i) r_i^j P_i(j,x+B_i*j).
Inductively P_i/Z_i is increasing both in k and x:
for each k the conditional child weights r_i^j Z_i(j) are fixed,
only the upper cutoff increases. The child conditional payoff is
increasing in j and x by the induction hypothesis. For nonnegative
weights w, increasing f and antitone g, the exact identity

    2[(sum w*g)(sum w*f) - (sum w)(sum w*g*f)]
      = sum_(i,j) w_i w_j (f_j-f_i)(g_i-g_j) >= 0

proves both upper-cutoff monotonicity (g is a cutoff indicator) and
removal of the actual suffix weight. Apply it to the final
lag with weights r_h^k Z_h(k) and conditional payoff P_h/Z_h.
For any finite K>=M_h the source numerator/normalizer with g is
unchanged, while the free prefix truncated at l_h<=K dominates it.
Let K increase: the positive residue representation supplies absolute
summability of all quadratic moments. Thus the real ratio vector
itself can be used, without simultaneous multi-coordinate
likelihood-ratio enlargement as in #458. Only enlarge B_i to its
cell upper endpoint, which is harmless for increasing payoffs.

For a continuous z cell, enclose each actual r_i in
[down(1-2*v_upper),up(1-2*v_lower)]. Compute P_j and positive
residue triples with directed interval multiplication; bound the
geometric means/variances by monotonic rational endpoints.
Use residual variance upper U_upper/W_lower minus the square of
the nonnegative residual mean lower. The positive DP costs only
a small amount of interval width. All 55 selected cells pass even
without replacing the actual ratios by a stochastically larger law.

## 3. Signed payments and Fourier ledger

For nonnegative mean loss D and shift S>=0 use the increasing
H_S(x)=max(0,x(x-2S)). Then (D-S)^2<=S^2+H_S(D).
For a free-prefix score Z of mean mu and variance v,
H_S(Z)<=(Z-min(S,mu))^2, hence
E H_S(Z)<=v+max(0,mu-S)^2.
Also E(Z-S)_+ <= (sqrt(v+(mu-S)^2)+mu-S)/2.
These two bounds can use the actual-ratio interval DP: the second
expression is increasing in v and in mu-S even if mu-S<0.
Coarse tails, deterministic retained damping, clipped Gaussian
plane 1-(3/2)(a-1)_+-(8/5)b^2 for a>=16/25, signed Taylor
error, lattice multiplier defect and angular tails are the same
mathematical ledger as #458. See that note for derivations; this
contribution does not claim the inherited real-analytic ledger
has already been verified. The uniform exponential evaluator uses
e^(-x)<= (1+x/2^32)^(-2^32), with all 32 squares rounded upward.

## 4. Lean contribution

* BBFM7PositiveCarryResidue: carry_iff, retained_to_lag,
  encode_carry, decode_encode, decode_increments, encode_decode;
  encoded_weight and encoded_score via finite triangular
  sum/product interchange; carry_rectangle_moments and residue_step
  give exact positive raw moment and one-step DP identities.
* BBFM7ReverseCarryCut: capacity_iff, encoded_capacity_iff,
  revMean_mono, literalSuffix_antitone, literal_suffix_removal,
  literal_suffix_stable, encoded_literal_weight. These are the
  exact source-ratio and actual-continuation instances of the
  reverse conditional calculation, not a new independent lag law.
* BBFM7PositiveCarryReplay: executable directed rational scalar
  evaluator, storing only the 55 interval endpoints, chosen prefix
  depths and cutoffs, NOT accepted margins. Each cell is a separate
  closed decide +kernel proof attempt; cell_geometry and
  all_cells_accepted assemble the finite arithmetic contract.
  No native_decide, new axioms, placeholders, executable
  metaprogramming or protected-source changes.

Remaining: verify the new modules; formally reorder the literal
jointExpect/#347 nested sums into the reverse prefix recurrence;
prove the finite-to-full geometric moment transport and the directed
interval arithmetic implementation sound (including all DP steps);
transport the rest of the inherited scalar ledger to the actual
signed integral, replay all cells and invoke source detilting.
The arithmetic replay contract alone is NOT the registered theorem.

## 5. Exact reproducible scalar replay

Save the following block as bbfm_positive_kernel_scalar.py and the
second as bbfm_positive_adaptive.py. Python 3, only standard library.
Executed command: python bbfm_positive_kernel_scalar.py 256 and
python bbfm_positive_adaptive.py. The local source SHA256s were
c3667564902e4af0448638cd93985a130e005af05159b842896690fd281882a7
and a20f8c2ff3f74df96ac8e95bde426584f2bb0a9bc0f4672c6f63ea9c9266e725.

```python
from fractions import Fraction as F
from math import isqrt,comb,factorial
from functools import lru_cache
import sys
G=10**48; Q=10**20; M=2048; pad=F(1,10**12)
def down(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def up(x):return -down(-x)
def sl(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
def iv(x):
 x=F(x);a=x.numerator*G;b=x.denominator;return a//b,-((-a)//b)
zero=(0,0);one=(G,G);z3=(zero,zero,zero)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):
 assert a[0]>=0 and b[0]>=0
 return a[0]*b[0]//G,-((-a[1]*b[1])//G)
def div(a,b):
 assert a[0]>=0 and b[0]>0
 return a[0]*G//b[1],-((-a[1]*G)//b[0])
def tripleadd(a,b):return tuple(add(x,y) for x,y in zip(a,b))
def shift(a,c,w):
 p,s,t=a; c2=mul(c,c);cs=mul(c,s)
 return mul(w,p),mul(w,add(s,mul(c,p))),mul(w,add(t,add(add(cs,cs),mul(c2,p))))
def sum3(a):
 v=z3
 for x in a:v=tripleadd(v,x)
 return v
def moments_prefix(rs,acs,eps):
 h=len(rs);d=[2**(h-1-i) for i in range(h)];P=[(F(1),F(1))]*h;C=[F(0)]*h
 def pairmul(a,b):return a[0]*b[0],a[1]*b[1]
 def pairpow(a,n):return a[0]**n,a[1]**n
 def box(a):return iv(a[0])[0],iv(a[1])[1]
 for i in reversed(range(h)):
  P[i]=pairmul(pairpow(rs[i],d[i]),P[i+1] if i+1<h else (F(1),F(1)))
  C[i]=acs[i]*d[i]+(C[i+1] if i+1<h else 0)
 assert all(0<p[0]<=p[1]<1 for p in P)
 v=[shift((one,zero,zero),iv(acs[0]*a),box(pairpow(rs[0],a))) for a in range(d[0])]
 for i in range(1,h):
  pre=[z3];suf=[z3]
  for x in v:pre.append(tripleadd(pre[-1],x))
  for x in reversed(v):suf.append(tripleadd(suf[-1],x))
  u=[]
  for b in range(d[i]):
   cut=min(len(v),2*b+((eps>>(i-1))&1)+1);x=acs[i]*b;w=pairpow(rs[i],b)
   u.append(tripleadd(shift(pre[cut],iv(x),box(w)),shift(suf[len(v)-cut],iv(x+C[i]),box(pairmul(w,P[i])))))
  v=u
 W,T,U=sum3(v); mm=div(T,W); ss=div(U,W)
 ml=F(mm[0],G);mh=F(mm[1],G);var=F(ss[1],G)-ml*ml
 assert ml>=0 and var>=0
 for (pl,ph),c in zip(P,C):
  ml+=c*pl/(1-pl);mh+=c*ph/(1-ph);var+=c*c*ph/(1-ph)**2
 return down(ml),up(mh),up(var)
@lru_cache(None)
def ex(x):
 x=F(x);assert x>=0
 v=up(1/(1+x/F(2**32)))
 for _ in range(32):v=up(v*v)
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
  rs.append(dict(w=w,pl=pl,ph=ph,ql=ql,qh=qh,vl=vl,vh=vh,ul=ul,uh=uh,ac=ac,r=up(1-2*vl),rl=down(1-2*vh)))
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
  rhos=[(r['rl'],r['r']) for r in rs[:h]];acs=[r['ac'] for r in rs[:h]]
  if max(r[1] for r in rhos)>=F(9999,10000):continue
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
 av=1+D/vl;c=min(F(1),amin/F(16,25));assert c>0
 tail=F(0);t=a
 while t<1:
  y=min(2*t,F(1));dh=damp(y,0);assert dh>0
  tail+=TG(dh,t*sl(vl*M),2);t=y
 v0=rs[0]['vl'];c0=2*(1-F(2,M))*v0*F(23,48)**2
 tail+=volume(c0,M,vu)+volume(v0,M,vu)
 ref=TG(amin/2,a*sl(vl*M),2)+I(amin/2,4)/(12*vl*M)
 if not (a<=1-zu and 4*a/(1-zu)<=3):return F(-100),None
 vals=[]
 for A,An,h in opts:
  bracket=1-F(3,2)*max(0,av/c-1)-F(8,5)*A*A/(vl*c)
  if bracket<=0:continue
  G0=down(F(5,4)*bracket/(c*su(c)))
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
 aa=[F(i,256) for i in range(6,49)];worst=F(100);bad=[]
 for j in range(l,u):
  zl=F(1,3)+F(5*j,9*nb);zu=F(1,3)+F(5*(j+1),9*nb);b=bounds(zl,zu)
  a0=F(round(F(32)/sl(b[1])),256);vals=[]
  for a in sorted(aa,key=lambda a:abs(a-a0)):
   v,h=check(b,zl,zu,a);vals.append((v,a,h))
   if v>F(1,50):break
  v,a,h=max(vals,key=lambda q:q[0]);worst=min(worst,v)
  if v<=0:bad.append(j)
  print(j,h,a,v,flush=True)
 print('RESULT',nb,l,u,'bad',bad,'min',worst,flush=True)
 if nb==256:assert not bad
```

```python
from bbfm_positive_kernel_scalar import *
from collections import Counter
A=[F(i,256) for i in range(6,49)]
leaves=[];failed=[];attempts=0

def go(l,u):
 global attempts
 attempts+=1
 zl=F(1,3)+F(5*l,9*256);zu=F(1,3)+F(5*u,9*256)
 b=bounds(zl,zu);a0=F(round(F(32)/sl(b[1])),256)
 vals=[]
 for a in sorted(A,key=lambda a:abs(a-a0)):
  v,h=check(b,zl,zu,a);vals.append((v,a,h))
  if v>F(1,20):break
 v,a,h=max(vals,key=lambda q:q[0])
 if v>F(1,20):
  leaves.append((l,u,h,int(a*256),v));return
 if u-l==1:
  failed.append((l,u,v));return
 m=(l+u)//2;go(l,m);go(m,u)
go(0,256)
assert leaves[0][0]==0 and leaves[-1][1]==256 and all(a[1]==b[0] for a,b in zip(leaves,leaves[1:]))
assert not failed
print('attempts',attempts,'leaves',len(leaves),'failures',len(failed),'min',min(x[4] for x in leaves),'widths',Counter(x[1]-x[0] for x in leaves),'depths',Counter(x[2] for x in leaves))
for a in leaves:print(*a)
```

For selected-depth verification after running the adaptive script,
restrict the options (last field of bounds) to the stored h for
each leaf and recompute check at a/256; the result must equal its
logged margin and exceed 1/20. For the inflated-ratio comparison
set the two endpoints of every input ratio interval equal to r
instead of [rl,r]; retain the previous Taylor exponential evaluator
from #458 for exact reproduction of its old minimum.

## 6. Independent finite support and moment diagnostic

Save this as bbfm_positive_test.py, replacing its import with
bbfm_positive_kernel_scalar if desired (the compared moment
functions are identical). Executed output: 60 bounded support cases,
12752 paths; 70 exact rational interval comparisons, all passed.

```python
from fractions import Fraction as F
from itertools import product
from bbfm_positive_kernel_scalar import moments_prefix,rows

def pprod(xs):
 v=F(1)
 for x in xs:v*=x
 return v

def raw(paths,rs,bs,g=lambda l:F(1)):
 W=T=U=F(0)
 for ls in paths:
  w=pprod(r**l for r,l in zip(rs,ls))*g(ls[-1]);x=sum(b*l for b,l in zip(bs,ls))
  W+=w;T+=w*x;U+=w*x*x
 return W,T,U

def backwards(eps,K):
 def go(i,last):
  if i<0:
   yield ();return
  cap=K if i==len(eps) else 2*last+eps[i]
  for j in range(cap+1):
   for p in go(i-1,j):yield p+(j,)
 return go(len(eps),0)

def encoded(eps,K):
 h=len(eps)+1;d=[2**(h-1-i) for i in range(h)]
 for a in product(*(range(w) for w in d)):
  ds=[0]+[int(a[i]>2*a[i+1]+eps[i]) for i in range(h-1)]
  def go(i,q,ls):
   if i==h:
    yield ls;return
   for e in range(K-q-ds[i]+1):
    qq=q+ds[i]+e
    yield from go(i+1,qq,ls+(d[i]*qq+a[i],))
  yield from go(0,0,())

def exact_infinite(rs,bs,eps):
 h=len(rs);d=[2**(h-1-i) for i in range(h)]
 P=[pprod(rs[i]**d[i] for i in range(j,h)) for j in range(h)]
 C=[sum(bs[i]*d[i] for i in range(j,h)) for j in range(h)]
 W=T=U=F(0)
 for a in product(*(range(w) for w in d)):
  ds=[0]+[int(a[i]>2*a[i+1]+eps[i]) for i in range(h-1)]
  w=pprod(rs[i]**a[i]*P[i]**ds[i] for i in range(h));x=sum(bs[i]*a[i]+C[i]*ds[i] for i in range(h))
  W+=w;T+=w*x;U+=w*x*x
 mu=T/W+sum(c*p/(1-p) for p,c in zip(P,C));var=U/W-(T/W)**2+sum(c*c*p/(1-p)**2 for p,c in zip(P,C))
 return mu,var

cases=paths=0
for h in range(1,5):
 rs=[F(2+i,5+i) for i in range(h)];bs=[F(i+1,3) for i in range(h)]
 for eps in product(range(2),repeat=h-1):
  for K in range(4):
   a=list(backwards(eps,K));b=list(encoded(eps,K));assert len(a)==len(set(b)) and set(a)==set(b)
   assert raw(a,rs,bs)==raw(b,rs,bs)
   wa,ta,ua=raw(a,rs,bs,lambda l:F(1,l+1));wb,tb,ub=raw(a,rs,bs);assert ta*wb<=tb*wa and ua*wb<=ub*wa
   paths+=len(a);cases+=1
print('exact bounded support and weighted moment checks:',cases,'paths:',paths)
checks=0
for j in [0,64,127,191,255]:
 zl=F(1,3)+F(5*j,9*256);zu=F(1,3)+F(5*(j+1),9*256);z=(zl+zu)/2;rws=rows(zl,zu)
 for h in range(2,5):
  rs=[(r['rl'],r['r']) for r in rws[:h]];bs=[r['ac'] for r in rws[:h]]
  real=[]
  for i in range(h):
   x=z**(2**i);p=x/(1+x);real.append(1-2*p*(1-p))
  for e in range(2**(h-1)):
   eps=[(e>>i)&1 for i in range(h-1)]
   mu,var=exact_infinite(real,bs,eps);lo,hi,v=moments_prefix(rs,bs,e)
   assert lo<=mu<=hi and var<=v
   checks+=1
print('independent rational interval vs exhaustive residue moments:',checks,'passed')
```
