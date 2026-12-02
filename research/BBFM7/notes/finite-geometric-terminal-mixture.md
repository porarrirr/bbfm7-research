# Finite two-atom geometric completion and terminal residue mixtures

Refs #1, #446, #458, #461, #463, #464. Claim 7306614304.
Stacked on the exact #463 head 0417221f03b3a99b1f92b3d6a6dd75958d9936fd.
The shared #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 has
Research success. #463 Research run 46617962959 was in progress at
inspection. New files only relative to #463. No protected edits.

## New mechanism: eliminate infinite moment transport altogether

The #463 residue factorization of the actual carry law uses residues a,
forced increments delta, and ordinary increments g. Put
c(a)=sum delta_j, w(a)=residueWeight(a), x(a)=residueScore(a),
P_j=suffixRatio(j), C_j=suffixScore(j).
The original unnormalized score law, including the actual terminal
capacity and remaining source partition, has weight and score

    w(a) * prod_j P_j^g_j * G(c(a)+sum_j g_j),
    x(a)+sum_j C_j*g_j.

G is the literal antitone continuation of #463, vanishing for
n>M=floor(m/2^d), so each g_j<=M on the support. The carry/lag coordinate
bijection and the pointwise weight and score identities are in #463.

Instead of comparing to an infinite law and then proving moment
convergence (the remaining task of #463, and addressed separately by
#464), choose any finite K>M. For p in [0,1), construct this finite
law on pairs (capped count, real score):

* at j=0,...,K-1, atom (j,j) with mass (1-p)p^j;
* at the count K, atom (K,K) with mass p^K/(1+p);
* also at the count K, atom (K,K+(1+p)/(1-p)) with mass p^(K+1)/(1+p).

This law has mass one, mean p/(1-p), and variance p/(1-p)^2
**exactly at every K**. At K=0 the two-point calculation is immediate.
For K+1 the law is a mixture of the zero atom with mass 1-p and
a shift by (1,1) of the K-law with mass p. Substitution into the
first and second moment recurrences proves invariance by induction.
For the score C_j*g_j multiply the second coordinate by C_j.

On the support of the actual continuation, both artificial tail
atoms have zero contribution: their capped count is K>M. Thus the
finite product of the completed laws, multiplied by G, has exactly
the original integer measure with the common factor prod_j(1-P_j).
There is no convergence argument or approximate normalization.
This is different from replacing the actual lags by independent
variables: the terminal G is retained in the numerator and denominator.

For a decreasing g of the count and an increasing f of the score,
E[g f] <= E[g] E[f] for the completed product. The one-step identity is

 ((1-p)a+pc)((1-p)b+pd) - ((1-p)ab+pcd)
       = p(1-p)(a-c)(d-b) >= 0

when a>=c and b<=d. At K=0 both counts are the same. Induct first on
K (shifted tail count increases and score increases), then on the
number of completed coordinates. Conditional averages preserve
antitonicity in the count and monotonicity in the score.

For fixed residue a, apply this inequality to G(c(a)+sum counts)
and F(x(a)+sum scores). Its resulting upper bound has the residue
weight w(a) H(c(a)) with H(c)=E G(c+sum counts), an antitone
nonnegative function of c. We need not claim that the residue score
itself is monotone in forced count. For arbitrary numbers d(a),
Abel summation gives, if all c(a)<=n,

 sum_a d(a) H(c(a)) =
   H(n) sum_a d(a)
   + sum_{j<n} [H(j)-H(j+1)] sum_{a:c(a)<=j} d(a).

Consequently if *every* cumulative forced-carry class satisfies
sum_{a:c(a)<=j} w(a)(E F(x(a)+increment score)-A)<=0, the actual
finite G-weighted law satisfies E_actual F<=A, by cancellation of
the positive common factor. This argument uses no monotonicity in
residue score vs carry count, no infinite sums, no limit interchange,
no comparison to inflated ratios, and no artificial box approximation.

## Signed quadratic/first moment payment

For shift S>=0 use the globally increasing clipped version of
max(0,x(x-2S)), equal to the desired adverse square for x>=0,
and the increasing (x-S)_+. On a cumulative class, the completed
comparator has mean mu and variance v obtained by the positive residue
moments plus the exact independent finite completion moments.
For any 0<=c<=S, the adverse square is <=(x-c)^2; use
c=min(S,mu) to bound its expectation by v+(mu-S)_+^2.
For the first moment, for t>0,

    (x-S)_+ <= (x-S+t)^2/(4t).

Its optimal expectation bound is (sqrt(v+(mu-S)^2)+mu-S)/2.
Both formulas are the same scalar payments as #463, but verified on
EVERY cumulative forced-count class, not only the unrestricted class.
The first is increasing in v and (mu-S)_+; the second is increasing in
v and mu-S (including negative mean displacement). To avoid optimizing
real t in Lean, raw_positive_moments uses a directed positive witness;
if only an upper displacement d is available, apply the inequality
with effective shift u=mu-d<=S and t>=sqrt(v+d^2). This bounds the
quadratic charge by (t+d)/2.

Add the same coarse tail, clipped Gaussian, signed Taylor, angular
and lattice ledger as #463. This session does not assert its
complete real-analytic soundness has been formalized.

## Exact executed evidence

Independent Python 3 Fraction evaluation, using the same 55 cells
as the literal #463 Lean cell list and the same outward rounding:
55/55 pass 1/20 even when the maximum is taken over ALL cumulative
forced-carry classes, for every parity. Minimum exactly
251674661418719387/5000000000000000000, equal to the original #463
minimum. The computed margins on each of the 55 cells equal those
of the unrestricted class in this experiment. This is NOT a coverage
extension or a better numerical margin. Its benefit is a finite
algebraic source-completion transport, avoiding the limit theorem.

Independent exact finite-law diagnostic:
* p in {0,1/5,1/2,3/4,99/100}, K=0..19; mass and both moments exact;
  1050 comparisons of supported raw and completed payoffs exact.
* Depths 1..3, every carry parity, terminal capacity 0..3, four
  shifts, both signed payoffs: 224 actual finite-law comparisons,
  6480 original lag-path evaluations. Direct enumeration in original
  lag coordinates exactly matches the completed weighted numerator
  and denominator after multiplying by prod(1-P_j). Every product
  negative-association and cumulative mixture inequality passes.

These computations are independent exact-rational diagnostics, not
Lean kernel results.

## Lean files and remaining boundary

* BBFM7FiniteGeometricCompletion: one_quadratic, product_quadratic,
  product_assoc, product_eq_raw. A finite inductive proof of exact
  first/second moments, association and supported finite normalization.
* BBFM7TerminalResidueMixture: prefix_payment, completed_mixture,
  raw_mixture, literal_terminal_payment. Actual suffix function,
  literal ratios and parity, true terminal cutoff, all positivity
  conditions derived from z>0.
* BBFM7TerminalSignedMoments: raw_square_moments and
  raw_positive_moments. Quadratic class moment input -> actual weighted
  signed payoff, no infinite-law transport.
* BBFM7TerminalResidueReplay: executable bucket DP, positive interval
  arithmetic, original 55 cells, all_terminal_cells_accepted
  (55 separate ordinary closed kernel decision attempts).

Remaining: compile/audit the exact head (including #463), prove the
directed interval bucket-DP invariant and real-to-rational cell ledger,
reindex the literal jointExpect into the encoded finite sum (the
pointwise #463 identities are available; equality of the complete
finite sums is not asserted by literal_terminal_payment), complete
the actual signed integral and detilting. No unconditional moderate
source LC or terminal proof is claimed.

Local lean, lake, gh absent; direct git ls-remote returned
'Could not resolve host: github.com'. The mandatory local
python3 scripts/check_research.py --base origin/main could not run.
All new Lean declarations, including closed decisions, are uncompiled
proof candidates. Request exact-head Research CI and review. Keep
#446 and #1 open.

## Reproduction of scalar replay

Start from the first Python block in #463's
positive-carry-residue.md, save as bbfm_positive_kernel_scalar.py.
Replace its moments_prefix with the following implementation, which
uses the existing positive arithmetic operations and returns a list of
cumulative class moment triples.

```python
def moments_prefix(rs,acs,eps):
 h=len(rs); d=[2**(h-1-i) for i in range(h)]
 P=[(F(1),F(1))]*h; C=[F(0)]*h
 def pairmul(a,b): return a[0]*b[0],a[1]*b[1]
 def pairpow(a,n): return a[0]**n,a[1]**n
 def box(a): return iv(a[0])[0],iv(a[1])[1]
 for i in reversed(range(h)):
  P[i]=pairmul(pairpow(rs[i],d[i]),P[i+1] if i+1<h else (F(1),F(1)))
  C[i]=acs[i]*d[i]+(C[i+1] if i+1<h else 0)
 assert all(0<p[0]<=p[1]<1 for p in P)
 v=[[shift((one,zero,zero),iv(acs[0]*a),box(pairpow(rs[0],a))) for a in range(d[0])]]
 for i in range(1,h):
  pre=[];suf=[]
  for vc in v:
   t=[z3];s=[z3]
   for x in vc:t.append(tripleadd(t[-1],x))
   for x in reversed(vc):s.append(tripleadd(s[-1],x))
   pre.append(t);suf.append(s)
  nv=[]
  for c in range(i+1):
   vv=[]
   for b in range(d[i]):
    cut=min(d[i-1],2*b+((eps>>(i-1))&1)+1)
    x=acs[i]*b;w=pairpow(rs[i],b)
    a=shift(pre[c][cut],iv(x),box(w)) if c<i else z3
    b0=shift(suf[c-1][d[i-1]-cut],iv(x+C[i]),box(pairmul(w,P[i]))) if c>0 else z3
    vv.append(tripleadd(a,b0))
   nv.append(vv)
  v=nv
 ml0=sum(c*pl/(1-pl) for (pl,ph),c in zip(P,C))
 mh0=sum(c*ph/(1-ph) for (pl,ph),c in zip(P,C))
 v0=sum(c*c*ph/(1-ph)**2 for (pl,ph),c in zip(P,C))
 cum=z3;out=[]
 for vc in v:
  cum=tripleadd(cum,sum3(vc));W,T,U=cum
  mm=div(T,W);ss=div(U,W)
  ml=F(mm[0],G);mh=F(mm[1],G);var=F(ss[1],G)-ml*ml
  assert ml>=0 and var>=0
  out.append((down(ml+ml0),up(mh+mh0),up(var+v0)))
 return out
```

In the existing bounds function, replace the single assignment
`ml,mh,var=moments_prefix(rhos,acs,eps)` by
`for ml,mh,var in moments_prefix(rhos,acs,eps):` and indent the
next two statements (ns.append, diff/ads.append) inside that loop.
For each cell extracted from the literal #463 Lean file, restrict
bounds' final options field to the stored h, then run check at a/256.
The following independent selected-depth driver is sufficient:

```python
from bbfm_positive_kernel_scalar import *
import re
from pathlib import Path
s=Path("BBFM7PositiveCarryReplay.lean").read_text()
block=s[s.index("def cells :"):s.index("def chain :")]
cells=[tuple(map(int,m)) for m in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩",block)]
assert len(cells)==55
vals=[]
for l,u,h,a in cells:
 zl=F(1,3)+F(5*l,9*256);zu=F(1,3)+F(5*u,9*256)
 b=bounds(zl,zu)
 b=(*b[:-1],[o for o in b[-1] if o[2]==h])
 v,_=check(b,zl,zu,F(a,256))
 assert v>F(1,20)
 vals.append(v)
print(len(vals),min(vals))
```

The executed session used an equivalent selected-depth-only evaluator.

## Independent finite diagnostic

```python
from fractions import Fraction as F
from itertools import product
from math import prod

def complete(p,K):
 q=p/(1+p);b=(1+p)/(1-p)
 return [(n,F(n),(1-p)*p**n) for n in range(K)]+[
    (K,F(K),p**K*(1-q)),(K,K+b,p**K*q)]
count=0
for p in [F(0),F(1,5),F(1,2),F(3,4),F(99,100)]:
 for K in range(20):
  a=complete(p,K);mu=p/(1-p);v=p/(1-p)**2
  assert sum(w for _,_,w in a)==1
  assert sum(x*w for _,x,w in a)==mu
  assert sum(x*x*w for _,x,w in a)==v+mu*mu
  for L in range(K+1):
   f=lambda n,x:F((L-n)**2)*(x+1)**2 if n<L else 0
   assert sum(w*f(n,x) for n,x,w in a)==(1-p)*sum(p**n*f(n,n) for n in range(K))
   count+=1
print("geometric completions and cutoff identities",count)
checks=paths=0
for h in range(1,4):
 for eps in product(range(2),repeat=h-1):
  d=[2**(h-1-i) for i in range(h)];r=[F(2+i,4+i) for i in range(h)]
  B=[F(i+2,3) for i in range(h)]
  P=[prod(r[i]**d[i] for i in range(j,h)) for j in range(h)]
  C=[sum(B[i]*d[i] for i in range(j,h)) for j in range(h)]
  residues=[]
  for a in product(*(range(x) for x in d)):
   f=[0]+[int(a[i-1]>2*a[i]+eps[i-1]) for i in range(1,h)]
   w=prod(r[i]**a[i]*P[i]**f[i] for i in range(h))
   x=sum(B[i]*a[i]+C[i]*f[i] for i in range(h))
   residues.append((sum(f),w,x))
  for L in range(1,5):
   atoms=list(product(*(complete(p,L) for p in P)))
   G=lambda n:F(1,L+n+1) if n<L else F(0)
   for S in [F(0),F(1),F(4),F(10)]:
    for payoff in [lambda x:max(F(0),x*(x-2*S)),lambda x:max(F(0),x-S)]:
     A=[];num=den=F(0)
     for c,w,x in residues:
      gn=fn=jn=F(0)
      for atom in atoms:
       n=c+sum(t[0] for t in atom)
       y=x+sum(C[i]*atom[i][1] for i in range(h));p=prod(t[2] for t in atom)
       gn+=p*G(n);fn+=p*payoff(y);jn+=p*G(n)*payoff(y)
      assert jn<=gn*fn
      A.append((c,w,fn));num+=w*jn;den+=w*gn
     mx=max(sum(w*f for c,w,f in A if c<=j)/sum(w for c,w,f in A if c<=j) for j in range(h))
     assert num<=mx*den
     lags=[(l,) for l in range(L)]
     for i in reversed(range(h-1)):
      lags=[(j,)+ls for ls in lags for j in range(2*ls[0]+eps[i]+1)]
     nn=sum(G(ls[-1])*prod(r[i]**ls[i] for i in range(h))*payoff(sum(B[i]*ls[i] for i in range(h))) for ls in lags)
     dd=sum(G(ls[-1])*prod(r[i]**ls[i] for i in range(h)) for ls in lags)
     N=prod(1-p for p in P)
     assert (num,den)==(N*nn,N*dd)
     paths+=len(lags);checks+=1
print("finite actual law identities and payoff bounds",checks,"path evaluations",paths)
```

Expected stdout from the executed test:
```
geometric completions and cutoff identities 1050
finite actual law identities and payoff bounds 224 path evaluations 6480
```
