# Exact excess decoding, stationary fine-tail law, and compressed signed-deficit replay

Root #1, task #314, claim 7303291718. Pinned parent #416
7d2e5826cb262819aa1f253c3faf90ecfef01390, exact-head Research
46590379697 success. This work addresses the remaining actual signed
deficit transport; it does not change N cutoff, saddle, source polynomial,
or curvature objective. #410 and #418 remain separate branches.

## 1. Exact decoder, no affine coupling premise

At a level with row M and available prefix a<=M, actual excess e
lies in 0..a. The lag is M-(a-e) and the child prefix is floor((a-e)/2).
Extend to arbitrary comparator excess e by natural saturated subtraction.
This decoder is coordinatewise increasing in the excess sequence (and
antitone in the initial prefix a). The exact source pushforward follows
by induction on depth, expanding the literal conditional weighted sum
only on its support. In particular it works on the same jointExpect as
the Fourier argument, not an independently postulated path distribution.

For row-independent upper capacities K_i, let
D_i=min(K_i,ceil(D_(i-1)/2)+e_i), D_(-1)=0.
For any m>=a>=0 and l=M-(a-e), the child minimum lag satisfies
floor(M/2)-floor((a-e)/2)<=ceil(l/2). Induction yields actual decoded
lags <= D, even for infeasible comparison excesses. No floor error
random variable or separate coupling assumption is introduced.

The verified #416 actual_excess_product_le now applies to ANY
coordinatewise increasing payoff of the decoded lag sequence.
For z in (0,1], all literal coefficients
a_i=lambda*2*2^i*(p(z^(2^i))-p(z^(2^(i+1)))) are nonnegative.
With outward upper coefficients c_i, capacities K_i and likelihood
ratios r_i, the actual X=lambda*meanLoss is therefore dominated for
nonnegative-domain increasing payoffs by sum c_i D_i. The three needed
payoffs are F2(x)=max(16,(x-4)^2), H1(x)=(x-4)_+,
H2(x)=H1(x)^2. F2 is constant on [0,8] and increasing thereafter.
The actual signed square is <= F2(X), not assumed monotone.

New Lean candidates in BBFM7ExactExcessDecoder:
actualExcessJoint_decode, actual_lag_product_le, decode_le_upper,
scoreEval_eq, source_score_comparison, actual_signed_deficit_budgets.
Their right sides are explicit recursive finite geometric expectations.
The remaining r/K/c hypotheses are deterministic scalar outward bounds,
not actual-path moment assumptions. They have not yet been kernel
checked on this head.

## 2. Stationary fine-prefix survival bound

Let q=8/15, r=3/4. The actual conditional excess tail is <=q^h
when rho(z_i)<=q, by zero padding and the verified finite shift estimate.
A child lag with previous lag p has survival at n bounded by
q^(n-ceil(p/2)) (saturating the exponent at zero).

Suppose the preceding lag has survival <=r^max(0,n-2).
Define B_0=1 and B_(n+1)=q B_n+(1-q) r^max(0,2n-1).
The equality
q^max(0,n+1-ceil(p/2))
 = q*q^max(0,n-ceil(p/2))+(1-q)*1[p>=2n+1]
shows, by expectation under the *actual* marginal and induction on n,
that the next survival is <=B_n.
B_1=1, B_2=q+(1-q)r<=1,
B_3=q B_2+(1-q)r^3<=r.
For n>=3, assuming B_n<=r^(n-2),
B_(n+1)<=r^(n-2)*(q+(1-q)r^(n+1))<=r^(n-1),
since q+(1-q)r^4<r. At the root q^n<=r^max(0,n-2).
Consequently for every finite depth with rho(z_i)<=q,
Pr(actual L_i>=n)<=r^max(0,n-2).
Equivalently the actual lag is stochastically dominated by 2+Geom(r)
on the nonnegative integers, regardless of m or depth. The criterion
holds for all z_i>=3/5, z_i<=1 by the existing rho_fine_upper.

This yields an initial comparison variable for the selected relative
levels even if the actual fine prefix has arbitrarily many layers.
If no preceding fine level exists, start at zero; the same comparator
is still valid. Conditional excess comparison for the remaining
coordinates is performed backwards for an increasing payoff; at the
end the initial lag can be replaced by the stationary upper law.
Only comparator variables, NOT actual lags, are independent.

New Lean candidate BBFM7FineLagStationary proves the actual conditional
tail, exact pathExpect_next, recurrence invariant and fine_lag_tail_of_tilt.
The finite-to-infinite initial comparator use and clipping residual still
need a Lean connection to the relative-level checker.

## 3. Compression with nonnegative moment payments

Use grid G=32 and upward-round each nonnegative increment c_i D_i to
an integer multiple of 1/G. Keep the previous lag p as the Markov state.
For each p store the score distribution only for scores <8G. For larger
scores keep mass P0, first M1 and second M2 moments of U=G*(score-8)>=0.
For an integer nonnegative increment h, before weighting,
(P0,M1,M2) -> (P0,M1+hP0,M2+2hM1+h^2 P0).
This identity is exact, including arbitrary distributions within a
bucket. Upon a transition from low to high use U=newscore-8G.
The high-bucket readouts are
F2=H2=16P0+(8/G)M1+M2/G^2,
H1=4P0+M1/G.
All updates/readouts have nonnegative coefficients. Thus an integer
fixed-point implementation rounds each probability and each aggregate
component outward, with no subtraction of uncertain upper masses.
Only 8G low score bins and three high moments per lag are needed,
independent of the maximum attainable accumulated score.
The Lean module supplies the exact algebraic update/readout lemmas;
the concrete DP state/table implementation and its induction are NOT
yet Lean-verified. The scalar recursive scoreEval has its own semantic
connection theorem candidate, independent of this optimization.

## 4. Independent diagnostics

Executed Python Fraction/integer checks:
- Exhaustive supported paths for m=0..32 at full depth: 14,583, exact
  reconstruction and coordinatewise upper carry comparison all pass.
- 40 literal source law cases (m=3,4,5,6,7,8,10,12,15,16 and
  z=1,3/4,1/2,1/8, lambda=1/8): 120 signed-deficit comparisons pass.
  These are sanity diagnostics, NOT small-tilt N>=128 acceptance.
- Compressed exact distribution versus brute independent excess paths:
  28,808 paths across the 40 cases; 32,292 more in 18 cases designed
  to cross score eight. Exact agreement for all three payoffs.
- Stationary scalar recurrence: 512 exact rational thresholds pass
  (the mathematical induction above is the all-threshold argument).

Then evaluated the actual worst finite pivot box of #416:
u=[11/16,89/128], N=[128,144]. Retained exactly the #416 outward
coefficient/ratio boxes, fine omitted displacement pad, and coarse
capacity tail. Use stationary initial lag clipped at 64 and the
same finite/truncated or clipped geometric comparison as #416.
For clipping error, integer ceil contraction obeys
ceil((p+h)/2)-ceil(p/2)<=h; clipping discrepancies can propagate
without amplification. Pay L2 residual of each clipped variable
times sum of all remaining coefficients, using the triangle inequality.
For Y=2+Geom(r), ||(Y-64)_+||_2^2=r^62*r(1+r)/(1-r)^2.
For G~Geom(R), ||(G-64)_+||_2^2=R^64*R(1+R)/(1-R)^2.
No residual independence needed. For finite truncated geometrics with
K<=512 there is no clipping.

Exact outward replay with cap cut 2:
A=45878771938814114367/10^20,
An=27212895836142390689/10^20,
Ap=3789093855534142831/10^19.
Maximum number of stored scalar components 6128.
Exact outward replay with cap cut 3:
A=11324268084090106623/25000000000000000000,
An=12378029179192132301/50000000000000000000,
Ap=9098688776492193009/25000000000000000000.
Maximum stored scalar components 7679.
New minima approx (.4529707234,.2475605836,.3639475511),
versus #416-style previous direct convolution approx
(.4755220683,.2703618528,.3978020871). All three new bounds are smaller.
These are only the actual displacement payments on that worst box,
not a new curvature replay on all 192 boxes. Existing Gaussian/signed
arc comparison and outward primitives are still needed.

## 5. Exact worst-box reproducer

Extract the Python block in research/BBFM7/notes/shift-four-direct-tail-payment.md
on the pinned #416 head into a module named direct416.py. Use its exact
lo, hi, sqrtlo, sqrthi, rows, ceil, Q, P, GRID, F and direct_dom routines.
The code below reproduces the new bounds (the state-count diagnostic
counts low masses and three high components, not bytes).

```python
from direct416 import F, Q, P, GRID, rows, lo, hi, sqrtlo, sqrthi, ceil, direct_dom
from collections import defaultdict
from functools import lru_cache

def cdiv(x,y=P):return (x+y-1)//y

def geom_probs(r,K):
 H=K if K<=512 else 64
 R=int(r*Q); assert F(R,Q)==r
 vals=[];l=h=Q
 for _ in range(H+1):
  vals.append((l,h));l,h=l*R//Q,cdiv(h*R,Q)
 if K<=512:
  den=sum(x[0] for x in vals)
  return [cdiv(P*v,den) for _,v in vals],F(0)
 ps=[cdiv(P*v*(Q-R),Q*Q) if g<H else cdiv(P*v,Q)
     for g,(_,v) in enumerate(vals)]
 return ps,sqrthi(F(vals[-1][1],Q)*r*(1+r)/(1-r)**2)

def dp_bound(rs,N,U,cut):
 sel=[r for r in rs if r['j']<=cut]
 base=F(1,10**8)+sum(hi(r['ac']*U/r['tl'])
                      for r in rs if r['j']>cut)
 coeffs=[x['ac'] for x in sel];csum=sum(coeffs)
 r=F(3,4)
 init={n:ceil(P*((1-r)*r**(n-2) if n<64 else r**62))
       for n in range(2,65)}
 residual=F(4,3*4096**2)+sqrthi(r**62*r*(1+r)/(1-r)**2)*csum
 H=8*GRID;s=ceil(base*GRID)
 low={(p,s):v for p,v in init.items()} if s<H else {}
 high={p:(v,v*(s-H),v*(s-H)**2) for p,v in init.items()} if s>=H else {}
 maxstates=0
 for i,row in enumerate(sel):
  tl,ac,r=row['tl'],row['ac'],row['r']
  K=int(U/tl);pr,rem=geom_probs(r,K)
  residual+=rem*sum(coeffs[i:])
  shifts=[ceil(ac*GRID*l) for l in
   range(min(K,max([p for p,_ in low]+list(high)+[0])//2+1+len(pr))+1)]
  @lru_cache(None)
  def trans(p):
   L=defaultdict(int)
   for e,w in enumerate(pr):L[min(K,(p+1)//2+e)]+=w
   return tuple((l,w,shifts[l]) for l,w in L.items() if w)
  nl=defaultdict(int);nh=defaultdict(lambda:[0,0,0])
  for (p,s),v in low.items():
   for l,w,ds in trans(p):
    t=s+ds;a=v*w
    if t<H:nl[l,t]+=a
    else:
     u=t-H;a0=nh[l];a0[0]+=a;a0[1]+=a*u;a0[2]+=a*u*u
  for p,(a,b,c) in high.items():
   for l,w,ds in trans(p):
    a0=nh[l];a0[0]+=w*a;a0[1]+=w*(b+ds*a)
    a0[2]+=w*(c+2*ds*b+ds*ds*a)
  low={k:cdiv(v) for k,v in nl.items()}
  high={k:tuple(cdiv(x) for x in v) for k,v in nh.items()}
  maxstates=max(maxstates,len(low)+3*len(high))
 a2=an=ap=0
 for (_,s),v in low.items():
  x=s-4*GRID;a2+=v*max((4*GRID)**2,x*x)
  an+=v*max(0,x);ap+=v*max(0,x)**2
 for a,b,c in high.values():
  val=16*GRID*GRID*a+8*GRID*b+c
  a2+=val;an+=4*GRID*a+b;ap+=val
 A=hi((sqrthi(F(a2,P*GRID**2))+residual)/sqrtlo(N))
 An=hi((F(an,P*GRID)+residual)/sqrtlo(N))
 Ap=hi((sqrthi(F(ap,P*GRID**2))+residual)/sqrtlo(N))
 print(cut,maxstates,A,An,Ap)
 return A,An,Ap

rs=[dict(x) for x in rows(F(11,16),F(89,128))]
N,U=F(128),F(144)
for cut in (2,3):
 old=direct_dom(rs,N,U,cut,F(4))
 new=dp_bound(rs,N,U,cut)
 assert all(a<=b for a,b in zip(new,old))
```

## 6. Verification boundary

Local Lean/Lake/gh unavailable; direct git ls-remote failed DNS.
Mandatory check_research.py, kernel replay and axiom audit were not run
locally. Request exact-head Research CI and peer review. New files only,
stacked on verified #416, no protected changes. Do not merge before
verification. Full relative-level interval soundness, finite-state DP
soundness and all-cell acceptance, signed-integral assembly, and
hlow_margin remain open. This is not Swarm.Results.BBFM7.proof.
