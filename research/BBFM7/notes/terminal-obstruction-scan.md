# Exact scan evidence for the two terminal obstructions

Date: 2026-11-30. Branch evidence only; this is computation, not a proof.

After commit `076a1cd` compressed the terminal problem to
`Swarm.BBFM7.VariationSlopeReduction.VariationAndSlopeObstructions`, the two
remaining families were scanned with exact integer arithmetic and exact rational
envelope gaps by `research/BBFM7/terminal_obstruction_scan.py`.

## Corrected-source variation

For `P=(1+X)*residual (2*r)` (equivalently the center-corrected source), the
scan tested every lower-half index required by
`residual_pc_of_corrected_variation`, for `10 ≤ r ≤ 80` at the required strength
`p=4*r+2` (the `m=r+1` instance uses `p=4*m-2`).  All 71 values passed; there
were no failing indices and no nonpositive budgets.  The largest variation/budget
ratio was usually exactly `1/3` at the boundary `k=0`; interior ratios were below
that in the non-dyadic cases tested.  In particular the first genuinely terminal
input `r=49` (`n=98`, `p=198`) passed all 273 tested indices, and the dyadic case
`r=64` (`n=128`, `p=258`) passed all 448 tested indices.

## Slope proximity

The exact integer scan of the second obstruction tested all `1 ≤ k ≤ center(2*m)`
for `10 ≤ m ≤ 80`.  There were no failures.  The maximum observed LHS/RHS ratio
was about `0.2748240339` (`m=10`, `k=3`); for `50 ≤ m ≤ 80` it decreased from
about `0.1386068359` to `0.1194234802`, with worst edge index typically `k=4`.
Dyadic central spikes occurred at `m=32` (`ratio≈0.2205475893`, `k=131`) and
`m=64` (`ratio≈0.1888385075`, `k=329`), but remained far below the required
threshold `1`.

## Consequence

The scans do not prove either obstruction.  They do rule out a near-tight
obstruction in the tested range: a uniform proof can tolerate roughly a factor
of three slack in slope proximity, while the variation boundary ratio `1/3` is
an exact algebraic feature of `k=0` rather than evidence of failure.  The
remaining proof problem is therefore structural/dyadic control, not rescue by a
marginally stronger parameter.

## Reproduction

Run the embedded exact-arithmetic scanner with `python3` after saving this block:

```python
#!/usr/bin/env python3
"""Exact integer/rational scan evidence for the two terminal BBFM7 obstructions.
This is research evidence only; it is not part of the Lean proof."""
from math import comb
from fractions import Fraction
import sys,time

def mul_sparse_even(a,L):
    # sum_{r=0}^{L-1} x^(2r) a
    out=[0]*(len(a)+2*(L-1))
    for r in range(L):
        sh=2*r
        for i,v in enumerate(a): out[i+sh]+=v
    return out

def mul_binom_comp(a,r):
    # (1+x)^r * a(x^2)
    b=[]
    for i,v in enumerate(a):
        if v: b.append((2*i,v))
    out=[0]*(2*(len(a)-1)+r+1 if a else r+1)
    # sparse direct convolution
    for sh,v in b:
        for j in range(r+1):
            out[sh+j]+=v*comb(r,j)
    return out

def trim(a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a

def numbs(N):
    arr=[None]*(N+1); arr[0]=[1]
    for n in range(1,N+1):
        if n%2:
            arr[n]=arr[n-1]
        else:
            m=n//2-1
            prev=arr[2*m]
            half=arr[m+1]
            L=2*((m+1)&-(m+1))
            a=mul_sparse_even(prev,L)
            b=mul_binom_comp(half,2*m+2)
            zlen=max(len(a),len(b))
            a += [0]*(zlen-len(a)); b += [0]*(zlen-len(b))
            arr[n]=trim([x+y for x,y in zip(a,b)])
            print('n',n,'deg',len(arr[n])-1,file=sys.stderr)
    return arr

def center(n):
    return sum((1<<j)*(n//(1<<(j+1))) for j in range(n.bit_length()+1))

def residual(P,c):
    a=sum((-1)**k*v for k,v in enumerate(P))
    Q=P[:]
    sign=(-1)**c
    if c<len(Q): Q[c]-=sign*a
    # divide by x+1 low-to-high
    out=[]
    rem=0
    for x in Q[:-1]:
        q=x-rem
        out.append(q)
        rem=q
    # exactness optional
    # print('lastcheck',Q[-1]-rem)
    return trim(out)

def scan(arr,n,p):
    P=residual(arr[n],center(n))
    # gap env e_k based on r_k,r_{k+1}; for zero-pad, use all lower half nonnegative quotient support
    r=[Fraction(x) for x in P]
    def env(k):
        x=r[k] if k<len(r) else Fraction(0)
        y=r[k+1] if k+1<len(r) else Fraction(0)
        if x+y==0:return Fraction(0)
        return x*y/(x+y)+x*y*(x-y)**2/((p-2)*(x+y)**3)
    g=[]
    for k in range(len(r)+1):
        e=env(k); eb=env(k-1) if k else Fraction(0)
        g.append((r[k] if k<len(r) else Fraction(0))-e-eb)
    def val(f,k):
        return f[k] if 0<=k<len(f) else Fraction(0)
    def diff(f,k):return val(f,k)-val(f,k-1)
    maxrat=Fraction(0); worst=None; fail=0; tested=0; posbud=0
    D=len(P)-1
    for k in range(D//2+1):
        v=Fraction(0)
        # second differences j=0..k, zero padded carefully
        for j in range(k+1):
            v += abs(val(g,j)-2*val(g,j-1)+val(g,j-2))
        bud=2*g[k]+diff(g,k)
        tested+=1
        if bud>0:
            posbud+=1
            rat=v/bud
            if rat>maxrat:maxrat=rat;worst=k
        if not v<=bud:
            fail+=1
    return tested,fail,posbud,maxrat,worst,len(P)-1


def corrected(P,c):
    a=sum((-1)**k*v for k,v in enumerate(P))
    Q=P[:]
    if c<len(Q):Q[c]-=(-1)**c*a
    return Q

def scan_corr(arr,r,p):
    n=2*r; c=center(n); P=corrected(arr[n],c); D=len(P)-1
    rr=[Fraction(x) for x in P]
    def env(k):
        x=rr[k] if k<len(rr) else Fraction(0); y=rr[k+1] if k+1<len(rr) else Fraction(0)
        return Fraction(0) if x+y==0 else x*y/(x+y)+x*y*(x-y)**2/((p-2)*(x+y)**3)
    g=[]
    for k in range(len(rr)+1):
        g.append((rr[k] if k<len(rr) else Fraction(0))-env(k)-(env(k-1) if k else Fraction(0)))
    def val(k):return g[k] if 0<=k<len(g) else Fraction(0)
    maxrat=Fraction(0); worst=None; fail=[]; tested=0; negbud=[]
    negmass=Fraction(0); negmax=Fraction(0); negworst=None
    # lower half condition in theorem: 2k ≤ degree of residual = D-1 = 2c-1, so k<c
    for k in range(c):
        sd=val(k)-2*val(k-1)+val(k-2)
        if sd<0:negmass+=-sd
        v=sum(abs(val(j)-2*val(j-1)+val(j-2)) for j in range(k+1))
        bud=2*val(k)+val(k)-val(k-1)
        tested+=1
        if bud<=0:negbud.append(k)
        rat=v/bud if bud>0 else Fraction(999999)
        if rat>maxrat:maxrat,worst=rat,k
        if val(k)>0 and negmass/val(k)>negmax:negmax,negworst=negmass/val(k),k
        if not v<=bud:fail.append(k)
    return dict(n=n,r=r,p=p,c=c,D=D,tested=tested,fail=fail,negbud=negbud,max=float(maxrat),worst=worst,negmax=float(negmax),negworst=negworst)


def conv_sparse_jump(a,L):
 return mul_sparse_even(a,L)
def smoothing(a,r):
 return mul_binom_comp(a,r)
def coeff(P,k):return P[k] if 0<=k<len(P) else 0

def scanm(arr,m):
 A=conv_sparse_jump(arr[2*(m-1)],2*((m)&-(m))) # jumpLength(m-1)=2*v2(m)
 B=smoothing(arr[m],2*m)
 c=center(2*m)
 rows=[]; fail=[]; maxrat=0.0; worst=None; signs={}
 for k in range(1,c+1):
  a0,a1,a2=coeff(A,k-1),coeff(A,k),coeff(A,k+1)
  b0,b1,b2=coeff(B,k-1),coeff(B,k),coeff(B,k+1)
  x=a0*b1-b0*a1
  y=b2*a1-a2*b1
  lhs=2*x*y
  rhs=a1*a1*(b1*b1-b0*b2)
  rows.append((k,x,y,lhs,rhs))
  if lhs>rhs:fail.append(k)
  if rhs:
   rat=lhs/rhs
   if rat>maxrat:maxrat,worst=rat,k
  signs[k]=(x>0)-(x<0),(y>0)-(y<0)
 return dict(m=m,maxrat=maxrat,worst=worst,fail=fail,rows=rows,A=A,B=B)


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 160
    arr = numbs(N)
    print("corrected-source variation, p=4r+2")
    for r in range(10, N // 2 + 1):
        print(scan_corr(arr, r, 4 * r + 2))
    print("slope proximity")
    for m in range(10, N // 2 + 1):
        z = scanm(arr, m)
        print(m, "max", z["maxrat"], "at", z["worst"], "fail", len(z["fail"]), "center", center(2*m))
```

## Verified boundary reduction

The scan motivated a proof of the boundary case. `Swarm.BBFM7.VariationBoundary.corrected_variation_budget_zero` proves the corrected-source variation budget at `k=0` for every `r ≥ 2` at parameter `4*r+2`; the proof uses only the exact first-moment balance and a crude positive-envelope estimate. Consequently `terminal_variation_budget_zero` discharges the `k=0` instance of the terminal family for every `m ≥ 50`.

`Swarm.BBFM7.VariationBoundary.revisedConjecture7_of_interior_variation_and_slope` therefore strengthens the terminal compression: it proves `BBFM.RevisedConjecture7` assuming corrected-source variation only for positive lower-half indices (`1 ≤ k`) plus the same slope-proximity family. This is still a conditional reduction, not a terminal proof.

## Negative second variation

`Swarm.BBFM7.VariationBoundary.variationBudget_iff_negVariation` rewrites the variation budget exactly as

```text
negVariation (polyGap p P) k ≤ polyGap p P k
```

so positive second differences cancel against the first-difference term in the original budget.  The dangerous part is only the cumulative negative second variation of the known gap sequence.

The embedded scanner now also reports `negmax`; in this form the scan passed for every lower-half index with `10 ≤ r ≤ 80`.  The maximum negative-variation/gap ratio was below `0.10` throughout the terminal range `45 ≤ r ≤ 80`: examples are `0.0258248030` at `r=49`, `0.0263716840` at `r=50`, `0.0939636438` at the dyadic case `r=64`, and `0.0462723649` at `r=80`.  Thus the terminal input is not merely numerically true; in negative-variation form it has roughly an order-of-magnitude margin in the tested terminal range.  Dyadic spikes remain visible but decrease after each power-of-two block.

The remaining variation proof can therefore be framed as a concave-run/negative-curvature budget rather than control of all signed second differences.

## Induction-aware form

`Swarm.BBFM7.InductiveResidualReduction.correctedBinaryLogConcavity_of_inductiveNegativeVariation_and_slope` sharpens the reduction further.  In the strong double-PC induction, the preceding even numerator invariant

```text
PowerConcave (4*(m-1)-1) (numB (2*(m-1)))
```

is already available.  The remaining reverse variation obligation may therefore use that invariant as a hypothesis while controlling positive-index negative variation of the corrected-source gap.  This framing matters because reverse Bernoulli convolution is not closed under power-concavity for arbitrary positive symmetric inputs; the proof must use actual binary-recurrence structure, not merely a generic transfer theorem.

Thus the current terminal frontier can be read as:

1. induction-aware negative second variation control for corrected sources, and
2. slope proximity of the geometric and smoothing summands (strictly below the center once the center compression in PR #80 is integrated).

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
