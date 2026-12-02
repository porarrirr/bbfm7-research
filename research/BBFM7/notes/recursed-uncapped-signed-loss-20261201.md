# BBFM7: uncapped two-stride signed-loss ledger by literal lag recursion

Claim: #454 (comment 7309032950). Related: #478, #493. Parent: #410 at
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (Research CI success).
This is a draft: the new Lean module has not been kernel checked.

## Obstruction and new argument

The moderate saddle (m >= 2048, 1/3 <= z <= 8/9) is still open.
The #493 single uncapped ledger accepts 62 of 115 cells. Its accepted
version requires three row bands. We instead use just the first two
strides of the multiscale survival bound on the fine prefix, and
propagate literal conditional lag moments for the tail, rather than
using the same uniform scaled constant at every depth.

Put r_i = rho(z^(2^i)), g(r) = r/(1-r), h(r) = r(1+r)/(1-r)^2.
The conditional excess has survival <= r_i^j by the source weight
ratio. In particular the actual conditional lag with forced loss c
has first and second moments bounded by c+g and c^2+2cg+h.
At level zero c=0; at a child c <= (ell_parent+1)/2, including odd
parent rows. Integrating the conditional inequalities against the
actual law proves the recursions

    L_0 = g(r_0), Q_0 = h(r_0)
    L_(i+1) = (L_i+1)/2 + g(r_(i+1))
    Q_(i+1) = (Q_i+2L_i+1)/4 + (L_i+1)g(r_(i+1)) + h(r_(i+1)).

No independence of actual lags is used. The deterministic row capacity
2^i ell_i <= m then yields

    E ell_i <= L_i
    E ell_i^2 <= min(Q_i, (m/2^i)L_i).
    E ell_i^2 / m <= min(Q_i/M, L_i/2^i)     (m >= M > 0).
    E ell_i / sqrt(m) <= min(L_i/sqrt(M), sqrt(L_i/2^i)).

The new Lean module BBFM7RecursedLagEnvelope formalizes the first
two (unscaled) bounds in actual_path_moments and
actual_joint_lag_moments, with no unproved comparison-law or row-cap
premise. The normalized versions follow by division and Cauchy-Schwarz.

For a prefix of h levels, let B_i be the nonnegative outward upper
bound for the actual loss coefficient 2*2^i*(p_i-p_(i+1)). The
already-proved multiscale conditional tail inequality with just two
strides gives survival T_i(j)=r_i^j*r_(i+1)^floor(j/2) (with outward
upper r_i; use 1 for an omitted second stride). The independent
comparison innovations G_i have these survivals. Conditional
stochastic domination and backward conditioning dominate every
increasing function of the fine loss by the corresponding function of

    Z = sum_{i<h} B_i*(1-2^(-i))
          + sum_{j<h} G_j * sum_{j<=i<h} B_i*2^(j-i).

Independence belongs only to the comparison innovations. With r,s
the two outward ratios and q=r^2*s, grouping even/odd integers gives
A=sum_{j>=0} T(j)=(1+r)/(1-q) and
H=sum_{j>=0} j*T(j)=r/(1-q)+2*(1+r)*q/(1-q)^2.
Thus the exact mean is A-1 and variance is 2H-(A-1)-(A-1)^2.
No carry-class or dyadic block enumeration is needed.

Let mu and var denote the mean and variance of Z. For S>=0,
E[(Z-S)_+^2] <= var+(mu-S)_+^2 (split mu<=S and mu>S).
Also E[(Z-S)_+] <= (sqrt(var+(mu-S)^2)+mu-S)/2.
For the omitted tail, use Minkowski and the new literal marginal
bounds, taking the minimum with the earlier uniform scaled bounds.
The part at strides >=512 keeps the #478/#493 padding; the previously
derived bound 6*512*(8/9)^512/(1-2*(8/9)^512) < 10^-18 for the
normalized squared tail justifies the 10^-9 L2 padding at paper level.
With normalized tail L2 bound t and mean bound t1, the signed
payments satisfy

    q <= (sqrt(var+(mu-S)_+^2)/sqrt(M)+t)^2
    p <= (sqrt(var+(mu-S)^2)+mu-S)/(2*sqrt(M))+t1,

since (D(D-2S))_+ <= (D-S)_+^2 and the positive part is subadditive.
These are the payments in the #478 scalar ledger.

## Exact rational diagnostic

At M=2048, no upper row bound, the old #493 ledger fails 53 cells.
The exponential stop-loss attempt (216 exact finite MGF checks)
did not close those failures. The new recursion with the full
multiscale comparison accepts all cells, minimum
637089870776519861/20000000000000000000.
Using only the two-stride comparison above accepts all 115 cells too,
and every cell improves on the old uncapped ledger. Exact minimum:

    730273152279891339 / 25000000000000000000 > 29/1000.

The entire original partition of [1/3,8/9], not a sample of rows,
is used. The recursion provides row-uniform bounds at the paper level.
This diagnostic does not establish the Lean Fourier theorem.

To reproduce, use the standalone Python block in the immutable #493
note at 4c7d259d7db78514d46bd8a96ab1704d9bc115ac,
research/BBFM7/notes/multiscale-binary-survival-moments.md.
Keep its Fraction arithmetic, rounding helpers, rows, cell and RUNS.
Replace its moments function with the following. For the diagnostic
set M=2048 and U=None and check the 115 cells. (If using the earlier
cell function that also returns q,p and prefix indices, take its first
component as the signed margin.)

```python
def two_mom(r, s):
    q = r*r*s
    if r >= 1 or q >= 1:
        return None
    A = (1+r)/(1-q)
    H = r/(1-q)+2*(1+r)*q/(1-q)**2
    mu = A-1
    var = 2*H-mu-mu*mu
    assert mu >= 0 and var >= 0
    return mu, var

def moments(lo, hi, M, U):
    assert U is None
    rs = rows(lo, hi)
    S = 4/(1-lo)
    qmin = pmin = None
    qp = pp = 0
    lagmom = []
    L = Q2 = F(0)
    for i, row in enumerate(rs):
        r = row[10]
        if r >= 1 or (i > 0 and lagmom[-1] is None):
            lagmom.append(None)
            continue
        g = r/(1-r)
        h2 = r*(1+r)/(1-r)**2
        if i == 0:
            L, Q2 = up(g), up(h2)
        else:
            L, Q2 = up((L+1)/2+g), up((Q2+2*L+1)/4+(L+1)*g+h2)
        lagmom.append((L,Q2))
    for h in range(1,len(rs)+1):
        mu = sum(row[9]*(1-F(1,2**i)) for i,row in enumerate(rs[:h]))
        var = F(0)
        for i in range(h):
            mm = two_mom(rs[i][10], rs[i+1][10] if i+1<len(rs) else F(1))
            if mm is None:
                break
            c = sum(row[9]/2**j for j,row in enumerate(rs[i:h]))
            mu += c*mm[0]
            var += c*c*mm[1]
        else:
            tail = tailmean = F(1,10**9)
            for w,p,P,q,R,v,V,u,W,B,r,pu in rs[h:]:
                mul = 2*w if p==0 else min(2*w,B/p)
                bb = up(mul*min(su(F(3,M)),su(F(3,2)*pu/w)))
                aa = up(mul*min(F(3,2)/sl(M),su(F(3,2)*pu/w)))
                lm = lagmom[w.bit_length()-1]
                if lm is not None:
                    L,Q2 = lm
                    bb = min(bb,up(B*min(su(Q2/M),su(L/w))))
                    aa = min(aa,up(B*min(L/sl(M),su(L/w))))
                tail += bb
                tailmean += aa
            second = up(var+max(F(0),mu-S)**2)
            first = up((su(var+(mu-S)**2)+mu-S)/2)
            q = up((su(second)/sl(M)+tail)**2)
            p = up(first/sl(M)+tailmean)
            if qmin is None or q<qmin: qmin,qp=q,h
            if pmin is None or p<pmin: pmin,pp=p,h
            continue
        break
    assert qmin is not None and pmin is not None
    return qmin,pmin,qp,pp
```

## Remaining proof obligations

* Compile and kernel-check BBFM7RecursedLagEnvelope.lean.
* Formalize the two-stride comparison's closed mean and variance,
  conditional monotone coupling and normalization of the tail payments.
* Prove the rational replay soundness and the #478 signed-integral
  bridge in Lean, then close the moderate saddle and combine the
  other regimes. The scalar diagnostic does not replace these steps.

Lean/Lake/elan/gh are absent locally and direct Git DNS resolution
failed; the mandatory local check_research.py --base origin/main
cannot run here. Connector-equivalent branch, claim and draft PR are
used. The parent CI success is not verification of this new module.
No sorry, axiom or native_decide is introduced.
