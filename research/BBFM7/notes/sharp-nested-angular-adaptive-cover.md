# Sharp first-moment-only angular mixture and adaptive pivot certificate

Refs #1, #314, #410, #415, #418, #422, #434, #437, #440.
Claim 7305314656. Independent mathematical route on exact
Research-successful #418 head 9b38ff354aec3292f8f64501774bceca348b8604
(run 46598402793). No edits to existing/protected sources.

## 1. New sharp dependence inequality

Let F_i=L_i/M_i be the actual normalized lag at a selected physical
level, 0<=F_i<=1, E F_i<=f_i<=1. Let c_i>=0 denote the directed
extra angular damping in normalized frequency units. Fix s and put
q_i=exp(-c_i*s^2) in [0,1]. The actual simultaneous reward is

    W=prod_i exp(-c_i*s^2*(1-F_i)).

Convexity of exp gives exp(-c_i*s^2*(1-F_i))<=q_i+(1-q_i)F_i.
For any remaining product T in [0,1],

    exp(-c_i*s^2*(1-F_i))*T
       <= q_i*T+(1-q_i)*F_i*T
       <= q_i*T+(1-q_i)*F_i.

Taking the expectation in the SAME dependent path law and recurring
gives E W<=U, where U([])=1 and
U(i::tail)=f_i+q_i*(U(tail)-f_i).
This uses no quadratic angular moment or assumption about independence.

Sort the pairs by f_1<=...<=f_r. Expanding this recurrence gives

    U=f_1 + sum_{j=1}^{r-1}(f_{j+1}-f_j)*exp(-s^2*sum_{i<=j}c_i)
        +(1-f_r)*exp(-s^2*sum_{i<=r}c_i).

All coefficients are nonnegative and sum to one. In fact this is the
SHARP bound among all joint laws on [0,1]^r with the indicated marginal
mean upper bounds: on an auxiliary uniform probability space take
F_i=1{u<=f_i}. Each marginal has mean f_i and the formula equals E W.
This auxiliary extremizer is used only to establish optimality, NEVER
as an assertion about the actual lag law. Hence the bound dominates
the true one-layer and all-layer averaged-cap first-moment chords.
The upper directed quadratures need not preserve this numerical order
exactly; keep the min with the original rounded one-layer payment.

For an interval I and base damping D, put
J(D)=integral_I |s|^r exp(-D*s^2) ds. Integrating gives the positive
mixture with J(D), J(D+c_1), ..., J(D+sum_i c_i) and the same weights.
The rational implementation sums these positive terms exactly and
rounds up only at the end. Unlike expanding a product of marginal
bounds or subtracting two rounded upper moments, this is sound.
The same rule applies to squared rewards, with power=2 inside the
downward rounding of c_i, as in #437 (not twice the power-one rounded
coefficient).

## 2. Literal source transport

Use group_recovery of verified #418 at *every* physical row instead
of choosing one row. For M_i>=L_i>=0, exactly

    (M_i-L_i)o_i+L_i*g_i
       >= M_i*min(o_i,g_i)+(M_i-L_i)*max(0,o_i-g_i).

Sum over all rows of actual_bitSum. The sum of nonnegative extras
at any subset of distinct rows is at most the full extra sum.
The same argument works for angular and Gaussian bit costs.
The existing floor-sensitive coefficient comparison used in
normalized_retained_recovery (#418), or selected_extra (#437),
applies independently to each distinct selected physical row. Thus
all their directed c_i may be charged simultaneously. Sorting the
chosen rows only permutes the product, and never introduces a
duplicate row.

The first-moment cap comes from actual_fraction_mean (#418):
E F_i<=min(1,(3/2)/(p_i M_i)), using actual joint_marginal and the
verified scaled lag moments. Therefore only the already-used
deterministic row/floor comparison is needed, not new probabilistic
inputs. For the mixed signed cubic term apply the existing same-law
Young argument using the power-two nested mixture as the upper
bound on the integrated square. Do not multiply marginal averages.

Candidate declarations in BBFM7NestedAngular.lean:
actual_group_recovery_all, actual_retained_recovery_all,
normalized_retained_all, actual_layerOK, joint_nested_bound,
integrated_nested, payoff_mono. The last three use the literal
jointExpect; integrability is proved by Gaussian domination.
BBFM7DirectedNestedPayoff.lean gives the rational insertion sort,
permutation/ordered checks and positive outward transport payQ_sound.

## 3. Exact executed diagnostics and adaptive cover

Kept every original #422 scalar quantity, all four N bands,
the 9 low / 29 middle slabs, original guard, directed exp/geom,
signed moments, and >9/500 acceptance threshold. Replaced only
reward by the min of the original single-layer reward and the
new positive nested mixture. No sampled real m or lambda.

Recomputed the full first-band fixed 128-cell baseline exactly:
233401866795123669/12500000000000000000, precisely the #422
reported minimum. With nested reward, the fixed first-band
minimum is 1890643438170511241/100000000000000000000.

Adaptive search starts with [1/2,1] independently in each count
band. Accept if the exact margin exceeds 9/500; otherwise bisect
the pivot interval at its exact rational midpoint; stop no later
than depth seven. All four trees cover [1/2,1] exactly, including
all split boundaries. Executed all eight complete searches:

| N band | Old reward adaptive leaves | New reward adaptive leaves | New exact min |
| --- | ---: | ---: | ---: |
| [128,144] | 105 | 89 | 1890643438170511241/100000000000000000000 |
| [144,208] | 84 | 79 | 43311260764725529/2000000000000000000 |
| [208,400] | 61 | 61 | 398617527407836273/6250000000000000000 |
| [400,infinity) | 55 | 55 | 692254888338146349/3125000000000000000 |
| total | 305 | 284 | >9/500 |

No failing final leaves; the new tree depths are 7,7,7,6.
284 versus 512 reduces *candidate heavy replay leaves* by 44.53%.
The nested inequality alone saves 21 leaves compared with the
adaptive baseline (6.89%), not all 228. The actual discovery search
evaluated 564 nodes including rejected internal nodes; a proof
certificate checks only its 284 accepted leaves. Runtime or peak
memory reduction in Lean is NOT established.

The coarsest fixed grids fail the original amin guard and/or the
margin: all 32 first-band cells fail on a 32-cell grid. The adaptive
cover, rather than a claim of unconditional coarse monotonicity,
is needed. No relaxed guard or added reserve assumption is used
in the above results.

BBFM7AdaptivePivotCover.lean contains the exact 284-leaf witness
trees and a candidate generic coverage theorem. The tree alone is
not a proof of scalar acceptance; replay must check the original
(or new stronger) scalar evaluator at every leaf. No native_decide,
external margin table or proof bypass is authorized.

## 4. Exact reproduction

Start with the Python block in
research/BBFM7/notes/integrated-quadratic-angular-envelope.md at
20f976998b0fd66accad5f705a3eeef93f94fa77. Apply the #418 secant-only
arc replacement and the #422 exact directed exp/geom replacements
at 1cb6923a12538215182ddb238f26d8b8b42baf75.
Replace integrated_reward with the following. Mode 0 is the original
single-layer evaluator; mode 1 is the new nested envelope. These
are exact Fraction operations.

~~~python
def integrated_reward(gs,N,a,b,d,r,vu,power=1,mode=1):
    J=moment(d,a,b,r); ans=J; ps=[]
    for row,o,g in gs:
        diff=max(F(0),o-g)
        if not diff: continue
        m0=N/row['tu']-1
        assert m0>0
        f=F(1) if row['pl']==0 else min(F(1),hi(F(3,2)/(row['pl']*m0)))
        c=lo(power*row['tl']*diff*(1-row['tu']/N)/(2*vu))
        if c>0 and f<1:
            ps.append((f,c))
            ans=min(ans,hi(f*J+(1-f)*moment(d+c,a,b,r)))
    if not mode: return ans
    p=F(0); D=d; val=F(0)
    for f,c in sorted(ps):
        assert p<=f<=1 and c>=0
        val+=(f-p)*moment(D,a,b,r)
        D+=c; p=f
    val+=(1-p)*moment(D,a,b,r)
    return min(ans,hi(val))
~~~

Here moment(d,a,b,r)=rawint(d,a,b,r), as in #418.
The adaptive driver (with the original verify return pair) is:

~~~python
from fractions import Fraction as F
from collections import Counter
from replay import verify

def cover(n,u,mode):
    N=F(n); U=None if u==0 else F(u)
    leaves=[]; failures=[]
    def go(a,b,depth):
        margin,_=verify(a,b,N,U,mode=mode)
        if margin>F(9,500):
            leaves.append((a,b,margin,depth))
            return '1'
        if depth==7:
            failures.append((a,b,margin,depth))
            return '1'
        c=(a+b)/2
        return '0'+go(a,c,depth+1)+go(c,b,depth+1)
    tree=go(F(1,2),F(1),0)
    assert not failures
    assert sum(b-a for a,b,_,_ in leaves)==F(1,2)
    print(n,u,mode,len(leaves),min(v for _,_,v,_ in leaves),
          Counter(d for *_,d in leaves),tree)

for n,u in [(128,144),(144,208),(208,400),(400,0)]:
    for mode in [0,1]:
        cover(n,u,mode)
~~~

Tree encoding is preorder, 1 for leaf, 0 for fork. The new tree
strings from the executed exact runs are:

    128 144: 000000110110011011000110110011011000011011001101100011011001100110110000001101100110110001101100110110000110110011011000110110011011000001101100110110001101100111000110110011011
    144 208: 0000001101100110110001101100110110000110110011011000110110011010110000001101100110110001101100110110000110110011011000110110110000110110011011000110110011011
    208 400: 0000011011001100110110000110110011011000110110011011000001101100011011001101100001110110011011000011011001101100011011011
    400   0: 0000011011001101011000011011001101100011011001101100000110110011011000110110011011000011011001101100011011011

## 5. Verification and next step

Local lean/lake/gh not installed; direct git ls-remote fails DNS.
The required check_research.py, Lean compilation, kernel replay and
axiom audit have NOT been run locally. All newly authored Lean proofs
are uncompiled candidates. The external Fraction calculation is
diagnostic evidence, not a kernel proof. This PR adds a distinct
alternative to the #440 assembly; it does not modify the original
checker or claim hlow_margin or RevisedConjecture7.

Next: validate these new modules on the exact head, then instantiate
the selected physical rows (#437), directed quadrature (#434), and
all arc/reference payments (#440) with the new rational positive
mixture. Replay the four candidate trees with the actual full Lean
margin evaluator (the 284 leaves, not external results). Keep #314
and root #1 open until the audited endpoint is integrated.
