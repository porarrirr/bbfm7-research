# Actual source composition edge through 99

Root #1, #288, #293, #297, #348, #353. Claim 7301502168.
Stacked on pinned CI-successful #293 bad6e6b05d90480ddfbe0b779788090aa8c2e77d
(Research 46565729292). Unchanged modules from verified #291
6be3974195969e66115de0d84e4ffa6a4869264f (46559495677),
#297 f0f5ad2604de2999da958b5b83b27668666289f4 (46566869215),
and #348 da2d5c11aedb711036745eec452e64b713cc6d07 (46575812267).
The new Lean code is a proof candidate; local kernel execution unavailable.

## What is discharged mathematically

The actual half-block H(M,s,l) is [X^l](tailHalf M s * numB s).
For any actual partition p of s, multiply its summand by the
nonnegative complementBits of #291, which has constant coefficient 1.
The resulting polynomial is tailHalf M s times uniform(2^(s+1))^s.
It is the product of exactly M 0/1 coefficient columns. Thus its
degree-l coefficient is bounded by M.multichoose l, using #297's
verified append_column and induction over the literal tail. Sum over
the actual partition set:

    H(M,s,l) <= b(s) * M.multichoose l.

This proves the literal upper hypothesis, not just a generic column lemma.

For the leading sum L_r= sum_s b(s) choose(2s,r), the verified
gap moment theorem of #232/#293 gives L_(r-1)<=rho(M,r)*L_r where
rho(M,1)=1/M and rho(M,r)=r^2/((r-1)(2M-r)) for r>=2.
Write M0=2048. For 1<=r<=100, M>=M0,

    M*rho(M,r) <= M0*rho(M0,r),
    rho(M,r) <= rho(M0,r).

For r>=2 the first follows by cross-multiplying
M*(2M0-r)<=M0*(2M-r), i.e. r*(M-M0)>=0; for r=1 it is equality.
Use this to bound ((M+l)/(l+1))*rho(M,t)*rho(M,v) by its
M0 counterpart: (M+l)*rho(M,t)<= (M0+l)*rho(M0,t),
then multiply by the decreasing second reverse factor. The exact
multichoose recurrence and two successive reverse leading inequalities
prove by induction

    M.multichoose l * L_(r-2l) <= weight(M0,r,l)*L_r.

No finite sampling in M is needed. This is the row-uniform connection
of the exact degree-dependent weights to the actual source law.

At occupied slice l set h=k-2l, D=(M-s)/M, U=(k/h)*(s/M-(h-1)/(2M)).
For k<=99 and M>=2048, U+(k/h)D >= 1-(k-1)/4096
because k/h>=1 and (h-1)/(2M)<=(k-1)/4096<1.
The unnormalized deficit in each slice is at most
M.multichoose l * L_(h-1) * k/h^2 by the verified first gap moment.
Thus the actual joint first moment is bounded below by #297's
meanLower times the actual coefficient at k-1, including all slices.
The second moment about one uses the verified #293 slice_error_bound
argument with only the k range relaxed to 99; its proof needs
degree<=2M, not k<=31. Sum with the degree-specific weights. The new
boundary slice is bounded by weight(M0,k+1,(k+1)/2)*L_(k+1), and the
verified two leading upper steps pay L_(k+1) <= (2M/k)^2 A_(k-1).

Consequently #293's exact joint Turan argument, applied to #297's
already verified fixed2048 rational budget, gives

    A_k^2 <= 32*(k+1)*(A_k^2 - A_(k-1)*A_(k+1))

for every M>=2048 and 4<=k<=99. The k=1..3 cases reuse the verified
source_edge of #293. This supplies exactly the edge part needed by
#348 lower_integer_partition. No previous-row LC/PC hypothesis, no
positive-core approximation, no numerical premise in the endpoint.

## New Lean candidates

- BBFM7CompositionSourceColumns.literal_halfBlock_multichoose.
- BBFM7CompositionSliceTransport.composition_drop.
- BBFM7CompositionEdgeMoments.joint_mean_lower99 and joint_error99.
- BBFM7CompositionSourceEdge99.source_margin99 and source_edge99,
  statements over the literal protected numB and no auxiliary hypotheses.
- BBFM7EdgeDischargedCoverage.edge_or_remaining_domains combines
  the endpoint with the verified coverage of #348; the only unresolved
  domains are analytic outer and central. No claim of their positivity.

## Executed independent exact diagnostics

Ran the following Python using exact integer/Fraction arithmetic:
96 scalar cases, worst k=99, eta > 5829167/100000000.
202851 actual coefficient triples in all 2049 rows M=2048..4096,
zero failures, including the quantitative margin for k>=4.
Local elapsed 2.673 s for the source scan. This scan is diagnostic
only; the proposed all-M theorem uses the proof above.

~~~python
from fractions import Fraction as Q
from math import comb
from time import monotonic

def rho(m,r):
    assert 1<=r<2*m
    return Q(1,m) if r==1 else Q(r*r,(r-1)*(2*m-r))
def weights(m,r):
    v=[Q(1)]
    for l in range(1,r//2+1):
        v.append(v[-1]*Q(m+l-1,l)*rho(m,r-2*l+2)*rho(m,r-2*l+1))
        assert v[-1]>=0
    return v
m=2048; worst=(Q(1),0); checks=0
for k in range(4,100):
    a=Q(k-1,2*m); s=weights(m,k-1); B=weights(m,k+1)[-1]
    A=1-a-sum(s[l]*Q(k,(k-2*l)**2) for l in range(len(s)))
    W=sum(s[l]*(Q(2,(k-2*l)*(k-2*l+1))+2*a/(k-2*l)+a*a+Q(4*l*l,k*k))/(1-Q(2*l,k))**2 for l in range(len(s)))
    eta=1-(k*W+(k+1)*B)/A**2
    assert A>0 and eta>=Q(1,32)
    worst=min(worst,(eta,k));checks+=1
print('scalar cases',checks,'worst k',worst[1],'eta>',Q(int(worst[0]*10**8),10**8))
start=monotonic(); K=100; end=4096
rows=[[1]+[0]*K]; count=0
for m in range(1,end+1):
    prev=rows[-1]; child=rows[m//2]
    jump=2*(m&-m)
    p=[0]*(K+1); bc=[comb(2*m,k) for k in range(K+1)]
    for k in range(K+1):
        p[k]=prev[k]+(p[k-2] if k>=2 else 0)-(prev[k-2*jump] if k>=2*jump else 0)
    p=[p[k]+sum(bc[k-2*l]*child[l] for l in range(k//2+1)) for k in range(K+1)]
    rows.append(p)
    if m>=2048:
        for k in range(1,100):
            a,b,c=p[k-1:k+2]; d=b*b-a*c
            assert d>=0,(m,k)
            if k>=4: assert 32*(k+1)*d>=b*b,(m,k)
            count+=1
print('literal coefficient triples',count,'rows',end-2048+1,'seconds',round(monotonic()-start,3))
~~~

## Verification boundary

Local Lean/Lake/gh are absent and git ls-remote failed with DNS error.
Mandatory local check_research.py/leanchecker could not be run.
The new proof modules are pending exact-head Research CI and peer
review; do not call the edge kernel-certified until then. #297's scalar
budget and #293's shorter source result already passed their own CI.
No existing main file changed. Keep #288 and #1 open until audited
integration. Next: repair any exact-head elaboration failures, then
reuse the edge endpoint together with central and outer positivity.
