# Direct-source edge at row cutoff 2048

Root #1; task #288; refs #86, #158, #232, #262, #233, #280/#286.
Stacked on CI-successful #86 head c8b0260bca8e0a1a4956c938aae6e244d1bff084 (Research run 46465607711). No assumption about previous-row LC/PC. The result below is a mathematical proof candidate and exact scalar computation, not a kernel-certified source theorem.

## Sharper source bound

For each actual partition summand of numB(j), its exponent at binary
level i is e_i=floor(j/2^i)-multiplicity_i, so 0<=e_i<=j. Multiply by
the complementary positive polynomial with exponent j-e_i at level i.
Its constant coefficient is one. The completed product is

    (prod_{i=0..j} (1+X^(2^i)))^j
    = (sum_{r=0..2^(j+1)-1} X^r)^j.

The original summand is coefficientwise dominated by this product:
the term using the constant coefficient of the complement already gives
the original coefficient, and all other convolution terms are
nonnegative. Each ordinary-uniform coefficient is at most 1. For j>=1
the number of j-tuples of nonnegative integers of total degree l is at
most j^l (inject via the nondecreasing word of l labels). For j=0 the
same bound holds, including 0^0=1. Summing the partition terms gives

    numB(j)[l] <= b(j) j^l.

Equivalently use the existing kernel-checked PowBound multiplication
rule in #86. The actual tailHalf(m,j) is the product of m-j uniform
polynomials, so the same rule gives

    H_{s,l}=(tailHalf(m,s)*numB(s))[l] <= b(s) m^l

for 0<=s<=m. This halves the base 2m in #86/#158. It applies to every
row and index, including s=0, not merely the finite range here.
The new Lean module BBFM7DirectEdge2048.lean attempts to prove this
exact source bound by completing the binary factors.

## Direct-source edge, all m>=2048 and 4<=k<=53

Use the protected numB_unrolled and sourceBlock_half identities:

    P_m[r]=sum_{s=0..m,0<=2l<=r} H_{s,l} choose(2s,r-2l),
    H_{s,0}=w(s)=b(s),  0<=H_{s,l}<=m^l w(s).

In contrast to #158, this is the original P_m=numB(2m), not a positive
core with a removed root path; no count absorption is needed.

Write L_r=sum_s w(s) choose(2s,r). For r<=k+1 these leading sums
are positive because w(m)>0 and 2m>=k+1. The exact finite shift
argument of #158/#232 holds for any nonnegative nondecreasing w:
under the weights at index r, D=m-s has tail
Pr(D>=d)<=(1-d/m)^r for integers 0<=d<=m. Translate s to s+d,
use w(s)<=w(s+d) and the ratio of falling factorials. For r=0
the tail bound is the trivial bound 1; the mean at r=0 is also
<=m/2 by pairing s and m-s. The same bound extends to real survival
arguments by rounding d upwards. Integrating the survival bounds
for D/m (or using the finite moment argument of #232) gives
E[D/m]<=1/(r+1), E[(D/m)^2]<=2/((r+1)(r+2)).

Thus L_1>=m L_0, and for 2<=r<=k+1 the exact next-index ratio yields

    L_r/L_(r-1) >= (r-1)(2m-r)/r^2.

Since r^2/(r-1) is nondecreasing for integer r>=2, and 2m-r
is decreasing, all reverse ratios are bounded by

    R_m=(k+1)^2/[k(2m-k-1)] >= 1/m.

The normalized l-slice is therefore dominated by
(m R_m^2)^l L_r. For fixed k and m>=m0=2048 this is at most Y^l L_r,
where Y=m0 R_(m0)^2. Indeed m R_m^2 is a positive constant times
(1/m)/(2-(k+1)/m)^2, which decreases with m. Define
a=(k-1)/(2m0), A=(1-Y)(1-1/k-a), B=Y^floor((k+1)/2)/(1-Y).
Then L_r<=P_m[r]<=L_r/(1-Y) and the leading-slice mass at k-1
is at least 1-Y.

For the true joint probability at index k-1 use h=k-2l>=1 and
U=(k/h)*(s/m-(h-1)/(2m)). This is nonnegative on occupied slices.
The first forward coefficient ratio is exactly (2m/k)U, while
the product of the first and second forward ratios is at most
(2m/k)^2*k/(k+1)*U^2: the next numerator decreases by one and
h/(h+1)<=k/(k+1). Zero binomial tails contribute zero to the
corresponding forward terms. New slices at k may be dropped in the
lower bound; at k+1 the only possible new slice is l=floor((k+1)/2).
Its weight is bounded by the geometric tail B L_(k+1), and
L_(k+1)<=(2m/k)^2 L_(k-1)<=(2m/k)^2 P_m[k-1].
Consequently

    P_m[k] >= P_m[k-1]*(2m/k)*E U,
    P_m[k+1] <= P_m[k-1]*(2m/k)^2*(k/(k+1)*E U^2+B).

From the l=0 mean bound E U>=A. As in #158, use Var U<=E[(U-1)^2].
On each slice,
U-1=(k/h)*(2l/k-D/m-(h-1)/(2m)).
Dropping the negative cross term between 2l/k and
D/m+(h-1)/(2m), and using (h-1)/(2m)<=a, gives

    Var U <= W =
      sum_{l=0..floor((k-1)/2)}
      Y^l [2/(h(h+1))+2a/h+a^2+4l^2/k^2] / (1-2l/k)^2.

This uses H_{s,l}<=m^l w(s) to dominate each unnormalized slice by
the leading distribution at h-1, and then m^l L_(h-1)/P_m[k-1]
<=Y^l. No monotonicity of H_{s,l} is assumed.

Therefore the normalized Turan margin of the **original source** is

    1 - P_m[k-1]P_m[k+1]/P_m[k]^2
    >= (1 - (kW+(k+1)B)/A^2)/(k+1).

All 50 exact rational comparisons for k=4..53 pass with
1-(kW+(k+1)B)/A^2 >= 1/32; the minimum is approximately 0.0526873
at k=53. The strict positivity A>0 and 0<Y<1 also pass.
The arithmetic is bounded in k only; the proof above is uniform
for unbounded m>=2048. The module BBFM7DirectEdge2048Scalar.lean
contains the corresponding closed rational Lean proof candidate.

Reproduce the actual exact local scalar run (Python 3):

```python
from fractions import Fraction as Q
out=[]
for k in range(4,54):
    m=2048;r=k+1
    R=Q(r*r,k*(2*m-r))
    assert R>=Q(1,m)
    y=m*R**2;a=Q(k-1,2*m)
    A=(1-y)*(1-Q(1,k)-a)
    B=y**((k+1)//2)/(1-y)
    W=sum(y**l*(Q(2,(k-2*l)*(k-2*l+1))+2*a/Q(k-2*l)+a*a+
                 Q(4*l*l,k*k))/(1-Q(2*l,k))**2
          for l in range((k-1)//2+1))
    assert 0<y<1 and A>0 and k*W+(k+1)*B<=Q(31,32)*A*A
    out.append((1-(k*W+(k+1)*B)/A**2,k))
print(len(out),float(min(out)[0]),min(out)[1])
```

## A less demanding outer-saddle endpoint

The already checked first edge on main and independent k=2 and k=3
PRs #15 and #23 (heads 553f7986 and d2d489bd; CI 46474556537
and 46474186618 successful) would supply the remaining three indices.
The new direct edge reaches k=53. At N=mz=27 and m>=2048,

    mu(z)-1 <= 2mz/(1-z)-1 <= 54/(1-27/2048)-1 <54.

Here mu=sum_i 2 floor(m/2^i) 2^i z^(2^i)/(1+z^(2^i)).
Bound each summand by 2m z^(2^i) and the sum by the full geometric
series. Therefore the shifted large-tilt outer certificate need only
start at N=27, not N=15, to meet this edge (assuming the saddle
curvature proof and its other endpoints are established). This
is an easier scalar domain for lowering the outer row cutoff to 2048
and removes the need to absorb a deleted all-ones term in the edge.
No claim is made that the existing large-tilt/moderate certificate
actually passes at m>=2048; that is a distinct next test.

## Verification status

Lean/Lake/gh absent and direct git DNS failed; the required local
check_research.py could not run. Connector-equivalent branch, board
claim and draft PR used. The new source majorant and exact scalar
module are candidate Lean contributions; the general joint moment
transport with the changed M,k-dependent constants has not yet
been formalized. No previous or protected modules were edited;
no new axioms, placeholders or native shortcuts. Keep #288 and
#1 open. Next: run pinned Research verification, adapt #232/#262
finite moment and joint ratio proofs to the direct source and fixed
budgets (replace the quadratic cutoff by r<=2m and a>= (k-1)/(2m)),
then independently test the N>=27 outer certificates at m>=2048.
