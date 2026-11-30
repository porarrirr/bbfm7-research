# Growing central band from a paired binomial ratio

Root #1; task #33. Generalizes the fixed-offset result in #28/PR #29.

## Mathematical proof

Write B_r(j)=choose(r,j), zero outside its usual support, and
D_r(j)=B_r(j)-B_r(j-1). Its scaled difference is

    E_r(j)=(r+1)D_r(j)=(r+1-2j)choose(r+1,j).

For x=r-2j and T=r+2, the adjacent choose identity gives

    (T-x)(x+1) E_r(j+1) = (T+x)(x-1) E_r(j).

Write the two factors as d_T(x) and a_T(x), respectively. The exact
single and paired budgets are

    d_T(x)-a_T(x)=2(T-x^2),
    d_T(x)d_T(y)-a_T(x)a_T(y)=2(T-xy)(T-1)(x+y).

For r=2t, s>=1 and 4s^2<=2t+2, consider two derivative indices
a=t-s-w and b=t-s+w+1 for w>=0. If w>=s, then D_r(a)>=0>=D_r(b)
by ordinary symmetric unimodality. Otherwise both indices are nonnegative.
At w=0, use x=2s and the single budget. When increasing w to w+1<s,
the previous inner two indices are a+1,b-1 in the new pair. The new
outer transitions have x=2s+2(w+1), y=2s-2(w+1). Then x,y>=2, x,y<T,
and xy=4s^2-4(w+1)^2<=T. The paired budget and positivity propagate
the comparison E_r(a)>=E_r(b). Thus D_r(a)>=D_r(b) for all widths w.

For a centered interval polynomial uniform(2w+1), its convolution with
the binomial mask has curvature at t+w-s equal to

    D_r(t-s-w)-D_r(t-s+w+1) >= 0.

Every even-degree symmetric unimodal polynomial P of degree 2c decomposes
into centered interval layers

    P = sum_{i=0}^c (P_i-P_{i-1}) X^i uniform(2(c-i)+1),

using zero-extended coefficients; all weights are nonnegative, and the
identity follows by telescoping and reflection. Curvature is linear and
shifts with the monomial. Therefore

    curvature ((1+X)^(2t) P) (c+t-s) >= 0
    whenever 1<=s and 4s^2<=2t+2.

The condition is sharp for a single point mass (constant polynomial),
since binomial curvature has sign determined by r+2-(r-2j)^2.

## Source transfer

For n=2m+2>=100, reserve the first two Bernoulli factors in the smoothing
summand to fill the dyadic gaps. Then Q=(1+X)^2 numB(m+1)(X^2) has
symmetric unimodal shape by the existing binomial_comp_square_shape.
Its center is 2*center(m+1)+1; the remaining 2m binomial factors take
the center to center(n). The generic band theorem applies for 4s^2<=n.

The source geometric term has nonnegative curvature when
center(2m)<=k<=center(2m)+2*jumpLength(m)-2, by the upstream theorem.
Taking k=center(n)-s places it in this window if s+1<=jumpLength(m).
Adding the two curvature inequalities and applying concavity_implies_turan
proves the source LC inequality there. Symmetry gives the reflected index.
For n a power of two, jumpLength(m)=n, so the proven lower/upper band
has unbounded width floor(sqrt(n)/2).

Candidate Lean theorem Swarm.ChatGPTCentralBand.even_central_band uses the
exact source polynomial and makes all quantitative hypotheses explicit.
The paired budget proof has no numerical approximation. Exact independent
sanity check: 7650 scaled derivative comparisons for s=1,...,50 and
t=2s^2-1,...,2s^2+4, all w<s, with Python integer binomial coefficients;
no failure. This check is supplementary to the algebraic proof.

## Formal status

Local Lean/Lake/gh unavailable and git clone fails DNS. The existing
protected baseline also fails CI (#17). The module is a candidate pending
kernel verification and review; no full conjecture claim. The general
interior outside the band is still open. Next: run
python3 scripts/check_research.py --base origin/main after baseline repair.
