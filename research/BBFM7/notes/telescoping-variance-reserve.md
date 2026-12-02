# Eliminate the deterministic variance hypothesis from the actual signed Gaussian integral

Root #1, issue #314; claim 7301900710. Stacked on exact Research-successful #354 head d7914d5e334f289f1d1854edf50fd321609ed2cf (run 46579110039). No change to a prior module or the protected source. This is a proof of the full deterministic reserve inequality over the entire small-tilt half-line, not a new threshold and not a claim of complete Fourier positivity.

## Mathematical derivation

For lambda in (0,1/8], N=m lambda>=128 and any exhausting depth d (m<2^d), put
x_i=exp(-lambda 2^i), v(x)=x/(1+x)^2,
F_i=2^i v(x_i), C_i=2^i floor(m/2^i).
The actual reference variance and minimum group variance of #354 are exactly

    V = 2 sum_{i<d} C_i F_i,
    R = 2 sum_{i<d} C_i min(F_i,F_{i+1}).

The identities use x_{i+1}=x_i^2; in the second expression the doubled stride gives exactly 4 v(x_i^2), not 8. In particular 0<=C_i<=m, C_i>=m-2^i. The loss is

    V-R = 2 sum C_i max(0,F_i-F_{i+1}).

Take p to be the first level with t_p=lambda 2^p>=1. It exists by m<2^d, N>=128. Because lambda<=1/8, p>=3, and by minimality 1<=t_p<2.

For i<p, x_i>=exp(-1)>=4/11 and x_i<=1. The inequality
2 x(1+x)^2 >= (1+x^2)^2 follows from x^4<=x^3 and
-1+2x+2x^2+x^3 >=53/1331>0. Consequently 2v(x_i^2)>=v(x_i), hence F_i<=F_{i+1}.
For i>p, t_i>=2, x_i<=1/4 and
2x(1+x)^2 <= (1/2)(5/4)^2<1<=(1+x^2)^2.
Consequently F_i>=F_{i+1}.
There is no assumption on the sign of the step from p to p+1. With
P=max(F_p,F_{p+1}), define G_i=P for i<=p and G_i=F_i otherwise.
Then F_i-min(F_i,F_{i+1})<=G_i-G_{i+1}. Summing yields
V-R<=2m(P-G_d)<=2mP. This is a genuine all-depth positive-variation bound; no truncation of the tail is needed.

Now set r=p-3, q=x_r. Then 1/8<=lambda 2^r<=1/4, so
7/9<=q<=8/9 by the elementary bounds
exp(1/4)<(2+1/4)/(2-1/4)=9/7 and exp(1/8)>=9/8.
For 0<=j<6, t_(r+j)<=2^j/4<=8, and N>=128 ensures all six indices r+j<d. Also

    C_(r+j) >= m (1-2^j/512),
    F_(r+j) = 2^r 2^j v(q^(2^j)).

Define S(q)=sum_{j=0}^5 2^j(1-2^j/512)v(q^(2^j)).
Then V>=2m 2^r S(q), and
P=2^r max(8v(q^8),16v(q^16)).
The following fixed rational comparison is sufficient:

    S(q) >= (25/9) max(8v(q^8),16v(q^16)), for 7/9<=q<=8/9.

v is monotone on [0,1], since v(y)-v(x)=(y-x)(1-xy)/((1+x)^2(1+y)^2).
For j=0,...,15 take a=(112+j)/144 and b=(113+j)/144.
It suffices to compare S(a) with (25/9) times each of 8v(b^8),16v(b^16).
The sixteen closed intervals cover [7/9,8/9], including endpoints. All 32 closed rational inequalities hold; see exact independent reproducer below.

It follows that V>= (25/9) 2mP and
R>=V-2mP >= (16/25)V.
No independence, probabilistic estimate, previous-row LC, upper bound on N, or external real-valued function oracle is used in this derivation.

This discharges exactly hreserve in #354's actual_gaussian_integral_lower for every small tilt N>=128. The stronger endpoint also derives V>0 using the unit term. The Gaussian score is still signed; positive curvature of the Fourier integral is not proved here. Further required: bound actual signed Taylor error, outer Fourier arcs and Gaussian/lattice tails in the same integral normalization, and certify the actual integrated lower bound. The 2651 full signed-curvature leaves of #344 are distinct from the 16 elementary variance boxes here.

## Independent exact reproduction

Run Python standard library only:

    from fractions import Fraction as Q
    v=lambda x:x/(1+x)**2
    S=lambda q:sum(Q(2)**j*(1-Q(2)**j/512)*v(q**(2**j)) for j in range(6))
    ratios=[]; diffs=[]
    for j in range(16):
        a,b=Q(112+j,144),Q(113+j,144)
        for k in (8,16):
            u=k*v(b**k)
            diff=S(a)-Q(25,9)*u
            assert diff>0
            ratios.append((S(a)/u,j,k))
            diffs.append(diff)
    assert min(ratios)[0]>Q(283,100)
    assert min(diffs)>Q(1,100)
    print(len(ratios),float(min(ratios)[0]),min(ratios)[1:],float(min(diffs)))

Executed: 32 comparisons passed; minimum ratio 2.830194087128588 at cell 5, k=8; minimum difference 0.05887872279827026. The acceptance comparisons are exact, decimal output only diagnostic.

## Lean and audit status

New candidate module: BBFM7TelescopingVarianceReserve.
Exact names:
- Swarm.BBFM7.ActualGaussianIntegral.TelescopingReserve.six_lower
- Swarm.BBFM7.ActualGaussianIntegral.TelescopingReserve.actual_reserve
- Swarm.BBFM7.ActualGaussianIntegral.TelescopingReserve.actual_gaussian_integral_small

Each of the 32 closed comparisons is expressed directly as a norm_num proof, with no native decision or oracle. The full actual_reserve theorem derives the pivot, all six actual levels, and the capacity-weighted telescope. The endpoint actual_gaussian_integral_small calls the unchanged #354 theorem. No local Lean/Lake/gh executable, git DNS unavailable, so mandatory local verification could not be run; candidate requires exact-head Research verification and peer review. Keep #314 and root #1 open. The endpoint removes one actual analytic hypothesis, not the remaining integrated source positivity.
