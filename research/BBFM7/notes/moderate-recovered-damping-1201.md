# Moderate saddle: recovery of path-dependent angular damping

Issue #446, root #1. Base: #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6. Related: #397, #447, #448, #452. This is an alternative to replacing every layer by its worst group. The result does not assume independent layer lags.

## Mathematical argument

At stride w, cap n, lag L, let U and V be nonnegative lower payments for the original pair and merged singleton, respectively. For a cutoff with at most k omissions, use C=max(n-k,0). Put g=min(U,V), delta=U-g. The retained factor product is bounded by exp(-[CU-delta min(C,L)]). Indeed two weight systems give CU-delta L and Cg as lower reserves: weights U/2,g with omission charge U, and g/2,g with omission charge g. If n<k the trivial unit bound suffices. Taking the maximum gives the displayed reserve. The Lean layer theorem treats k<=n; the other branch is trivial and remains to be wired.

For a list of layers, allowing k omissions separately in each layer is conservative. Sum the reference and loss to obtain R=sum CU, H=sum C delta, Y=sum delta min(C,L). Then 0<=Y<=H and retained <= exp(-R+Y). The elementary tangent inequality gives

    exp(-R+Y) <= exp(-R) + Y exp(-R+H).

Alternatively convexity gives the secant with coefficient Y/H if H>0. For every nonnegative Taylor weight W, E[W exp(-R+Y)] <= E[W] exp(-R)+E[WY] exp(-R+H). Cauchy-Schwarz controls the mixed term using actual joint second moments; for constant W only first moments are needed. No independence is needed.

## Exact arithmetic diagnostic

Reuse the moderate interval budget of #397 (including its inherited source-moment, tail, and lattice bounds), with cutoff a. For w*a<=2 define U=w^2 v_low (1-(aw/2)^2/6)^2 and V=2w^2 u_low (1-(aw)^2/6)^2. These are artificial angular payments after removing theta^2, not estimates of the difference of the true payments. Normalize by the reference variance. If m>=M, C>=m max(0,1/w-3/M). With vl<=variance/m<=vu the lower reserves and upper recovery moments are

    d0 = floor_Q(sum U max(0,1/w-3/M)/vu)
    d  = floor_Q(sum min(U,V) max(0,1/w-3/M)/vu)
    H0 = sum (U-min(U,V)) max(0,1/w-3/M)/vu
    R1 = sum (U-min(U,V)) min(1/w, 3/(2 p_low M))/vl
    R2 = sum (U-min(U,V)) min(1/w, 7/(4 p_low M))/vl

Use 1/w when p_low=0. Replace each worst Gaussian integral I(d,r) by the minimum of I(d,r), I(d0,r)+R I(d,r+2), and, if H0>0, I(d0,r)+(R/H0) I(d,r). Use R1 for constant weights and R2 for the displacement-weighted term (with the existing displacement L2 bound). All operations are outward rational, as in the diagnostic below.

The rescaled signed Gaussian lower plane in this experiment uses the **clipped** version
G(a,b)>=1-3 max(0,a-1)/2-8 b^2/5 for a>=16/25; not the corresponding unclipped plane (which is false). Here G=a^(-3/2)(1-t)exp(-t/2), t=b^2/a. Related #447. A paper verification: for a>=1 use the tangent to a^(-3/2) at 1, and exp(-t/2)>=1-t/2 for t<=1; for t>=1 use exp(-t/2)<=2/3. For 16/25<=a<=1 and t<=1 it suffices, after multiplying by a and using a^(-3/2)>=1/a, that 1-a-(3/2-8a^2/5)t+t^2/2>=0. On [16/25,49/50] the Bernstein coefficients of 2(1-a)-(3/2-8a^2/5)^2 are 257159/39062500,2551819/19531250,8827641/39062500,2228428/9765625,1510059/39062500, all positive. On [49/50,1] the linear coefficient is nonnegative. For t>=1 use exp(t/2)>=1+t/2+t^2/8 and a^(-3/2)<=125/64. The remaining polynomial (x=t-1) is (128/125)(x+1)-1 multiplied by 1+(x+1)/2+(x+1)^2/8, minus 125x/64; its cubic coefficient is positive and its quadratic part has negative discriminant and positive leading coefficient. Rescaling by c<=1 uses max(0,a/c-1)<=(1/c-1)+max(0,a-1)/c. Thus the existing upper bound on expected positive variance shift suffices.

The external diagnostic scanned M=2048, 256 equal closed rational cells covering [1/3,8/9], cutoff candidates i/128 for even i=4..64. Exact Fraction result: zero failing cells; minimum margin 195066073569693847/2000000000000000000 (~0.0975330). This checks the scalar budget, not the entire Lean source theorem. The inherited #397 budgets and the clipped-plane and moment transfer must still be checked and formalized on the exact source. No claim of unconditional moderate log-concavity yet.

## Status

New Lean modules BBFM7ModerateRecoveredDamping and BBFM7ModerateRecoveredLayer implement the elementary weighted comparison and literal layer reserve. They have not been elaborated locally (no Lean/lake/gh and remote git unavailable); use exact-head CI. Remaining: layer-list retention composition, actual joint moment transfer, clipped Gaussian plane formalization or verified import, integration and exact directed certificate replay. Do not merge or close the issue based on the external scan alone.
