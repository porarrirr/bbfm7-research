# Finite mean completion and literal normalized coarse deficit

Root #1, task #314, claim 7304200881. The independent branch is
agent/bbfm7-finite-mean-completion-source-20261201 (suffix to avoid
collision with another claim). Pinned #429 head
e4ca71e2f7204f4ff6370374ad060c3cb230a749. Its Research run
46596639816 failed, so inherited code is not asserted verified.
Verified common #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6,
Research run 46587606637. No changes to the protected source.

## 1. Remove the infinite geometric limit, without modifying the checker

For 0 <= r < 1, let G_K be a finite clipped geometric with cap K.
Its mean and second moment are the exact closed formulas in DirectedExp.
Set delta = r^(K+1)/(1-r) and Y = G_K + delta. Then

    E Y = r/(1-r)
    r/(1-r)^2 - Var Y
      = r^(K+1)*((2K+1)*(1-r)+r^(K+1))/(1-r)^2 >= 0.

The second identity follows by subtracting the closed moments. It is
stronger than a convergence statement: it applies to every finite K,
including K=0 and r=0. The translation is nonnegative, so Y >= G_K
pointwise. For an affine score with nonnegative coefficients c_i, add
the deterministic constant sum_i c_i delta_i. Its mean is then exactly
the infinite-geometric mean used in the existing scalar fold, and its
variance is no larger than the infinite-geometric variance used there.
For increasing payoffs max(16,(x-4)^2), (x-4)_+, and (x-4)_+^2,
this gives the same roundedPay outputs as #422 with no limits,
infinite probability spaces, external moment assumption, or
independence assumption on the actual lags.

BBFM7FiniteMeanCompletion.lean contains clipped_mean_completion,
clipped_variance_gap, clipped_var_le_inf, completed_roundedPay,
ufold_sound, actual_window_unbounded_pay. The last theorem transports
the unbounded scalar fold to the literal source window using #429's
conditional clipped comparison, zero padding and prefix marginalization.
The artificial cap can be m, regardless of count or physical depth.
All selected rows must have rho < 1; no condition on unused rows.

## 2. Actual coarseNorm bounds, not a new comparator assumption

Let t=lambda*2^i, N=m*lambda, p=(1+exp(t))^-1, and
a=2t(p(t)-p(2t)). Write L for the actual lag at level i, and
Q=||p L||_2, M=E[p L], both under jointExpect. The actual capacity
constraint L<=N/t and the actual verified marginal moments imply

    0<=M<=Q<=C
    M<=3/2
    Q^2 <= (p*N/t)*M
    C=min(7/4,7/8+(45/32)*exp(-t/2)+(1/2)*exp(-t)).

The capacity inequality follows by multiplying 0<=pL<=pN/t by pL
and then averaging under the same source law. The uniform second
moment <=3 yields Q<=7/4. The sharper exponential estimate is the
existing actual_norm_budget. No products of actual marginal
expectations are used.

Also 0<=a<=2tp, p<=exp(-t). Therefore

    ||aL||_2 / sqrt(N) <= 2t*C/sqrt(N)
    ||aL||_2 / sqrt(N) <= 3 sqrt(t exp(-t))
    ||aL||_2 / sqrt(N) <= a*C/(p sqrt(N))
    ||aL||_2 / sqrt(N) <= a sqrt(C/(pt)).

Indeed the second bound follows by squaring
(2t Q/sqrt(N))^2 <= 6tp <= 9t exp(-t).
The fourth follows by multiplying Q^2 <= pNC/t by a^2/(p^2 N).

Exactly the same four inequalities hold for E[aL]/sqrt(N)
with C replaced by min(C,3/2), because
M^2<=Q^2<=(pN/t)M and M<=min(C,3/2).
These are the real inequalities corresponding to all four branches
of #422 coarseNorm, including its first=true variant.
BBFM7NormalizedCoarseDeficit.lean: actual_coarse_layer_bounds.
This removes the need to postulate coarse-level normalized moments.

The beyond-table tail has an elementary analytic budget as well.
For first omitted t0>=64, each norm is <=3 sqrt(t exp(-t)).
The dyadic ratio at t>=64 is sqrt(2 exp(-t))<=1/2.
Consequently the entire arbitrary-depth tail is
<=6 sqrt(t0 exp(-t0))<=48 exp(-32)<10^-8.
The function t exp(-t) decreases on t>=1 (alternatively compare
t/64 to exp(t-64) via the tangent inequality).
For the last numeric bound use exp(1)>5/2, so
48 exp(-32)<48(2/5)^32<10^-8. This is a mathematical derivation;
the final dyadic sum and directed row/tail substitution are not
yet implemented in these modules.

## 3. Exact remaining obligations

- Elaborate and verify these new modules and the failed inherited
  #429 dependency chain; no claim of kernel acceptance before CI.
- Align the selected relative rows, cap and r enclosure with #428's
  literal row transport; eliminate hK/hR using physical index mapping.
- Instantiate the carry and omitted-fine residual from #429 with
  actual row coefficients. Attach the real coarse bounds above to
  the unchanged outward coarseNorm and prove the high-tail sum.
- Prove definitional fold/output agreement including the final
  normalized residual and rounding. Then attach the three payments
  to #427/#428 and the accepted 512-cell certificate.
- hlow_margin and the terminal theorem remain open. No new threshold,
  no new accepted margin claim, no protected source modification.

Local Lean/Lake/gh were unavailable (command -v yielded no path);
git ls-remote failed to resolve github.com. Hence the mandatory
check_research.py and axiom audit could not be run. The new Lean
scripts are uncompiled candidates, not verified results. Use exact
head Research CI and peer review. Do not merge on this note alone.
