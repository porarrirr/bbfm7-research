# Directed none-branch source endpoint, outward coarse rows and arbitrary-depth high tail

Root #1, task #314. Claim 7304198550. Pinned #430 head e445bbe2f3b9b714d408e8c539f690fed4226045, itself on #429 e4ca71e2f7204f4ff6370374ad060c3cb230a749. #429 Research 46596639816 failed; verified common base #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (Research 46587606637). No changes to their modules or protected sources.

An earlier independent working branch developed the same finite mean completion as the parallel #430. To avoid duplicate definitions and competing modules, this branch imports #430 and contributes only the further normalized endpoint, outward row transport and all-depth high tail. No integration or changes to other agents' branches.

## 1. Exact evaluator, same-law normalized endpoint

Let X=lambda*meanLoss, Z the selected affine score built from the actual window excesses, F the omitted fine and predecessor carry contribution, and H the omitted coarse contribution. For the actual support, X<=Z+F+H and X,Z,F,H>=0. The endpoint uses #430's finite mean completion: finite clipped geometric variables are translated by their missing mean, retaining variance and monotonically dominating the original comparator. No limit or infinite source law is needed.

Put Y=min(X,Z) under the SAME actual jointExpect law. Then
|X-4|<=|Y-4|+F+H, (Y-4)^2<=max(16,(Z-4)^2), and (X-4)_+<=(Z-4)_++F+H.
Minkowski gives the two L2 inequalities. The first-moment inequality is evaluated separately using the improved coarse first-moment constant min(C,3/2), rather than incorrectly spending the second-moment coarse bound. Normalize by sqrt(Nactual). If 0<rt=sqrtDown(N0)<=sqrt(Nactual), any nonnegative Q+fine satisfies (Q+fine)/sqrt(Nactual)<=(Q+fine)/rt. The normalized high remainder is paid separately. This reproduces precisely the three rounded outputs in dominator rs N0 cut 4 none.

BBFM7UnboundedSourceDeficit:
- dominator_none_eq: definitionally the unchanged checker, including the actual fold and all three final up calls.
- actual_unbounded_dominator_budget: the three outputs bound literal meanLoss on the actual source joint law; remaining inputs are deterministic carry/window/row alignment and fine/coarse residual payments.
- actual_finePay_budget: the exact variable fine allowance, rather than the finite band's 1/40. For the omitted fine coefficients with sum<=1/(6*4096^2), the verified fine marginal norm bound 8 gives 4/(3*4096^2). The predecessor term costs 8 times the exact affine carry coefficient.

## 2. Actual coarse rows and outward evaluator

For t=lambda*2^i, p=prob(levelTilt i z), a=lossCoeff lambda z i, M=levelRow i m, Nactual=m*lambda, the support yields pL<=pM<=p*Nactual/t. Thus E[(pL)^2]<=p*Nactual/t * E[pL]. In #430 the relevant moment Q is either ||pL||_2 or E[pL], with C(t)=min(7/4,7/8+(45/32)e^(-t/2)+(1/2)e^(-t)), tightened to min(C,3/2) for the mean. Both Q<=C and the corresponding capacity square bound follow from the actual marginal moments. All four real bounds on W=(a/p)Q/sqrt(Nactual) in #430 transport outward:
  2*t*C/sqrt(Nactual) <= 2*tu*Cbox/rt;
  3*sqrt(t*exp(-t)) <= 3*sqrtUp(tu*expBox(tl).upper);
  a*C/(p*sqrt(Nactual)) <= ac*Cbox/(pl*rt);
  a*sqrt(C/(p*t)) <= ac*sqrtUp(Cbox/(pl*tl)).
The last two are used only when pl>0, exactly as in the evaluator. Cbox is the actual directed Cbound, with the mean-only minimum when first=true. Each rational up is used in the correct direction.

BBFM7UnboundedCoarseTable:
- actual_row_coarseNorm: bounds the literal normalized moment by the unchanged directed row output.
- actual_coarse_list_payment: sums the literal rows, using linearity for the first moment and Minkowski for L2.
- actual_highPay_budget: connects the combined table and beyond-table contributions to the exact highPay output for each Bool value.

## 3. Arbitrary-depth omitted high tail, no infinite series

For all t>=64, put f(t)=3*sqrt(t*exp(-t)). Since exp(t)>=1+t>=65, exp(-t)<=1/32, and
f(2t)^2/f(t)^2=2*exp(-t)<=1/16.
Hence f(2t)<=f(t)/4. Also t<=64*exp(t-64) by the exponential tangent inequality, so f(t)<=24*exp(-32). The finite geometric telescope gives, for every natural h,
sum_{j<h} f(t*2^j) <= (4/3)*f(t) <= 32*exp(-32)
<= 32/2^32 = 1/134217728 < 1/10^8,
using exp(1)>=2. No upper bound on m*lambda, depth, or number of omitted levels enters. actual_omitted_high_payment applies this to the literal source under the same jointExpect law and both first/second moment choices.

## 4. Evidence and remaining work

Independent exact Python Fraction diagnostics: 7 rational r values (0,1/7,1/2,8/15,3/4,19/20,999/1000), 41 caps 0..40, all 287 exact finite PMF sums, translated means, unchanged variances and infinite variance upper bounds pass. The rational cap 1/134217728<1/10^8 was checked exactly. These are diagnostics, not Lean verification or a new 512-cell replay. The high-tail proof itself is analytic.

Local lean/lake/gh are not installed; git ls-remote fails DNS. Mandatory check_research.py and independent axiom audit could not run. All new Lean scripts are uncompiled proof candidates. Require exact-head Research CI and peer review, including the unverified #430/#429 dependencies. No claim of kernel acceptance.

Remaining concrete instantiation: prove the literal pivot-to-row/cut alignment and interval bounds (the #428 row_sound and pivot/depth lemmas are complementary), bind the actual predecessor and fine coefficient geometric sum to actual_finePay_budget, partition the entire scaledLoss with the actual carry inequality into Z+F+H and use actual_highPay_budget. Then connect the three scalar moment outputs to #427/#428's signed integral, and complete the kernel 512-cell replay. The normalized none-branch endpoint is not yet an unconditional hlow_margin or terminal LC theorem. Keep #314/#1 open.
