# Two-step exponential lag bounds for the literal source

Refs #1, #162 (sections 3–4), #176, #186, #205. Stacked on the inspected #186 head 230baefbd359e45f0ecf0788d9a9f24ff50fa590; that dependency has not been independently kernel-verified here. This is a mathematical proof and Lean candidate for the actual fine-law exponential tail obligation. Not a terminal theorem and not a full certificate replay.

## 1. Finite source generating function

Let e denote excess above the least permitted lag on a conditional dyadic source transition, and w(e) its unnormalized mass. The actual block evaluation from #176 is

    B(m,j,z) = (1+z)^(2j) (1+z^2)^(m-j) Q(m/2,j/2,z^2),

where Q is the exact prefix evaluation and divisions of indices are integer floors. The weight w(e) is B(m,a-e,z) for 0<=e<=a-b, zero otherwise. The source uses b=0 and the initial positive-core transition uses b=1 (m>=1). The removed unit factors have the same tilt mass for all retained paths.

For 3/5<=z<=1, the one-step ratio is bounded by r=17/32:
32(1+z^2)<=17(1+z)^2, since the difference is (5z-3)(5-3z).
Under the additional deterministic condition z^2>=3/8, #176/#186 gives the two-step bound
w(e+2)<=s*w(e), s=4672/27225, retaining the compulsory suffix-ratio factor. Both comparisons hold on the zero-extended tails. These are source lemmas, not hypotheses about lower-row LC.

For v>=1 with sv^2<1, put W=sum w(e), A=sum w(e)v^e. Shift a finite nonnegative test (zero below the shift threshold) by one or two indices. The pointwise identity is

    v^e-1 = (v-1) 1_{e>=1}
             +(v^2-v) 1_{e>=2}
             +v^2 1_{e>=2}(v^(e-2)-1).

Then A-W <= (v-1)r W+(v^2-v)s W+v^2 s(A-W). Hence

    E[v^e | prefix] <= G(v) := (1+(v-1)r-vs)/(1-sv^2).

No infinite series or independent innovation assumption is used. This improves the previous one-step geometric bound and is meaningful even for v above the one-step convergence cutoff. In particular

    G(3/2)=585571/356544 < 2053/1250,
    G(9/4)=494821/50816 < 974/100.

## 2. Propagation along the actual dyadic path

Given previous lag p at row M, the child prefix cap is floor((M-p)/2). Its least lag is floor(M/2)-floor((M-p)/2)<=ceil(p/2), so the next lag satisfies l<=ceil(p/2)+e.

The following parity-sensitive inequality holds for every nonnegative integer p:

    (3/2)^ceil(p/2) <= 9/10+(2/5)(3/2)^p.

For p=2j put X=(3/2)^j. The right side minus the left is (2/5)(X-5/4)^2+11/40. For p=2j+1 it is (3/5)(X-1)(X-3/2); X=1 or X>=3/2. Thus both parities, all endpoints and all depths are covered.

Also (9/4)^ceil(p/2)<=(3/2)*(3/2)^p because 2 ceil(p/2)<=p+1.

The exact initial law has zero minimum lag. The conditional estimates and the finite iterated expectation from #186 therefore give, simultaneously at every fine depth,

    E[(3/2)^l] <= 431/100,
    E[(9/4)^l] <= 63.

For the induction, the first invariant follows from the exact rational inequality

    (2053/1250)*(9/10+(2/5)*(431/100)) <= 431/100.

The second follows from (974/100)*(3/2)*(431/100)=62.9691<63. No independence of actual lags is invoked. The only tilt assumptions are the deterministic fine range, which follows in #162 from z^W>=3/8: at any fine level the next tilt is at least z^W and the current tilt is at least sqrt(3/8)>3/5.

## 3. Actual bad-path payment

Markov in its finite indicator form gives

    Pr(l_i>=h) <= 63*(4/9)^h.

At the central cut, failure a>=M-32 implies l_(s-1)>=65. Its probability is <=63*(4/9)^65<10^-21 (approximately 8.08122e-22). This replaces both of #162's cutoff estimates, including its near-central one.

At level i=s-u (u>=1), m_i>=2^u M and insufficiency implies l_i>=2^(u-1)M+1. Multiply the marginal tail bound by 2^(3u) to pay the loss of curvature smoothing at that scale. For M>=256, write
T_j=8^(j+1)*63*(4/9)^(2^j M+1). The ratio T_(j+1)/T_j = 8*(4/9)^(2^j M)<=8*(4/9)^256<1/2. For every finite length n, sum_(j=0..n-1) T_j<=2T_0-2T_n<=16*63*(4/9)^257. This is <3.11e-88. Both the cutoff and the deficiency budgets are strictly below the prior bounds for y>=3/8 and y>=9/10. The binomial label-failure term is unchanged; the original #162/#184 total error budget is therefore not enlarged.

The new source endpoint is actual_exponential_lag, its finite probability statement tail_probability_le, and the scale sum deficiency_budget in Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential. The latter is a scalar bound on the sum of the actual tail majorants; source event extraction/curvature assembly still needs the separate #181/#185/#198 development.

## 4. Verification status

Exact Fraction diagnostics executed: 1001 parity envelopes (two comparisons each), all displayed scalar inequalities, and 234 actual normalized conditional marginal laws from m in {1,2,3,7,8,15,16,31,32,63,64}, z in {5/8,3/4,7/8,15/16,1}, both initial cutoffs, all successive levels satisfying the fine tilt hypothesis. All passed. These diagnostics are not the proof of the unbounded domain. The proof is the finite-shift identity and exact induction above.

Local lean/lake/gh are absent and direct git ls-remote failed DNS. The mandatory pinned local check could not run; connector-equivalent board and branch operations were used, and the new Lean code and its #186 dependencies require the repository Research verification. No protected source was modified and no added axiom, proof placeholder or native proof shortcut was used. Keep #205 open pending check and source review, and #1 open pending the actual terminal theorem. Remaining central obligations are exact source extraction/curvature assembly, the complete coarse certificate replay and interval coverage. Outer analytic estimates and original finite-row replay remain independently open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3247 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
