# Literal normalized modulus-reweighted Fourier bridge

Root #1; task #255; relates to #160 §§1–3, #180, #206, #201/#202, #204/#208, #217/#219, #231. Independently developed on CI-passing #206 head 8d33e3c350a3e6061b3ef2741125235354a78f71 (which contains #180). New module: `Swarm/Contributions/BBFM7LiteralPolarPayoff.lean`.

## Exact finite mathematical argument

For a layer with m available pairs, retained index j, stride w, and q removed unit factors (q is zero off the root), write t=z exp(i theta), A_w=|1+t^w| and B_w=|1+t^(2w)|. The actual path factor is
[
(1+t^w)^{2j-q}(1+t^{2w})^{m-j}.
]
When j<=m and q<=2j, its modulus is W=A_w^(2j-q) B_w^(m-j). Its phase modulo 2pi is (2j-q)g_w+(m-j)g_(2w), with g_w=arg(1+t^w). Use exp(i phase), not a principal-argument addition law. This remains exact across aliases and negative frequencies. If 0<=z<1 then the real part of every factor is positive (stride zero gives 2), so g_w is exactly arctan(z^w sin(w theta)/(1+z^w cos(w theta))).

For reference per bit p_w theta w, where p_w=z^w/(1+z^w), define signed loss
[
E=2m(p_w w\theta-g_w)+(m-j)(2g_w-g_{2w})+qg_w.
]
The local phase is precisely 2m p_w w theta-E; the q term has the positive sign in the loss because deleting bits subtracts their phase. The reference total is independent of j. Recursing from the initial phase h=theta*(mu-k), subtract the loss at each level; the resulting signed phase Phi is the actual centered path phase. For k=mu-3/lambda, theta=lambda beta, h=3 beta exactly. With finite depth sufficient to reach row zero, the recursion is the actual source polynomial / root-deleted family from #180/#206. For arbitrary finite depth it is exactly the corresponding truncated path polynomial. No stochastic independence is involved in this identity.

For every real payoff f, define its weighted path sum by the same positive finite recursion, ending at f(Phi). The phase identity yields
[
\operatorname{Re}(e^{-ik\theta}P(t))=\sum_{\text{paths}} W_{\rm path}\cos\Phi.
]
Here W_path is the product of the individual path-factor moduli, not the norm of the sum of paths.

Crucially, W=A_w^(2m-q) (B_w/A_w^2)^(m-j). The common A powers are deterministic at each depth and factor out of the entire path sum for **every payoff**, including Phi^2. Thus if R_w=B_w/A_w^2, H is the ratio-product sum, S the same sum with Phi^2, and B the deterministic product of A powers including deletion, then the actual weighted total modulus is B H and the actual weighted second moment is B S. The root ratio normalizer H is precisely the #180 layerMass with the original completion recursion. For any nonempty root family H>0 and the real mass D=P(z)>0. Consequently
[
\operatorname{Re}(e^{-ik\theta}P(t))/D
\ \ge\ (BH/D)(1-S/(2H)).
]
This is the certificate's normalized phase-moment inequality, without any independent-lag assumption or an abstract surrogate characteristic-function hypothesis. The separate elementary lower bound -BH/D follows from cos>=-1 and the same positive path sum.

Moreover M(z,x)=1-4 p(1-p) sin²(x/2)=(|1+z exp(ix)|/(1+z))², by the squared complex norm identity and cos(x)=1-2 sin²(x/2). The exact ratio is therefore
[
R_w=r_w\frac{\sqrt{M(z^{2w},2w\theta)}}{M(z^w,w\theta)},\qquad
r_w=(1+z^{2w})/(1+z^w)^2.
]
This is precisely the continuous interval checker's R; positivity and the right-half-plane phase are justified for the same actual tilted factors.

## Lean candidate and remaining dependencies

- `root_cos`, `literal_centered_cos`, `shifted_centered_cos`: actual centered real-part equality for the three families of #206.
- `root_payoff_factor`, `root_ratio_one`: arbitrary payoff factorization and exact source completion normalizer, not just a modulus-mass identity.
- `literal_phase_loss`, `literal_modulusSq`, `literal_ratio_formula`: signed phase and exact certificate quantities.
- `normalized_ratio_cos_lower`: positive denominator, normalized lower bound with the actual ratio-weighted square.

Concurrent #261 appeared during work. Its exact core phase identity overlaps the independent phase derivation; it explicitly leaves normalized amplitude and square bounds open. The distinct purpose here is arbitrary-payoff factorization, exact normalization and the literal R formula for all three root families, which are needed to use the stochastic moment and continuous interval certificates. Do not claim either candidate is verified on the basis of the other's statements.

The local execution environment has no lean/lake/gh, and direct git ls-remote failed DNS. The new Lean code has not been elaborated; the repository's mandatory local pinned check cannot run here. Static forbidden-token scan of the new source passed; that is not kernel verification. Pinned Research CI must run. No existing main or protected sources edited. Remaining: combine with the actual conditional signed-square upper bounds, amplitude lower/upper budgets, certified cell accumulation/integral tail, and margin theorem. No terminal proof or resolution of #1 claimed.
