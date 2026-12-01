# Literal centered Bernoulli list and actual Gaussian mixture error

Refs #1, #319/#322, #324, #194/#307, #244/#310, #263/#292,
#215/#317. Main inspected at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
The branch starts at #322 cda6fa9 and contains identical repairs to
the two files updated on that PR to 1283abf2d1186372774dec868a766c5d4a746afa.
The unchanged retained Fourier, Bernoulli and good-path modules
are copied from #310 c267c352 (Research 46561304464 success).
New modules are uncompiled Lean candidates. No terminal proof.

## Exact connection, not an independent-path approximation

For the original source (q=0), at dyadic level i write
m_i=floor(m/2^i), w_i=2^i, y_i=z^(2^i), p_i=y_i/(1+y_i),
and let ell_i be the actual lag. The conditional list contains
2(m_i-ell_i) bits of stride w_i and probability p_i, and
ell_i bits of stride 2w_i and probability p(y_i^2).
For every supported path J, the literal normalized complex product is
exactly the product of these Bernoulli characteristic factors:
 B(p,w,theta)=1-p+p exp(i w theta).
The support-restricted monotonicity theorem for the recursive joint law
justifies using bounds on such paths rather than arbitrary functions
from naturals to naturals.

Each factor has the exact centering identity
 B(p,w,theta)=exp(i p w theta) f(p,w,theta),
where f=(1-p)exp(-i p w theta)+p exp(i(1-p) w theta).
Consequently, with mu_J=sum p w and V_J=sum p(1-p)w^2, the original
normalized path Fourier payoff at integer k is
 Re[exp(i (mu_J-k)theta) prod f].
The product of the corresponding Gaussian factors is
 exp(-V_J theta^2/2).
The conditional mean and variance are not new free parameters:
 mu_J=mu - sum_i 2 w_i (p_i-p(y_i^2)) ell_i,
 V_J=V + sum_i w_i^2 (4 v(y_i^2)-2 v(y_i)) ell_i,
where mu=sum_i 2m_i w_i p_i and V=sum_i 2m_i w_i^2 v(y_i).
Here v(y)=p(y)(1-p(y)). These formulas agree with the q=0
displacements in #305, with the same levelRow and levelTilt of #240.
The Lean candidate actual_bitSum is generic in the bit payoff, so
third/fourth Taylor moments can use this same literal list.

## Average the retained-two bound without throwing away the shift

Let F_J be the actual centered real Fourier payoff and
G_J=cos((mu_J-k)theta) exp(-V_J theta^2/2). Write phase_J=(mu_J-k)theta.
Use #310's verified rotated product inequality. If the deterministic
retained-two envelope is at most D, sumE<=U, sumI<=T, and
E phase_J^2<=A^2 under the actual conditional source law, then
 |F_J-G_J| <= D (U+T^2/2+|phase_J| T).
Indeed pairI <= sumI^2/2, |sin phase| <= |phase|, and retained-one
<= retained-two. The finite recursive expectation is positive,
normalized and linear. Jensen follows without division (including
A=0) by expanding E[(|phase|-E|phase|)^2]>=0, hence E|phase|<=A.
Therefore
 |jointPhase-mixGaussian| <= D (U+T^2/2+A T).
No phase-square or variance-replacement loss is charged in this
comparison. This allows the shifted Gaussian integral to carry the
actual conditional mean and variance, and the remaining deterministic
envelopes can be integrated against the signed lattice multiplier.
The theorem does NOT assume independent actual lags and does NOT
prove the numerical D,U,T,A bounds.

## Exact independent diagnostic

Executed with Python Fraction real/imaginary pairs, m=1..12, every
admissible recursive path j<=a with next cap floor(j/2), z in
{1/5,1/2,1}, and exp(i theta) in {(3+4i)/5,i,-1}.
All 3528 combinations passed equality of the uncentered complex product
from the explicit bit list with the layer product, plus both exact
mean and variance identities. These finite diagnostics are not a
proof of the universal identities. An initial larger exact sweep
timed out; no larger-range pass is claimed.

## Verification and next obligation

PR #322 original pinned run 46565343126 failed at the complex
algebra-map rewrite, two unnecessary ring tactics, a deprecated if_pos,
and a ring tactic on an already discharged Gaussian tangent goal.
Identical proposed repairs are on this branch and #322, whose revised
CI 46566391135 was still running at submission. No kernel verification
of the new list or averaging modules is claimed. Local Lean/Lake/gh
are absent, direct Git DNS failed, and local check_research.py could
not run. The next step is to fix any pinned CI failures and discharge
the concrete D,U,T,A plus actual conditional Gaussian integral and
tail bounds on the continuous parameter cells, then apply the
signed curvature integral and verified endpoint coverage. Keep #1,
#319 and #324 open. The 7680 cells in #322 are external arithmetic
evidence, not a Lean certificate.
