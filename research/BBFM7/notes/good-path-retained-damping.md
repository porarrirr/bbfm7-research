# Good-path variance reserve supplies the actual two-omission damping

Refs #1, #143 section 4, #194/#199, #234/#236, #237/#240, #238/#242,
#244. Stacked on #199 head cf96472f23f4c871baae057c02eef8aeae8d7324
(Research verification success).

The initial independent aggregate-MGF calculation gave prefactor 6
instead of the old 10. On rechecking concurrent work we found #240
already proposes the stronger prefactor 3, and #242 a direct recursion
route. That independent MGF branch is not included in this PR.
The scope of #244 was amended to the distinct pointwise connection
from the good-path reserve to the existing exact retained-2 telescope.

## Literal bit list and low-stride variance

For a row m and depth d, define m_i=floor(m/2^i), w_i=2^i,
z_i=z^(2^i), and p_i=z_i/(1+z_i). For an admissible lag path
ell_i=m_i-j_i, the literal Bernoulli factors at level i consist of

* 2(m_i-ell_i) original stride-w_i bits with probability p_i;
* ell_i merged stride-2w_i bits with probability z_i^2/(1+z_i^2).

If q<=2 root unit bits are deleted, only the original root count is
reduced, by q. The source uses q=0; the core variants require
j_0>=1 and q<=2. The Lean definition uses natural bit counts, requires
the admissible path bounds ell_i<=m_i and the available root count,
and proves the exact deletion total equals q. This list is the
Bernoulli interpretation of the dyadic factorization already studied
in #180/#186; the present module does not itself prove equality with
the original protected polynomial.

Let U be the sum of w^2 p(1-p) over the actual list restricted to
|w|<=8L. Define V0 on the original unmerged reference bits, and
R=2 sum_{w_i<=8L} w_i^2 p_i ell_i, just as in #143.
The pointwise inequality

    U >= V0-R-q/4

holds because p(1-p)<=p, each deleted root bit costs <=1/4, and all
merged bits contribute nonnegative variance. This is proved by finite
list arithmetic, not by replacing the actual variance with an assumed
lower bound.

## Damping for every possible pair of omitted factors

For |theta|<=1/(8L), the low-stride phases t=w theta satisfy |t|<=1.
The verified cosine fourth-order bound in #199 yields

    1-cos(t) >= t^2/2-t^4/24 >= (9/20)t^2.

Hence the actual Factor.damp of each low-stride bit is bounded by
exp(-(9/20) theta^2 w^2 p(1-p)); high-stride factors have damping <=1.
Each low-stride variance is <= (8L)^2/4=16L^2.

Induct directly on the max recursion of #199's retained k, including
both the omit-head and keep-head branches. For any k>=0,

    retained k <= exp(-(9/20) theta^2 (U-16kL^2)).

This requires no reciprocal of any damping factor, no independence
of lag variables, and no selection of an empirically worst omitted
factor. It applies even if the cutoff falls between two dyadic levels.

On a good path R<=V/8, the deterministic reference estimates
V0>=49V/50, V>=NL^2/2, N>=65536 and L>=1 imply

    U-32L^2 >= 49V/50 - V/8 - 1/2 - 32L^2 >= 5V/6.

Combining the two results proves the required exact retained-2 bound

    retained 2 <= exp(-3 V theta^2/8).

The theorem dyadic_good_path_centered_error directly calls the
CI-passing #199 bernoulli_centered_error with this bound and the
literal list. In particular the generic telescope's hD hypothesis
is no longer assumed on good paths. The remaining deterministic
reference inequalities are the output of #236, whose current CI
failed at the time of this PR; a full formal composition awaits
their verified version. The good-event probability is treated by
#240/#242 and is not counted as a second independent gain here.

## Verification and boundaries

New file: Swarm/Contributions/BBFM7GoodPathDamping.lean.
No protected or pre-existing source is edited; no external computed
certificate, new axiom or proof placeholder is used.
Lean/Lake/gh are absent and direct git transport fails DNS, so the
required local pinned check_research.py --base origin/main could not
be executed. The claim and branch operations used connector
equivalents. The proof is submitted as a draft candidate pending
kernel verification; no green CI or terminal theorem is claimed.

Still needed: verified reference bounds and bad-event probability,
literal source-polynomial/factor-list identification and averaging,
remaining variance replacement and integral estimates, all interval
and finite certificates, then complete parameter coverage and the
exact terminal theorem. Keep #1 and #244 open.
