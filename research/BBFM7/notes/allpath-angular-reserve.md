# Deterministic all-path angular reserve with exact omission budget

Root #1, task #302. Independent subtask of the outer Fourier curvature
route (#149 and #158). Stack on #246 head f77ae7a7523af276e70b9d346ad8024077ff73e3,
Research run 46548476347 successful, and #199 head cf96472f23f4c871baae057c02eef8aeae8d7324,
Research run 46475250893 successful. New Lean module is a kernel candidate,
not verified locally.

## Exact bound

For a centered Bernoulli with probability p and stride w, write
A(p,w)=p(1-p)(1-cos(w theta)). Its actual complex characteristic modulus,
the absolute real part, and the matched Gaussian are each <= exp(-A)
as proved in #199. For any B>=0 set A_B=min(A,B).

Each literal layer i with m_i=floor(m/2^i) groups, lag l_i,
tilt z_i=z^(2^i) and w_i=2^i has 2(m_i-l_i) original bits of type
(p_i,w_i) and l_i merged bits of type (p_(i+1),2w_i), where
p_i=z_i/(1+z_i). Root deletion removes q original unit bits.

Define

    G_i = min(2 A_B(p_i,w_i), A_B(p_(i+1),2w_i))
    G   = sum_i m_i G_i.

All capacities, counts, and deletions use the dyadicLayers and pathBits
definitions of the checked #246. Before root deletion the sum of clipped
costs is exactly sum_i [(m_i-l_i) 2 A_B(p_i,w_i)
                       + l_i A_B(p_(i+1),2w_i)] >= G.
After q deletions it is >=G-qB. Any at-most-k omissions cost <=kB.
The checked retained_weight_payment max recursion (no division by a
possibly zero characteristic factor) gives

    retained k <= exp(-G+(q+k)B).

This is pointwise for EVERY lag path, all 0<=z<=1, arbitrary real theta,
every finite depth, and any B>=0, provided deletions are valid. No good
event or probability estimate is required. B=1/2 is always an
unclipped per-bit cap; frequency-dependent smaller B is permitted and
can make the omission cost vanish quadratically near theta=0.

## Fine-merge improvement

For 1/2<=u<=1, v(u)=u/(1+u)^2,

    v(u^2) >= (2/3) v(u).

Multiplying the positive denominators reduces to
u [3u(1+u)^2-2(1+u^2)^2] >= 0. The bracket equals
u^3+2u^3(1-u)+(u-1/2)(2u+4), all nonnegative.

For |t|<=1, cos(t)>=1/2 and

    1-cos(2t)=2(1-cos t)(1+cos t).

Therefore v(u^2)(1-cos(2t)) >= 2v(u)(1-cos t).
At levels with z_i>=1/2 and |w_i theta|<=1, if B covers the
two-bit reference payment 2 A(p_i,w_i), the clipped group minimum is
exactly this reference payment, independent of lag. In particular the
root/fine levels in the small-tilt regime need no lag-variance loss
charge under these hypotheses; omitted high levels may be paid using
their own group minima. This is stronger than dropping all merged bits
in the good-path reserve, and proves the deterministic group-minimum
premise of the shifted saddle with explicit per-factor omissions.

## Shifted Gaussian comparison

The unshifted centered bound in #199 pays a phase-square term. For the
conditional Gaussian mixture of #149/#158 it is preferable not to
remove cos(phase) from the Gaussian. Calling the checked product-error
and retained-monotonicity lemmas with the bound above proves

    |Re(e^(i phase) product phi_j)-cos(phase) product g_j|
      <= exp(-G+(q+2)B) *
          (sumE + pairI + |phase| sumI).

The local real fourth and imaginary cubic Taylor costs are those
already checked in #199. This preserves the integrated Gaussian
curvature advantage and removes the free damping hypothesis without
assuming any phase, earlier-row LC/PC, independent lags, sampled row
or external numerical certificate.

## Verification boundary

New theorem candidates: layer_group_payment, path_group_payment,
dyadic_allpath_damping, child_variance_two_thirds, fine_merge_angular,
fine_group_full, dyadic_allpath_shifted_error in
Swarm.BBFM7.RetainedFourier.AllPathReserve.
The exact source polynomial-to-list representation and averaging,
Gaussian mixture integration and uniform numeric margin are separate
dependencies. This is not an unconditional curvature theorem yet.
Local lean/lake/gh absent; git ls-remote fails DNS. Board CLI and pinned
check_research.py cannot run here; connector-equivalent claim, branch,
and draft PR used. No protected or pre-existing source altered.
Keep task #302 and root #1 open until pinned CI and review.
