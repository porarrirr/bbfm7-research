# Adjacent posterior transport: signed mixed-slope reduction

Status: **candidate reduction, not a proof or refutation of BBFM7**.
The numerical results below use integer arithmetic and do not replace an
all-index Lean proof. The generic Lean module is new and has not been
locally compiled. Base: 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## 1. Exact source dependence

Write P_m = numB(2m), h = floor(m/2), Q = P_h = numB(m), s = 2m,
Z = (1+X)^2, Y = 1+X^2. Let

    A = jump(m-1) P_(m-1),
    B = Z^m Q(X^2).

The verified source recurrence gives P_m = A+B. The unrolled lower
blocks D_r = sourceBlock(h,r) satisfy sum_r D_r = Q, and the exact
paired outer-kernel representation (#75) gives

    A = sum_{r=0}^h K_r(X) D_r(X^2),
    K_r(X) = sum_{j=2r}^{m-1} Z^j Y^(m-j).

An empty sum is zero. This follows from unrolling the source recurrence
and using jump(2r) = Y and jump(2r+1) = Y jump(r)(X^2) to split
the tail factors into the two levels. No compiled result from #75
is imported by the new generic module; its formula is a mathematical
derivation that still needs a source-specific verified Lean bridge.

Let q_u = [X^u]Q, d_r(u) = [X^u]D_r, and b(t) = choose(s,t),
extended by zero outside 0 <= t <= s. Define

    W_k(u) = q_u b(k-2u),
    G(u,t) = sum_r d_r(u) [X^t]K_r,
    p_k(u) = W_k(u)/B_k,
    rho_k(u) = G(u,k-2u)/W_k(u) if W_k(u)>0, and 0 otherwise,
    R_k = A_k/B_k.

Because all the summands are nonnegative and D_r sum to Q, G vanishes
whenever W vanishes. Consequently R_k = sum_u p_k(u) rho_k(u).

## 2. A nearest-neighbor coupling, not an independent-posterior estimate

Assume Q is log-concave with interval support (available under the
smaller-index double-PC hypothesis) so its zero-extended coefficients
satisfy q_(j+1) q_i <= q_(i+1) q_j for i<=j. Let N be a support
cutoff with q_N=0. At consecutive output indices k and k+1, assume
both B coefficients positive. There are two ordered comparisons:

    p_k(j) p_(k+1)(i) <= p_k(i) p_(k+1)(j),
    p_(k+1)(j+1) p_k(i) <= p_(k+1)(i+1) p_k(j).

The first is the binomial adjacent minor. The second is the same minor
at binomial indices k-2j-1 <= k-2i-1, multiplied by the cross-product
inequality for Q. Both comparisons include zero-extension boundaries.

For an exclusive CDF F_k(u)=sum_{i<u}p_k(i), these give

    F_(k+1)(u) <= F_k(u) <= F_(k+1)(u+1).

To see the upper inequality carefully, compare p_k to the shifted
subprobability p_(k+1)(i+1), whose mass is 1-p_(k+1)(0).
Summing the cross-product inequality over i<u<=j gives
the stochastic tail inequality even with that missing mass.
The lower inequality follows analogously using the unshifted
comparison and the equality of total masses.

Set c_u = F_k(u+1)-F_(k+1)(u+1). Then

    0 <= c_u <= p_k(u),
    p_(k+1)(u) = p_k(u)-c_u+c_(u-1).

Here c_(-1)=0 and c_(N-1)=0. The transport is explicit:
stay at u with mass p_k(u)-c_u, or advance to u+1 with mass c_u.
In particular the paired binomial index t=k-2u changes by exactly
+1 (stay) or -1 (advance). This is more restrictive than a mere
monotonicity statement about the posterior.

The corresponding identity for R is

    R_(k+1)-R_k =
      sum_u (p_k(u)-c_u) [rho_(k+1)(u)-rho_k(u)]
             + c_u [rho_(k+1)(u+1)-rho_k(u)].

Let C_k^+ and C_k^- be the two nonnegative charges obtained by
taking positive and negative parts of the individual bracketed
differences before summing. Then

    R_(k+1)-R_k = C_k^+ - C_k^-.

The generic Lean module BBFM7AdjacentPosteriorTransport contains
candidate proofs of the two ordered comparisons, CDF interlacing,
flow bounds, the exact transport identity, signed charge balance,
and the following scalar closing step.

## 3. Signed budget for the existing mixed-slope obstacle

The mixed-slope inequality required by the verified variation-and-slope
reduction is

    2(A_(k-1) B_k - B_(k-1) A_k)
      (B_(k+1) A_k - A_(k+1) B_k)
       <= A_k^2 (B_k^2 - B_(k-1) B_(k+1)).

Dividing by B_(k-1) B_(k+1) B_k^2 reduces it exactly to

    2(R_k-R_(k-1))(R_(k+1)-R_k)
      <= R_k^2 (B_k^2/(B_(k-1) B_(k+1))-1).

For nonnegative a,b,c,d,
(a-b)(c-d) <= max(a*c,b*d), by splitting on the signs of the
two differences. Therefore the following is sufficient:

    2 max(C_(k-1)^+ C_k^+, C_(k-1)^- C_k^-)
      <= R_k^2 (B_k^2/(B_(k-1) B_(k+1))-1).          (SIGNED)

Do **not** replace the maximum by the product of the sums of the
two charges. That stronger absolute-transport criterion has exact
counterexamples (see below), even though SIGNED passes all tested
triples. These are counterexamples to a sufficient condition, not
to the target conjecture.

The main benefit is that the source-specific work now consists of
one-step kernel changes. In fact, putting ell=m-j,

    rho_k(u) =
      sum_{ell=1}^m H_ell(k-2u) L_ell(u),
    H_ell(t) = [X^t](Z^(m-ell)Y^ell) / b(t),
    L_ell(u) = (sum_{r<=floor((m-ell)/2)}d_r(u))/q_u.

H_ell is the probability that none of ell distinguished pairs is
split in a uniform t-subset of 2m elements. L_ell is a genuine lower
source prefix ratio, not an independent estimate. Every local
difference splits into an adjacent H_ell change and, on an advance,
an adjacent lower-prefix ratio change. This identifies an explicit
recursive route to SIGNED. It does not yet establish a uniform
bound on the signed charges.

For example, let E be the no-split event and let e_t be the number
of t-subsets in E. For 0<=t<s, counting a uniform t-subset and a
uniform added element gives

    H_ell(t+1)-H_ell(t) =
      ( number of t-subsets with exactly one split marked pair
        - sum_{S in E, |S|=t} 2(ell-r(S)) )
      / ((s-t) b(t)),

where r(S) is the number of full marked pairs. The first term counts
the unique addition that repairs one split pair; the second counts
the possible additions that create a split pair. This is a signed
identity, so positive and negative contributions can be kept
separate rather than using an absolute change bound.

## 4. Exact finite validation

The accompanying Python script constructs both sides of the exact
source decomposition from the recurrence, checks normalization and
the numerator identity, computes the coupling using integer
numerators, and bounds each directional charge outward on a grid
of denominator 2^80. It checks SIGNED by cross-multiplication of
positive integer denominators. No floating-point comparisons
enter the pass/fail decisions. The decimal maximum is printed for
interpretation only.

Run from the repository root:

    python3 research/BBFM7/notes/check_adjacent_posterior_transport.py 64

Observed result:

    m=10..64, all strict lower-half triples:
    10532 checked, 0 failures, 10532 strict passes
    396559 exact flow-bound checks
    maximum outward-rounded budget ratio 0.5213439491554559
    at m=16, k=75
    10 certified failures of the absolute-charge criterion

The exact tests include indices beyond the hypotheses needed by the
existing induction (m>=50). The universal SIGNED inequality,
the source-specific formal bridge, and the reverse-Bernoulli
variation budget remain open. The terminal theorem is absent.
