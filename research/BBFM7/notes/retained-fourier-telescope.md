# Retained-damping product telescope for the outer saddle

Root #1, task #194; related #139, #143, #149, #158 section 4, #156.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. This is a mathematical
proof with a Lean source candidate, not a verified source theorem or a
terminal proof. The new modules contain no added axioms or placeholders.

For a finite list of centered Bernoulli factors with probabilities p_i in
[0,1] and real strides times frequency t_i, put v_i=p_i(1-p_i),
z_i=(1-p_i) exp(-i p_i t_i)+p_i exp(i(1-p_i)t_i),
g_i=exp(-v_i t_i^2/2), d_i=exp(-v_i(1-cos t_i)),
u_i=v_i(1-2v_i)|t_i|^3/6, e_i=v_i t_i^4/24.

The pointwise inequalities |z_i|<=d_i, |g_i|<=d_i,
|Im z_i|<=u_i, |Re z_i-g_i|<=e_i hold for every frequency, not just small
ones. The exact squared modulus is 1-2v_i(1-cos t_i); apply 1+x<=exp x.
The imaginary remainder follows from the cancellation of the linear
term and |sin x-x|<=|x|^3/6. The fourth-order cosine upper bound follows
from sin^2(y)>=y^2-y^4/3: factor y^2-sin^2 y and use the cubic sine
remainder and |sin y|<=|y|, then use y=t/2. Both the real part and the
Gaussian are above 1-v_i t_i^2/2; their nonnegative remainders are at
most v_i(1-3v_i)t_i^4/24 and v_i^2 t_i^4/8 respectively, each at most
e_i since v_i<=1/4. The global Gaussian upper bound exp(-x)<=1-x+x^2/2
for x>=0 follows by differentiating 1-x+x^2/2-exp(-x): its derivative
is nonnegative by 1-x<=exp(-x).

Let D_j be the maximum product of retained d_i after omitting at most
j factors. No assumption about independence of source paths is required
for this deterministic, conditional-on-a-path result. Let U=sum u_i,
E=sum e_i and P=sum_{i<j}u_i u_j<=U^2/2. The new telescope gives

    |Im prod z_i| <= D_1 U
    |Re prod z_i - prod g_i| <= D_1 E + D_2 P.

Proof: split the list into a head and a tail, with exact recurrences for
bounds (D,I,R):
    D_new=d D_tail
    I_new=d I_tail+u D_tail
    R_new=e D_tail+d R_tail+u I_tail.
For the real part use
    Re(z_a z_b)-g_a g_b
      = (Re z_a-g_a) Re z_b+g_a(Re z_b-g_b)-Im z_a Im z_b.
The maximum retained products satisfy D_j(head::tail)
=max(D_(j-1)(tail),d_head D_j(tail)) for j>0; D_0 is the full
product. Thus the recurrences prove the displayed omission bounds by
induction, including the empty list and zero factors. There is no
division by a small or zero damping factor.

For every real phase phi the conditional Gaussian comparison is

    |Re(exp(i phi) prod z_i)-cos(phi) prod g_i|
      <= D_1 E + D_2 P + |sin(phi)| D_1 U.

For any D>=D_2, the centered reference comparison is

    |Re(exp(i phi) prod z_i)-prod g_i|
      <= D [ E + (|phi|+U)^2/2 ].

This is the actual product-level estimate used in #158 section 4
(the reference variance replacement is separate). In particular no
extra factor 2 is needed for unordered imaginary pairs; the loss is
at most U^2/2, and one common damping bound after two omissions is
sufficient. This resolves a missing proof step at the mathematical
level, rather than a numerical comparison or rewriting an existing
scalar helper. The Lean candidate includes both local Taylor bounds
and a finite-list product theorem instantiated on actual Bernoulli
factors. It does not yet identify the source path list with the literal
numerator (#176/#180), prove the source-specific common retained
damping, Gaussian variance replacement or Fourier inversion/integration,
or replay any of the interval certificates.

Verification boundary: kernel verification now passes locally with
`python3 scripts/check_research.py --base origin/main` (3359 jobs;
`leanchecker` replayed every contribution and the audit reported no added
axioms). Keep #194 and root #1 open until the actual source-level path
identification, source-specific common retained damping, variance
replacement, Fourier inversion/integration, and certificate replay are
complete.
