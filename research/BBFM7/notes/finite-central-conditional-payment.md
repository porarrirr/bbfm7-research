# Finite conditional quadratic payment for the central certificate

Root #1, task #192, claim 7285677786. Dependencies #162 (paper central proof),
#176/#186 (literal conditional lag moments), #181 (shifted coefficient
transport), #185 (mask extraction and bad loss), #182/#184 (coarse envelope
certificate). This is a mathematical derivation and an uncompiled Lean
candidate, not a source-level central theorem or terminal proof.

## 1. Audit and precise missing link

The #162 proof bounds a good-event squared coarse coordinate, then pays
bad curvature. The statement of that argument is correct provided the
good event is chosen from the fine path and label vector BEFORE sampling
the selected pure uniforms. It would be incorrect to use Jensen after
conditioning on a restriction on the actual sampled uniform values.
The #185 mixture is a positive conditional mask law, not independence
of path lags. The finite lemma good_label_payment makes this distinction
explicit and permits zero-weight labels and bad labels without a pure
uniform decomposition.

For a finite nonnegative weight w, write E_w f=sum w_i f_i. Direct
nonnegative squares give
    (E_w f)^2 <= A E_w f^2 if sum w<=A, A>0,
    E_w (f+g)^2 <= (A+B)^2 if E_w f^2<=A^2, E_w g^2<=B^2.
The second follows from the pointwise identity
    (A+B)(B f^2+A g^2)-AB(f+g)^2=(B f-A g)^2.
Both apply to subprobabilities, without completing them or assuming
any independence. The first follows from averaging (A f-E_w f)^2.

## 2. Literal deterministic fine-mean and variance budgets

Using #162 notation, W is the fine scale, delta_i=2^i/W, and
q is the number of unit bits removed (0,1,2). The exact formulas are
    d=sum_i 2 delta_i (p_i-p_(i+1)) lag_i + q p_0/W,
    V_J/W^2=V_f/W^2+sum_i delta_i^2(4v_(i+1)-2v_i)lag_i-q v_0/W^2.
For W>=2, t=-log(y)<1, the fine scale coefficients of d are nonnegative
and sum <=(t/2) sum delta_i^2 <=1/6; the deleted term is in [0,1/2].
The variance coefficients are bounded above by delta_i^2, because
v_i>=0 and 4v_(i+1)<=1. The finite geometric sum is
sum delta_i^2=(1-4^(-s))/3 (reverse the order of the dyadic levels).
The scalar logistic inequality p_i-p_(i+1)<=t delta_i/4 is the
derivative bound in #162, and still needs a literal Lean connection.

Use the actual marginal bound E(lag_i^2)<=9 of #186, not an
independence model. Pointwise weighted square bound and interchange
of two finite sums give
    E[(sum_i a_i lag_i)^2] <= (1/6) sum_i a_i E[lag_i^2] <=1/4.
Minkowski with the deleted term gives E[d^2]<=1. Also
E[lag_i]<=3 by the weighted square bound with A=1. Averaging the
variance replacement gives E[V_J/W^2]<=(M+1)/2+1.
These deductions are the Lean candidates fine_deficit, fine_variance,
dyadic_square_sum. In particular, they do not take the joint mean-deficit
or retained-variance inequality as a separate hypothesis.

## 3. Conditional variance, labels and signed coarse offset

For each fine path, use its own normalized fine-sum distribution.
If U is the sum of the three selected unbiased masks, its centered
mean is zero on each good path/label, conditionally on the residual
sum. For a fixed residual, E[(x+U-E U)^2]=x^2+Var U>=x^2.
Weight over residuals, then labels and paths. The rejected labels
have nonnegative squared errors. Thus the good residual moment is
bounded by the unrestricted fine-sum moment. No independence of
lag coordinates enters. The exact per-path variance decomposition
then gives V_J/W^2+(d+xi_M-xi_a-gamma)^2, using that path's mean.
The new conditional_variance_identity, conditional_variance_average
and good_label_payment encode those finite operations.

With Dminus,Dplus as in #162, offset=xi_M-xi_a lies in
[-Dminus,lag_last/2+Dplus+1/2]. For gamma>=0 and d>=0,
    (d+offset-gamma)^2 <= (Dminus+gamma)^2+
       (d+lag_last/2+max(0,Dplus+1/2-gamma))^2.
This follows by splitting on the sign of d+offset-gamma; it does not
assume monotone coarse modes. Use E[d^2]<=1, E[lag_last^2]<=9 and
the variance bound. With U0=max(0,Dplus+1/2-gamma),
    Snew=(M+1)/2+1+(Dminus+gamma)^2+(5/2+U0)^2.
The source-specific numerical constants are in coarse_offset_payment.
The good subprobability moment including the k displacement of
absolute value at most h and the residue rounding of absolute value
at most 1/2 is <=(sqrt(Snew)+h+1/2)^2 (index_rounding_payment).

## 4. Exact slack and end-to-end scalar budget

The old certificate uses
    Sold=(M+1)/2+2+(Dminus+gamma)^2+(7/2+U0)^2.
The difference Sold-Snew=7+2 U0>=7. For 0<=B0<=A0 with
A0^2=Sold and B0^2=Snew,
    (A0+h+1/2)^2-(B0+h+1/2)^2
      =Sold-Snew+(2h+1)(A0-B0)>=7.
Hence the OLD verified interval inequality would give the new moment
<=R2-9, not just R2-2; no change to the external certificate mesh
is needed. The hypotheses on R2 and the bad probabilities from
#162 give R2*(1-Pr(G))<1/2. In both regimes the absolute bad
curvature is <B/2: 10^-12 < 2^-39, 10^-14 < 2^-45.
Thus the weighted coarse curvature minus the bad contribution is
strictly >8B. nine_units_slack, outer_loss_budget, inner_loss_budget,
central_weighted_curvature prove this finite scalar chain in candidate Lean.

For a normalized tilted triple a,b,c, let Delta=2b-a-c.
Since a,c>=0 and Delta>0, b>0, and
    4(b^2-ac)-2b Delta=(a-c)^2+Delta(a+c)>=0.
The quantitative inequality W^3 Delta>8*2^-44 and W*b<=3 with
m>=256W give (2^28 m^2) Delta>2b, hence
    b^2 < 2^28 m^2 (b^2-ac).
central_turan proves the strict inequality without division. The
exponential tilt cancels in the ratio. This independently checks the
claimed factor-eight improvement over #162; it does not add a new
external certificate assumption. It is not a proof of the full
central range until the literal source law, derivative bound,
selection/mixture, exact rounded coefficient, and executable
certificate acceptance are connected to the finite arguments.

## 5. Diagnostics and verification boundary

Independent exact Python Fraction tests (seed 192) passed 500 cases
each for fine deficit/variance, signed coarse offset, label conditional
square removal, and final strict relative margin, and 79 dyadic sums
(total 2079 checks). They are synthetic algebraic diagnostics, not
source-row or interval certificates. The proof is the above finite
sum argument, not those tests.

Local Lean, Lake and gh unavailable; direct git DNS failed. The
pinned python3 scripts/check_research.py --base origin/main could
not run. GitHub connector equivalents were used for board, branch
and commits. Request pinned Research verification; do not claim
the Lean proofs elaborate until that returns. No existing or protected
source changed. Keep #192 and #1 open. This does not certify the
actual coarse envelope list, nor outer analytic curvature, nor
finiteBridgeCheck = true. Next integrate the finite weighted
identities with the literal distributions from #176/#181/#185,
verify the source-specific logistic and conditional variance
identifications, and apply the actual #182/#184 certificates.
