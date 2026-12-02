# Signed backward carry cancellation in the actual polar angular MGF

Refs #1, #446, #478, #488. Parent is the exact #488 candidate
2b6c2764bbbff314a845c8772a9e42c2727e0ae6, itself on audited #410.
This contribution changes the mathematical loss potential, not just the
checker or constants. The parent and this new module are NOT locally
kernel verified.

## Derivation

For each layer use the original-pair rate A and merged rate B (including
the stride-squared factor). In a selected positive layer choose r=A,
c=A-B; in an unselected positive layer choose r=B,c=0. If A<B, choose
r=A and the raw signed c=A-B. Thus the same reference R as before is
retained, but the improvement from merging is no longer discarded.

Given the raw signed charges, work backward, starting T_d=0:
    c'_i=max(c_i,-T_(i+1)/2)
    T_i=c'_i+T_(i+1)/2=max(0,c_i+T_(i+1)/2).
The saturation weakens the raw angular inequality, so it remains valid.
All slopes T_i are nonnegative and bounded above by the previous slopes
formed from max(0,c_i). Since a2>=0, all old denominator guards suffice.
The budget
    K=sum_i [T_(i+1)/2 + rho_i*T_i/(1-rho_i-a2*T_i)]
is no larger than the previous budget, by monotonicity of each
nonnegative fraction on its guard. Hence the positive integrated
payment 2*K*t*exp(-(R-K)*t) is also no larger for every t>=0.
No independence, change of path law, or extra stochastic assumption.

The subtlety is that H=sum_i c'_i L_i may be negative: bounding E exp(tH)
alone would not justify the adverse clipped payment. At a conditional
node let f=m-a, L=f+E, g=floor(m/2)-floor((m-L)/2). Let Htail be the
remaining signed charge sum. The carry inequality g<=(L+1)/2 and
nonnegative child slope T give, for U=c'_0+T/2,
    H-U*f <= U*(L-f)+T/2+(Htail-T*g).
On the actual support L>=f, the first two terms are nonnegative, so
    (H-U*f)_+ <= U*(L-f)+T/2+(Htail-T*g)_+.
This is the centered positive-part induction. Apply the previous
conditional excess MGF after factoring out exp(t*U*f); the forced lag
is exactly canceled, including at non-root prefixes. At the source
f=0 it yields E exp(t H_+) <= exp(tK). The literal modulus satisfies
A_path <= exp(-Rt+tH) <= exp(-Rt+tH_+). Because exp(tH_+)>=1, the
clipped bound from #488 now applies without a sign error:
    E[A_path min(2,P)] <= exp(-Rt) E[P] + 2Kt exp(-(R-K)t).
This keeps the signed cancellation from fine scales and dispenses
with both a bad event and any independence premise.

The main Lean candidates are cancel_guard, cancel_budget_le,
cancel_rates, centered_joint_exp_cap, actual_positive_loss_exp_cap,
and actual_signed_modulus_clipped_payment. The last theorem consumes
the original positive-charge guard and deterministic angular rates.
It directly concerns the actual charProduct and jointExpect. The
deterministic guards and nonnegative payoff are still inputs, not
claims that the final signed curvature is positive.

## Executed exact diagnostic

Read the 115 consecutive CELLS from
research/BBFM7/notes/moderate-angular-loss-mgf.md at the pinned parent.
For each cell and each selection mask of the rows with w*a<=2,
use precisely the directed p,v,u and rho bounds from its compute():
    delta=w*w*(A-B)/2
    old=max(0,delta) if selected else 0
    raw=delta if delta<0 else old
Evaluate the original backward T,K and the signed U,J:
    K+=T/2; J+=U/2
    T=T/2+old; U=U/2+max(raw,-U/2)
    if 1-rho-a*a*T<=0: reject this original mask
    assert 0<=U<=T and 1-rho-a*a*U>0
    K+=rho*T/(1-rho-a*a*T)
    J+=rho*U/(1-rho-a*a*U)
    # at the end assert J<=K
All arithmetic in the diagnostic was exact reduced BigInt fractions
with outward rounding Q=10^20, not floating acceptance. The diagnostic
enumerated 115 cells, 6160 original-guarded masks, 5268 strict budget
improvements, strict improvement in 114 of 115 cells. For the full
positive mask 67 cells passed the old guards and 66 improved. Largest
absolute K-J approximately 13.96431 (display only). No new cell
boundary, reference rate, original moment optimization or polar
curvature replay was tested. The mathematical no-worsening result
also holds for other positive-guarded masks and depths; diagnostics
alone do not prove that result.

## Audit boundary

Only new files relative to #488, no protected files changed. No
new axioms, proof placeholders or native shortcuts in the candidate.
No lean/lake/elan/gh locally; direct git DNS failed. Mandatory local
check_research.py and new kernel/axiom audit not run. The new Lean
scripts require exact-head Research CI, including the parent.
Remaining: directed cell transport, full literal signed-polar
integral and detilt, and other domains. Neither #446 nor #1 is closed.
