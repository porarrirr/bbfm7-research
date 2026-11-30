# Full finite base 3 <= m <= 8191 via positive dyadic hierarchy

Refs #1, #86, #105, #156, #158, #162 and the companion large-row assembly note in #161. External exact integer-arithmetic enclosure/certificate, NOT a Lean-verified finite theorem. With the other mathematical candidates, this removes the remaining stated finite base at the mathematical-candidate level. It is not a claim that those other proofs are correct or formally checked.

## 1. Eliminate all general polynomial convolutions

Write P_m=numB(2m), P_0=1. The actual protected recurrence is

    P_m=J_m P_(m-1)+(1+X)^(2m) P_floor(m/2)(X^2),
    J_m=sum_(r=0..2 lowbit(m)-1) X^(2r).

For w_i=2^i and m_i=floor(m/w_i), maintain the entire hierarchy

    B_i(m)=A_i(m) P_(m_i)(X^w_i),
    A_i(m)=prod_(j<i) (1+X^w_j)^(2 floor(m/w_j)).

Thus B_0(m) is precisely the source P_m, not the core or an approximation of its recurrence. Each B_i has degree

    D_m=2 sum_(j>=0) w_j floor(m/w_j),

and is symmetric about D_m/2: all factors are palindromic and the source has verified symmetry and support. Both facts also follow inductively from the recurrence and its matching degrees.

For the update from m-1 to m put t=v_2(m). The floor(m/w_j) increments exactly for j<=t. If i>t, m_i is unchanged and

    B_i(m)=prod_(j=0..t) (1+X^w_j)^2 B_i(m-1).

If i<=t, apply the literal recurrence at row m_i:

    B_i(m)=prod_(j<i) (1+X^w_j)^2 J_(m_i)(X^w_i) B_i(m-1)
            + B_(i+1)(m).

But lowbit(m_i)=2^(t-i), and the binary uniform factorization gives

    J_(m_i)(X^w_i)=prod_(j=i+1..t+1) (1+X^w_j).

Update i in descending order. EVERY operation is a shift-add, a shift-add with an exact factor 2, or a coefficientwise positive sum. There is no general convolution, no subtraction or numerical cancellation. For m=0 there is just B_0=1. Keep levels i<=bit_length(m). When m=2^t is a power of two, append a copy of the previous deepest level: before the update m_i=0 at both levels t and t+1, and A_t=A_(t+1) at row m-1. This proves the appended state is exactly the required starting polynomial. All updated degrees agree because each product increases the degree by 2*(2^(t+1)-1).

The implementation stores only coefficients 0 through floor(D/2), reflecting indices around the current degree (also for odd intermediate degree); shift additions are performed in place in descending order, with new upper-half-of-the-stored-range indices handled first by reflection into the still-unmodified old array. All old indices used in the remaining loops are <= the current index, so no overwritten input is read. The symmetry argument is about the true polynomial: the enclosure is required only on the stored half, and reflection reuses its valid bounds.

## 2. Packed integer mantissas with a rigorous global error bound

A positive approximant is represented by a uint64 containing a 16-bit encoded exponent e>=1 and a 48-bit normalized mantissa a in [2^47,2^48); its exact rational value is a*2^(e-1-47). Zero is the all-zero word. Encoded comparison orders positive values; doubling increments the exponent exactly (overflow checked).

For addition, align to the greater exponent and truncate the smaller mantissa toward zero, then add mantissas. If there is a carry into bit 48, shift right one and increment the exponent. All arithmetic uses integers, not IEEE floating-point. If x,y are the two nonnegative represented rationals, the result L satisfies

    (1-2^-47)(x+y) <= L <= x+y.

Without a carry the discarded part is less than one unit of the aligned exponent, and the sum is at least 2^47 units. With a carry the discarded part is less than two units, and the sum is at least 2^48 units. A zero argument is handled exactly. These observations include exponent differences >=48, where the smaller aligned contribution is below one unit.

A multiplication by (1+X^w) adds depth one, and (1+X^w)^2 adds depth at most two (doubling is exact). For a row update with t=v_2(m), every i>t has at most 2(t+1) addition layers. For i<=t its old-state term has at most 2i+(t-i+1)=t+i+1<=2t+1 layers and the final addition uses the already-updated B_(i+1). Thus the global worst-case depth increment is at most 3(t+1). After row m the depth is bounded by

    T_m=3 sum_(j=1..m)(1+v_2(j))=6m-3 popcount(m) <=6m.

Positivity of every linear combination lets one multiply the lower relative bounds along the layers. By Bernoulli, the stored value L at any coefficient of any B_i(m) and the corresponding actual coefficient A satisfy

    (1-T_m/2^47) A <= L <= A.

This is a rigorous relative enclosure even for the exponentially tiny tail probabilities and enormous unnormalized central coefficients; the mantissa range does not discard positive coefficients into zero. There is no need for a different numerical tilt for each part of the support.

## 3. Integer-only Turan comparisons

Let eps=T_m/2^47. For a triple of stored values L_left,L_mid,L_right, it suffices to verify

    (1-2eps) L_mid^2 >= L_left L_right.

Indeed (1-eps)^2>=1-2eps, the true middle is >=L_mid, and each true neighbor is <=its L/(1-eps). Products of two 48-bit mantissas fit in 96 bits; all comparison arithmetic uses uint128. Align both products to the greater exponent, flooring the middle square A and ceiling the product of neighbors B. The test

    A>=B and A-B >= 2*T_m*ceil(A/2^47)

is sufficient, since the right side >=2eps*A. It uses only exact integer comparisons. A coefficient zero is exact because eps<1; boundary triples with a zero neighbor are safe. Exponents and shifts are range-checked; the maximum RHS fits uint128. For the first 64 rows a separate full GMP direct-convolution recurrence independently checks every stored coefficient enclosure; any undecided comparison there is checked by the actual full integer coefficients (equality is allowed). In particular row 3 has equality, so a strict-margin-only scanner would not be a proof of the finite base.

## 4. Completed execution and scope

Executed the exact source in the reproducer note (5200 ASCII characters, FNV-1a 0x191ddb0d), compiled with GCC -O3 -std=c++20 -lgmpxx -lgmp, assertions enabled. Two runs were used because the execution tool interrupts long calls; checkpoint generated locally by the first run was loaded unchanged by the second. The checkpoint SHA-256 before and after resume was identical:

    0c7a68b358c8a986d9227fccfb003d7cfb3ebbe12a04144c805fe1e0f458d336

Terminal output:

    PASS m=6144 checked=222379003 T=36858 time=22.434
    CHECKPOINT m=6144 finite6144.chk
    RESUME m=6144 T=36858 checked=222379003
    ...
    PASS m=8191 checked=402657275 T=49107 time=18.095

The earlier no-checkpoint attempt completed through m=7744 (359508187 comparisons) before tool interruption; it is not double-counted. The completed run checks exactly sum_(m=3..8191) D_m/2 = 402657275 comparisons. For each m, k=1 through the center are checked; reflection covers the rest of the positive support, and the zero-extended tail inequalities are immediate from nonnegativity and interval support. The protected even-parameter reduction covers the odd partners. No comparison was left undecided or failed. There were no probabilistic tests or floating-point rounding assumptions; the only floating-point values in this program are timings.

This is a materially different method from enlarging a direct convolution scan: the entire finite closure is now a feasible positive straight-line integer program, with O(log m) polynomial states and no large integer coefficients in its main loop. It provides a possible target for a reflective Lean checker. Such a checker still needs a kernel proof of the actual recurrence/shape/packed enclosure/acceptance implications and a kernel-valid evaluation or certified trace. Native proof shortcuts are prohibited; the external execution itself does not satisfy the repository's axiom audit.

## 5. Exact remaining obligation

Together with the independent paper-level large-row assembly in the companion note (using #158, #149, #156, #162, the new count bound and #86), the mathematical candidates now cover all m>=3, including the finite base. This is a complete COVERAGE route, not a complete verified proof: the analytic candidates, continuous parameter enclosures, exact three-uniform certificate, count injection and this finite recurrence certificate all require independent review and full Lean formalization. The exact registered terminal theorem is still absent. No refutation found, no new axioms or placeholders, no protected/pre-existing files changed. Local Lean/Lake/gh unavailable, direct git DNS failed, and the pinned check could not run locally. Keep root #1 open and this PR draft. Next action: formalize the source-specific hierarchy and positive rounded arithmetic checker (using kernel-checked proof/certificates only); independently audit #162/#156/#158 and their analytic certificates before integrating a terminal result.
