# Source-level shift-only recurrence and directed arithmetic

Refs #1, #160, #166. Status: proof candidates, not locally compiled; does not certify the completed finite bridge.

## Exact recurrence

Let P_m=numB(2m). Define R_0(m)=P_m and R_(r+1)(m)=(1+X)^(2m) R_r(floor(m/2))(X^2). This is precisely Q_r(m) in #160 (unrolling gives its product). Define A_0(m)=jump(m), c_0(m)=true. For r+1 use

    if m even:
        A_(r+1)(m)=(1+X)^2, c_(r+1)(m)=false;
    if m odd:
        A_(r+1)(m)=(1+X)^2 A_r(floor(m/2))(X^2),
        c_(r+1)(m)=c_r(floor(m/2)).

The uniform identity is

    R_r(m+1)=A_r(m) R_r(m) + (if c_r(m) then R_(r+1)(m+1) else 0).

For r=0 this is exactly the protected numB_even_recurrence plus numB_odd. Induction on r: if m even then floor((m+1)/2)=floor(m/2), and only the binomial square changes. Otherwise the half-index increments; apply the induction hypothesis inside composition, distribute over addition and multiplication, and factor (1+X)^2. The carry term becomes the new row at level r+2, not the previous row. Also R_r(0)=1, and R_(r+1)(m)=R_r(m) whenever m<2^r, by induction on r (at r=0 this forces m=0).

This removes valuation arithmetic from the proof of the layered update. The protected jump_carry_product identifies the base mask as a positive shift-only product; the other masks are made of binomial squares and dilations. The new Lean candidate BBFM7ShiftStream.lean proves the recursive update and stabilization from the protected numerator directly.

## Directed addition

Let a mantissa be (a,e), value a*2^e, with a<2^64, and a>=2^63 when e>0. Order the two summands so e>=f. Set s=a+floor(b/2^(e-f)), A=2^e, R=(b mod 2^(e-f))*2^f. Then the exact input sum is s*A+R and 0<=R<A. If s<2^64, output (s,e); otherwise output (floor(s/2),e+1).

In the nonoverflow case the lost value is R. When e=0 it is zero; otherwise s>=2^63 so the relative loss is at most 2^(-63). In the overflow case s>=2^64 and the lost value is R+(s mod 2)*A<2A, which is again at most 2^(-63) of the total. Both branches preserve the normalization invariant since s<2^65. Thus the actual natural-number model satisfies

    L<=T, (2^63-1) T <= 2^63 L.

The new Lean candidate BBFM7ShiftStreamRounding.lean proves the model's normalization and one-sided bound, plus the final Turan payment: if neighbor lower approximations are each >=(1-2^(-40))*true and the middle approximation is <=true, then (1+2^(-38))*lower_left*lower_right<=lower_middle^2 suffices. The exact numerical relation is (1+2^(-38))*(1-2^(-40))^2>=1.

## Independent arithmetic check

A Python exact integer check used the protected recurrence (jump length 2*lowbit(m+1), dilated previous row, ordinary binomial coefficients) and independently evaluated the recursive R/A/c definitions. For m=0..64 and r=0..7, all 520 identities and all applicable stabilizations passed. Independently tested 100000 deterministic pseudorandom normalized mantissa pairs (exponents 0..255, seed 5236) and all 121 ordered pairs of boundary values:

    [(0,0),(1,0),(2^63-1,0),(2^63,0),(2^64-1,0),
     (2^63,1),(2^64-1,1),(2^63,63),(2^64-1,64),
     (2^63,65),(2^64-1,127)]

All 100121 normalization and directed relative addition tests passed. These tests are not source-row certificates and do not replace the mathematical arguments.

## Remaining

To meet #166, still need to verify the new modules with the pinned Lean toolchain, implement the coefficient-array shift/dilation operations with a soundness proof, track relative error through the arithmetic DAG (including exact doubling), connect the final exact comparison with the real source coefficient inequalities, and kernel-check the entire finite certificate. The 402657275 checks from #160 are completed external evidence, not yet a kernel certificate. No native shortcuts. Local lean/lake/gh unavailable and direct git DNS failed; connector branch/commits/PR used. Run `python3 scripts/check_research.py --base origin/main` in the pinned checkout. No protected/pre-existing module changed. Keep root and #166 open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3248 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
