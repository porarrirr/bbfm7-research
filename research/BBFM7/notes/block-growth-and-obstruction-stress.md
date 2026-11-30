# Quantitative block contraction and stress test of the terminal obstructions

Status: mathematical derivation and candidate Lean lemmas, not a terminal proof.
Parent #1; reverse-variation stress test for #76. No changes to protected source.
The existing doubled-power-concavity induction is the only induction hypothesis
used for the block estimate. The candidate modules have now been repaired and kernel-compiled in the
integration environment. `growth_of_pc`, `refinement_growth`,
`even_block_contraction`, `block_exponential`, `source_block_lag`,
`error_budget`, `slope_of_error_budget`, and the source growth/lower-ratio
lemmas all report only the standard axioms. Compilation of the assembled
growing-region endpoint and the terminal theorem remains pending.

## 1. Exact integer stress test

Write P_m = numB(2m), A = jump(m-1) P_(m-1) and
B = (1+X)^(2m) P_floor(m/2)(X^2). The sparse jump has length
2*lowbit(m), with consecutive terms spaced by two. Thus P_m=A+B.

For variation, let C be P_m with its central coefficient corrected by
subtracting (-1)^center P_m(-1). This equals (1+X) residual(2m).
For p=4m+2, the envelope E(x,y) used by ReverseBernoulli is the rational

    xy*((p-2)*(x+y)^2+(x-y)^2) / ((p-2)*(x+y)^3).

Let g_k=C_k-E(C_k,C_(k+1))-E(C_(k-1),C_k), omitting the second E at k=0.
All quantities are zero-padded to the left. The total negative second
variation N_k=sum_{j<=k} max(0,-Delta^2 g_j) satisfies
variation(g)_k = Delta g_k+2*N_k. Consequently the exact required
VariationBudget is equivalent to N_k <= g_k.

Computing exact rational sums of thousands of different denominators is
unnecessary. Let G_k=C_k-floor(E_k)-floor(E_(k-1)).
Then G_k-2 <= g_k <= G_k and Delta^2 g_k >= Delta^2 G_k-4.
Compute U_k=sum_{j<=k} max(0,4-Delta^2 G_j), so N_k<=U_k.
The integer test 10*U_k <= G_k-2 certifies N_k <= g_k/10 without
any floating-point comparisons.

Independently check 5*LHS <= RHS for the exact terminal slope-proximity
inequality of VariationAndSlopeObstructions.

Executed with GMP, over every even source n=98..1024:
- variation: 1,048,152 tests, all certified even with factor 10 margin;
- slope, strictly below center: 1,047,688 tests, all pass even with
  factor 5 margin;
- largest diagnostic variation upper ratio U/(G-2): 0.0939636 at
  n=128,k=447;
- largest diagnostic positive slope ratio LHS/RHS: 0.188839 at n=128,k=329.
The ratios are merely diagnostic floating-point conversions; the pass/fail
decisions are exact integer inequalities. For the slope tests n=98 is
an extra case outside the required range. The variation parameter is
p=2n+2, exactly that needed when n=2(m-1) is the preceding source.
No claim is made about n>1024, and the center slope is not part of this scan.

Reproduce with the following Python integer implementation (same recurrence
and outward-rounded bounds as the executed GMP scanner; Python is a
portable reference, not the faster implementation that produced the counts).
Packing uses base 256^w > total coefficient mass, so carries cannot occur.

```python
def run(N=1024):
    P = [[1]]
    count_v = count_s = 0
    for m in range(1, N//2 + 1):
        n = 2*m
        L = 2*(m & -m)
        prev, half = P[-1], P[m//2]
        mass = L*sum(prev) + (1 << n)*sum(half)
        w = (mass.bit_length()+7)//8
        def pack(a, step=1):
            return int.from_bytes(b''.join(
                z.to_bytes(w, 'little') + b'\0'*(w*(step-1))
                for z in a), 'little')
        def unpack(z, length):
            b = z.to_bytes(length*w, 'little')
            return [int.from_bytes(b[i:i+w], 'little')
                    for i in range(0, len(b), w)]
        a = pack(prev)
        for j in range(L.bit_length()-1):
            a += a << (16*w*(1 << j))
        x = 1 << (8*w)
        b = pow(1+x, n)*pack(half, 2)
        d = len(prev)+2*(L-1)
        assert d == n+2*(len(half)-1)+1
        p = unpack(a+b, d)
        P.append(p)
        if m < 49:
            continue
        A, B = unpack(a,d), unpack(b,d)
        c = (d-1)//2
        R = p.copy()
        alt = sum(v if k%2 == 0 else -v for k,v in enumerate(p))
        R[c] -= alt if c%2 == 0 else -alt
        param = 4*m+2
        def ef(x,y):
            s = x+y
            if s == 0: return 0
            return x*y*((param-2)*s*s+(x-y)**2)//((param-2)*s**3)
        G1 = G2 = olde = U = 0
        for k in range(c):
            e = ef(R[k], R[k+1])
            G = R[k]-e-olde
            U += max(0, 4-(G-2*G1+G2))
            assert 10*U <= G-2, (n,k,'variation')
            count_v += 1
            if k:
                X = A[k-1]*B[k]-B[k-1]*A[k]
                Y = B[k+1]*A[k]-A[k+1]*B[k]
                rhs = A[k]**2*(B[k]**2-B[k-1]*B[k+1])
                assert 10*X*Y <= rhs, (n,k,'slope')
                count_s += 1
            G2,G1,olde = G1,G,e
    print(count_v,count_s)
run()
```

## 2. Growth transport instead of individual block PC

For a polynomial F with nonnegative coefficients define Growth(q,F) by

    (k+1) F_(k+1) <= (q+k) F_k    for every k>=0.

Equivalently all coefficients of
S_q(F)=q F-(1-X) F' are nonnegative. This is weaker than log-concavity.
If F has positive interval support and PC(p), p>=1, then Growth(p+1,F).
Indeed PC at a,b,c is c*(b+(p-1)*a) <= b*((p+1)*b-a).
The exact identity, with t the index of b, is

    (b+(p-1)*a)*((p+t+1)*b-(t+1)*c)
      = p*b*((p+t)*a-t*b)
        +(t+1)*(b*((p+1)*b-a)-c*(b+(p-1)*a)).

At zero, PC itself supplies the bound. At an interior positive b,
both summands on the right are nonnegative by induction and PC;
divide by the positive factor on the left. At the zero tail it is trivial.

More importantly, for F=(1+X)^r Q(X^2), r>=1, differentiation gives

    S_s(F)
      = [(s-r)+(s+r-2q)X]*(1+X)^(r-1)*Q(X^2)
        +2X*(1+X)^(r-1)*S_q(Q)(X^2).

Hence Growth(q,Q) implies Growth(s,F) when s>=r and s+r>=2q.
There is no minimum-mask restriction comparable to the PC refinement
theorem. Multiplication adds growth dimensions, by the exact identity
S_(p+q)(PQ)=S_p(P)Q+P S_q(Q). Every ordinary uniform factor has Growth(1).

## 3. Quantitative dominance of genuine blocks

Let F_i=sourceBlock(m,i). These are the genuine unrolled recurrence blocks,
not arbitrary approximations. For even i<m, write

    Q = numB(i) * product_{i<j<m} uniform(jumpLength(j))
    H = (1+X)^(2i) Q(X^2).

Then F_i=(1+X^2)H, F_(i+1)=(1+X)^2 H exactly, by jump_even_index
and numB_odd. Suppose i>=6 and the smaller source numB(i) is PC(2i-1),
as provided by the strong doubled-PC induction. Ordinary uniform
convolution gives PC(m+i-2) of Q, which implies Growth(m+i-1,Q).
The growth transport gives Growth(2m,H). The uniform and binomial
shape lemmas give H symmetric unimodal of degree 2*center(2m)-2.
For 1<=k<=center(2m),

    F_i[k] <= H[k]+H[k-1],
    k H[k] <= (2m+k-1) H[k-1],
    F_(i+1)[k]-F_i[k] = 2 H[k-1].

Therefore

    (m+2k) F_i[k] <= (m+k) F_(i+1)[k].

By unconditional coefficientwise sourceBlock_mono, every two-step
advance i -> i+2 with i>=6, whether even or odd, satisfies the same
contraction. Repeated advances give exponential suppression of earlier
blocks: for even i>=6, F_i[k] <= ((m+k)/(m+2k))^t F_(i+2t)[k].

In particular, for f_i=F_i[k] and any j<m, strong induction gives

    k sum_{i<=j} f_i <= (2m+8k) f_j.

For j<=7 use monotonicity and the eight-term bound. Otherwise use the
prefix bound at j-2, f_(j-1)<=f_j, and the two-step contraction, which
implies (2m+8k)(f_j-f_(j-2))>=2k f_j.
Summing over j yields the actual lag-moment bound

    k M_k <= (2m+8k) A_k,
    M_k=sum_{i<m} (m-i) F_i[k], A_k=sum_{i<m} F_i[k].

Thus the relative weighted lag is O(m/k), unlike the preexisting bound
A_k<=m B_k, which gives no concentration in the contributing block indices.

## 4. Growing edge region of the terminal slope obstruction

This section is a mathematical assembly; the complete source-level
Lean assembly is not yet checked. Let t>=1. For each i>=1, write

    F_i=(1+X)^(2i) Q_i(X^2),
    Q_i=numB(i)*product_{i<=j<m} uniform(jumpLength(j)).

Smaller-index PC(2i-1) gives Growth(2i,numB(i)) for i>=6; for
1<=i<=5 the same growth inequality follows directly from numB(1)=1,
numB(2)=numB(3)=[2,2,2], and
numB(4)=numB(5)=[4,10,18,18,20,18,18,10,4].
Product growth and transport give Growth(m+i,Q_i) and Growth(2m,F_i).

The exceptional zero block is not positive in odd degrees. Pair it
with F_1 instead: F_0+F_1=2(1+X+X^2)Q(X^2), where Q is the
product of m-1 ordinary uniform factors and has Growth(m-1).
At t=2u the ratio follows from u Q_u<=(m+u-2)Q_(u-1);
at t=2u+1 it follows from Q_u<=Q_u+Q_(u-1) (with negative
index zero). In both cases
t(F_0+F_1)[t]<=(2m+2t)(F_0+F_1)[t-1].
Summing gives t A_t<=(2m+2t) A_(t-1).
The top block B=F_m has t B_t<=(2m+t-1)B_(t-1).

There is also a lower bound for every genuine binomial mask:
if F=(1+X)^r Q(X^2), Q nonnegative, then

    (1+X)F'-rF = 2X(1+X)^(r+1)Q'(X^2)

has nonnegative coefficients. Hence t F_i[t]>=(2i-t+1)F_i[t-1].
Summing gives t A_t>=(2m-t+1)A_(t-1)-2 M_(t-1), while
t B_t>=(2m-t+1)B_(t-1).

Put alpha_t=A_t/A_(t-1), beta_t=B_t/B_(t-1), at positive lower-half
indices. The lag-moment bound at t-1 now gives, for 2<=t<=center,

    2m-t+1-4m/(t-1)-16 <= t alpha_t <= 2m+2t,
    2m-t+1 <= t beta_t <= 2m+t-1.

In particular if t>=512 and m>=1024*t,

    alpha_t >= m/t,     |beta_t-alpha_t| <= 3+5m/t^2.

The already existing smoothing_doublePC gives PC(2m-1) of B
under the strong induction at m. The adjacent-ratio version implies

    (beta_k-1)^2 <= (beta_k+2m-2)*(beta_k-beta_(k+1)).

For k>=2 and m>=2k, the preceding lower and upper bounds give
beta_k-1>=m/k and beta_k+2m-2<=3m. Thus
beta_k-beta_(k+1)>=m/(3k^2).

After division by positive coefficients, the *exact* terminal
slope-proximity inequality is

    2*(beta_k-alpha_k)/alpha_k*(beta_(k+1)-alpha_(k+1))
       <= beta_k-beta_(k+1).

For k>=512, 1024(k+1)<=m and 256(k+1)^3<=m^2, the left
side is bounded above by (2k/m)*(3+5m/k^2)^2.
Indeed, 54k^4+180mk^2+150m^2<=m^2 k follows by combining
256k^4<=m^2 k, 1024mk^2<=m^2 k and 512m^2<=m^2 k:
54/256+180/1024+150/512<1. This proves the desired bound
by m/(3k^2), which is <= the smoothing curvature.

The mathematical conclusion is a growing region of the *actual*
slope obstruction, conditional only on the already available smaller
source doubled-PC induction: for all sufficiently large m, indices
512<=k<=c m^(2/3) (a fixed small c>0) satisfy the slope inequality.
This is not merely fixed-index eventual positivity. The variation
obstruction and the rest of the slope body remain open.

## 5. Lean status and next steps

Candidate modules:
- BBFM7BlockGrowth: negative-binomial growth from PC; dyadic growth transport.
- BBFM7BlockContraction: exact block identity, core shape/PC, contraction.
- BBFM7BlockLag: integer finite prefix and lag-moment bounds.
- BBFM7SourceGrowth: product transport, growth of actual positive-index blocks,
  lower ratio from the binomial mask.
- BBFM7SlopeEnvelope: real arithmetic estimate and curvature-to-slope implication.

No terminal theorem, hidden axioms, or admitted proof gaps are supplied.
The candidate modules now compile in the integration environment with only
`[propext, Classical.choice, Quot.sound]`. In addition,
`BBFM7AggregateLagEnvelope.aggregate_lower_envelope` formalizes the first
division-free aggregate lower-ratio consequence of the weighted lag bound.
`BBFM7PairedBlockGrowth.paired_exceptional_ratio` verifies the exceptional
zero/one-block pair estimate, and
`BBFM7AggregateLagEnvelope.aggregate_upper_envelope` combines it with the
positive-block growth bounds.

The next formalization step is conversion to positive real ratios and the
final assembly in section 4. The proof remains incomplete until the
all-index variation and slope conditions (or an alternative terminal route)
are discharged.

## Positive-ratio envelope conversion

`Swarm.Contributions.BBFM7RatioError` now converts the division-free integer
block envelopes into positive real adjacent-ratio intervals.  In particular,
`growing_ratio_error` kernel-proves

```text
|beta_t - alpha_t| <= 3 + 5m/t^2
```

for `512 <= t` and `1024*t <= m`, conditional on the smaller-source doubled PC
family.  The same module proves `smoothing_ratio_curvature`: when additionally
`2*t^2 <= m`, the smoothing adjacent ratios satisfy

```text
m/(3*t^2) <= beta_t - beta_(t+1).
```

This is the exact input scale of `slope_of_error_budget`.  The remaining gap is
not the ratio estimates themselves but the final normalization: pass from the
proved ratio-coordinate inequality to the integer slope-proximity coefficients
with the correct `alpha/beta` factor, then cover slope positions outside the
quadratic envelope (`2*t^2 <= m`) and handle the variation obstruction.

## Ratio-to-slope assembly in the quadratic growing envelope

`Swarm.Contributions.BBFM7SlopeRatioAssembly.growing_slope_proximity` now
converts the positive ratio error and curvature bounds back into the exact
integer two-difference slope-proximity inequality for the recurrence summands.
The proved region is now `512 <= k`, `1024*(k+1) <= m`,
`256*k^3 <= m^2`, and `k+1 <= center(2*m)`, conditional on the smaller-source
doubled PC family.  The quadratic restriction was removed by
`smoothing_ratio_curvature_pc`, which uses the proved double-PC smoothing
closure `smoothing_doublePC` rather than the crude envelope curvature.  This
is a genuine coefficient-level slope result through the linearly growing
ratio-envelope region, subject to the cube budget needed by
`slope_of_error_budget`.

The remaining mathematical work is the complement of this region (large
middle/central indices and boundary positions), the geometric-summand PC
hypothesis, and the variation obstruction.  In asymptotic terms the new slope
region reaches well beyond the previously proved cubic edge
`8*(k+2)^3 <= m`, but it does not yet cover indices of linear order in `m`.

## Compressed slope complement

`GrowingSlopeComplement` and `slopeProximity_of_growing_complement` in
`BBFM7SlopeRatioAssembly` now isolate exactly the slope positions not covered
by the verified envelope: indices below `512`, indices with
`m < 1024*(k+1)`, indices violating `256*k^3 <= m^2`, and the upper boundary
`k+1 > center(2*m)`.  Conditional on the smaller-source doubled PC family,
every other lower-half slope-proximity position is kernel-proved.

This is the clean slope interface to use with the double-PC mixture theorem:
the remaining slope input can be quantified only over that complement, while
the geometric PC / residual variation obstruction is unchanged.

## Induction-aware terminal slope reduction

`Swarm.Contributions.BBFM7GrowingSlopeReduction.correctedBinaryLogConcavity_of_geometric_and_growingSlopeComplement`
threads the verified envelope through the double-PC strong induction itself.
At each even doubling step, the needed smaller-source doubled PC family is
reconstructed from the induction hypothesis; all growing-envelope slope
positions are then discharged.  Consequently the full conjecture is reduced to
exactly two independent inputs:

1. geometric-summand `PowerConcave (4*m-1)` for every `m >= 50`; and
2. `GrowingSlopeComplement`, namely slope proximity only at indices below
   `512`, outside the linear ratio region, outside the cube error budget, or at
   the center boundary.

This replaces the previous unrestricted all-`k` slope hypothesis in the
double-PC mixture route.  It is still conditional: no terminal proof or
counterexample is claimed, and the residual/variation input behind geometric
PC remains open.
