# Exponential midpoint surplus, linear residual bands, and local signed-tail control

Root #1, tasks #76 and #35. This is a mathematical partial result and
candidate Lean development, **not** a proof or refutation of the registered
conjecture. Based on main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27 and stacked on
the verified central-chord head 83a493befe1826098728c7ac873fb5633e7c1e6f
(#103). The single exact mass-normalization dependency is reused unchanged
from #86 head 91c3f5edd7a0a8b2522042b6807ef96c663be04b. No protected
source, toolchain, registry, or existing Lean module is modified.

## 1. Stronger source midpoint invariant, by exact centered binomial layers

Write P_m=numB(2m), B=1+X, c_m=center(2m), d_m=2c_m. For any
source index n>=32 set H(n)=2^floor(log2 n) and n_e=2 floor(n/2).
Let delta_V(z)=V[z]-V[z-1], with zero extension. The strengthened invariant is

    i<j<=center(n), i+j>=2 center(n)+1-H(n)
    => 16 (delta_numB(n)(i)-delta_numB(n)(j)) >= 3^n_e.     (SC3)

This replaces 2^n_e by ceil(3^n_e/16) in #103. The increase is essential
to pay the exponentially larger alternating prefix of a residual.

Use the verified midpoint-chord lemmas from #103. For any symmetric
unimodal mask M of degree d, there is the exact centered interval
decomposition

    M = sum_(s=0..floor(d/2)) w_s X^s U_(d+1-2s),
    w_s=M[s]-M[s-1]>=0,  M[-1]=0,
    U_l=1+X+...+X^(l-1).

At coefficient t, exactly the layers with s<=min(t,d-t) contribute
when 0<=t<=d; telescoping and reflection prove the identity. Each layer
transports the entire chord interval by d, since the window length
minus one plus twice the shift is d. Moreover, if the input delta_Q
has the appropriate chord and i<j, the retained layer gives

    delta_(M Q)(i)-delta_(M Q)(j)
      >= w_s [delta_Q(i-s-(d-2s))-delta_Q(j-s)]     (2s+1<=d).

Indeed the ordinary window margin is the difference of its exterior
pair plus the chord of the shorter interior window, which is
nonnegative. Every other centered layer has nonnegative chord.
There is no loss or approximation of the retained weight.

For the even binomial mask B^(2h), h>=2, take s=h-1 and the U_3
layer. Its weight w is

    w = choose(2h,h-1)-choose(2h,h-2),
    (h+2)w=3 choose(2h,h-1),
    2(h+1)^2 w >= 4^h.

For the last bound use choose(2h,h-1)>=choose(2h,h)/2 and
(2h+1) choose(2h,h)>=4^h, and
(2h+1)(h+2)<=3(h+1)^2. For h>=48 the exact integer inequality

    36(h+1)^2 3^h <= 4^h

holds at 48 and propagates since 3(h+2)^2<=4(h+1)^2. Consequently
w>=2*3^(h+2).

The finite base for SC3 is n=32,34,...,96. There are exactly 21,504
comparisons, all verified by the integer recurrence in Section 5
below. The minimum ratio delta-difference / 3^n in that base is

    1169501629071848 / 16677181699666569 > 1/16
    (n=34, distances 1,0).

For the induction, take n=2m, m>=49, and H=2^floor(log2 m). The
source recurrence and decomposition of #103 are unchanged:

    P_m = prefixNumerator(m,H-1)
          + sum_(i=H..m-1) sourceBlock(m,i) + sourceBlock(m,m).

The lower prefix contributes at least -4*amplitude(2m), by the
verified large-jump prefix chord margin. Every middle block contributes
nonnegatively by the smaller-source SC3 and the lossless chord
transfer (only weak chords are needed for these blocks).
For the top block write Q=B^2 numB(m)(X^2), and use the exact U_3
layer of B^(2m-2), shifted by m-2, so the exterior comparison is

    delta_Q(i-m)-delta_Q(j-m+2).

The duplication formula delta_Q(z)=delta_numB(m)(floor(z/2)) is exact.
The two floor indices are distinct, their sum is at least
2center(m)+1-H, and the upper one is at most center(m)+1.
If that index is <=center(m), apply the induction hypothesis. In
the crossing case use the protected strong_even slope theorem on
the lower index (it is within H of the center), and the upper
slope is nonpositive. In either case 16 times the exterior
difference is at least 3^(2 floor(m/2))>=3^(m-1).
The retained layer weight is >=2*3^(m+1), so the top block pays
2*3^(2m) in the scaled difference. Since

    64*amplitude(2m) <=64*4^m<=3^(2m)  (m>=49),

the whole scaled difference is >=3^(2m). Odd n follows from
numB_even_part and center_even_part. This proves SC3 for all n>=32
as a mathematical induction, with no LC/PC assumption.

## 2. Linear-width unconditional PC of the first AND second residual

Let R_1=residual(2m) and R_2=secondResidual(2m) as literally defined
on main. Their degrees are 2c_m-1 and 2c_m-2, and the exact
identities are

    B R_1=P_m-(-1)^c_m amplitude(2m) X^c_m,
    B R_2=R_1.

For m>=128, H=2^floor(log2 m), 1<=u<H/2, k=c_m-1-u, and q=1,2,
we prove

    2 R_q[k] >= R_q[k-1]+R_q[k+1].                       (LCENT)

In particular both literal residuals satisfy PowerConcaveAt(p) at
k for every p>=1, using their known coefficient nonnegativity
(strong_even for R_1, secondResidual_nonneg for R_2). The width is
H/2-1, linear in m (between roughly m/4 and m/2). This is not the
previous square-root sufficient band 64(u+1)^2<=m in #86.
It also applies to the second residual, relevant to the #43 route.

Write F_i=sourceBlock(m,i) and for i>m/2 define the actual positive
quotient block

    G_(i,q)=tailFactor(m,i) B^(2i-q) numB(i)(X^2).

For q=1, B G_(i,1)=F_i; for q=2, B G_(i,2)=G_(i,1).
For each such i, H(i)>=H/2, and 2i-q >= m-i+2. Reserve two
Bernoulli factors for exact dyadic duplication, and use one
factor for every jump to make U_(2 jumpLength(a)). All the
remaining Bernoulli factors and ordinary uniforms preserve the
chord interval. The resulting chord on delta_G has upper endpoint
2c_m+1-q and width at least H. At i=k,j=k+1 the midpoint condition
is 2u+1<=H for q=1, or 2u<=H for q=2, and hence holds. Thus every
upper block has nonnegative curvature at k.

The top block has a much stronger lower bound. Put t=m-2 and
Q=B^2 numB(m)(X^2). Then

    G_(m,q) = B^(2t) Q',  Q'=B^(2-q) Q.

In the even mask B^(2t) retain the exact U_3 layer (shift m-3).
Its exterior pair is at k-m+1,k-m+4 on Q'. For q=2 this is
the exterior pair of the source-top proof at i=k+1,j=k+2.
For q=1, delta_(B Q)(z)=delta_Q(z)+delta_Q(z-1), and the two
pairs are the source-top comparisons at (k+1,k+2) and (k,k+1).
All are in the input chord with width H, and k+2<=c_m by u>=1.
Therefore the exterior difference is >=3^(m-1)/16 in either case.
Using the exact weight estimate gives

    curvature(G_(m,q),k) >= 4^(m-2) 3^(m-1)/(32 m^2).     (TOP)

All bounds include the actual source coefficients, with no
unproved variation hypothesis.

The omitted prefix is L=prefixNumerator(m,floor(m/2)); by #86 its
total mass is <=A_m*5^floor(m/2), where A_m=amplitude(2m)<=4^m.
Let E_q=R_q-sum_(i>m/2) G_(i,q). At every index z<c_m the center
correction is absent, so

    E_1[z]+E_1[z-1]=L[z],
    E_2[z]+E_2[z-1]=E_1[z].

With zero padding this gives |E_1[z]|<=mass(L) and
|E_2[z]|<=(z+1)mass(L). Each negative curvature is bounded in
absolute value by 4(c_m+1)A_m*5^floor(m/2) at k (since k+1<c_m).
The center bound c_m<=m^2 follows immediately by induction from
center_double and center_even_part. The sufficient integer budget is

    4096 m^4 5^floor(m/2) <= 3^(m-1)   (m>=128).

It holds at 128 and 129 by exact arithmetic; advance by two using
5 m^4 <=9(m-2)^4 for m>=130. This budget makes (TOP) at least
4(c_m+1)A_m*5^floor(m/2). All the other upper blocks help; the
top pays the entire signed prefix error. This proves (LCENT).

Consequently the #105/#86 induction need not invoke the reverse
variation budget at these linear-band indices. The direct source
central PC region also follows from the ordinary curvature of
#103, so the mixed-slope inequality is not needed there to carry
the double-PC induction. The remaining noncentral intermediate
indices are not solved.

## 3. Local inverse-prefix bound without paying its entire mass

This is useful much farther from the center than Section 2. Take
any prefix cutoff 24<=a<=m and L_a=prefixNumerator(m,a). Its exact
reconstruction is

    L_a=B Q_a+C_a,
    Q_a=tailFactor(m,a) residual(2a),
    C_a=tailFactor(m,a) * ((-1)^c_a A_a X^c_a).

By the verified odd-jump product shape and the verified prefix
correction bounds of #103, Q_a is nonnegative and increasing on
the lower half of its odd-degree support (degree 2c_m-1), and
|C_a[z]|<=A_m. Also C_a[z]=0 for z<c_a. Let E_q be the error
after removing the upper quotient blocks through cutoff a, with
q=1,2. For 0<=z<c_m the source center correction is absent.

For E_1=Q_a+D, the recurrence D[z]+D[z-1]=C_a[z] proves
|D[z]|<=(z+1)A_m, and D[z]=0 for z<c_a. From BQ_a=L_a-C_a,
0<=Q_a[z]<=L_a[z]+A_m (or L_a[z] if z<c_a).
Hence the sharp local bounds are

    |E_1[z]| <= L_a[z]+(z+2)A_m 1_(z>=c_a),
    |E_2[z]| <= L_a[z]+(1+(z+1)(z+2)/2) A_m 1_(z>=c_a). (LOCAL)

For the second inequality, split the inverse of E_1 into inverse
of Q_a and inverse of D. The first inverse at z is in [0,Q_a[z]]
by induction using lower-half monotonicity. The second has
absolute value <=sum_(s<=z)(s+1)A_m, and vanishes below c_a.
Unlike the total-mass estimate, LOCAL bounds the signed
error by the literal coefficient of the omitted prefix plus a
small amplitude term supported only past the old center.

## 4. Adaptive actual weighted-tail control through the noncentral middle

Use the mathematical all-index growth/contraction from #110 (not
yet formalized in Lean): for every genuine block advance
4<=j<m, 1<=t<=c_m,

    F_j[t] <= rho_t F_(j+1)[t],
    rho_t=(2m+t-1)/(2m+2t-1),

and each prefix through a>=4 satisfies
sum_(j<=a) F_j[t] <= C_t F_a[t], C_t=max(5,1/(1-rho_t)).

Fix m>=256 and 2<=k<c_m-1. Set
s=min(k-1,m), r=ceil(log2 m), ell=ceil(4m/s), L=8 r ell,
a=m-L-1, and require a>=3m/4 (e.g. s>=320r suffices).
For every t in {k-1,k,k+1},

    1-rho_t >= s/(4m), C_t<=5m/s, rho_t^ell<=1/2.

For the last fact use (1-x)^ell <=1/(1+ell*x) (Bernoulli
inequality applied to reciprocals), and ell*x>=1.
With T_A=sum_(j=a+1..m-1) F_j, T=T_A+F_m, and R=L_a, we obtain
at all three adjacent coefficients

    0<=R[t]<=epsilon T_A[t]<=epsilon T[t],
    epsilon=(5m/s)*m^(-8)<=5/m^7.

This works below k=m as well as above; the number retained is
O((m/k) log m), not O(m). In the remaining cubic middle,
k grows at least as a constant times m^(1/3) at large m, so
the condition s>=320r is eventually automatic. This is an
all-index analytic estimate in its explicit region, not a
finite range extension.

For the actual mixed slope expression put B_top=F_m and
u_V=V[k-1]/V[k], v_V=V[k+1]/V[k],
M(A,B_top)=1-u_B v_B-2(u_A-u_B)(v_B-v_A).
All ratios of A_m, T_A, B_top lie between 0 and 3m/s
by #110 growth and reflected growth; the middle coefficients
are positive. The perturbation of each adjacent normalized ratio
after discarding R has absolute value <=epsilon*3m/s.
Therefore

    |M(A_m,B_top)-M(T_A,B_top)| <= 180(m/s)^3/m^8 <=180/m^5.

This is the actual normalized obstruction, not pairwise mixed-LC.

More importantly LOCAL applies to the same cutoff for both
residuals. Let U_q=sum_(j>a) G_(j,q); all these high blocks are
symmetric unimodal with degree 2c_m-q by pairing the sparse
jumps with Bernoulli factors, leaving an ordinary binomial
refinement with positive mask. Hence at t<c_m,
T[t]=[X^t] B^q U_q <=2^q U_q[t].
If t<c_a there is no amplitude error in LOCAL. Otherwise, since
the literal P_m is nondecreasing up to c_m and dominates
the prefix, P_m[t]>=P_a[c_a]>=3^(2a) (protected strong_even
central slope). As a>=3m/4,

    A_m <= (1+epsilon) (4^m/3^(2a)) T[t]
         <= (1+epsilon) (16/27)^(m/2) T[t].

The coefficient multiplying A_m in either LOCAL bound is at
most 4m^4 using c_m<=m^2. For m>=256, epsilon<=1 and
8m^9 (16/27)^(m/2)<=1; square the latter and verify
64 m^18 16^m<=27^m at 256, then induct since
(1+1/m)^18<27/16 for m>=256. For instance
(1+1/m)^18 <= 1/(1-18/m) <=256/238 <27/16, by bounding
each binomial term with (18/m)^l.
It follows simultaneously for q=1,2 that

    |R_q[t]-U_q[t]| <= 2^q (epsilon+1/m^5) U_q[t]
                    <= 5 U_q[t]/m^5.                 (TAIL-Q)

Thus the alternating/signed low prefix of BOTH literal residuals
is negligible to a proven polynomial relative accuracy across the
noncentral growing middle as well, not merely bounded by total mass.
This handles the dangerous inverse-Bernoulli error of the discarded
blocks without demanding the reverse variation inequality there.
The retained high-window curvature/PC and actual mixed-slope
margin still require a lower bound. TAIL-Q is not in itself LC/PC
of the retained mixture or of the original residual.

## 5. Independent executed exact integer checks

The following reproduces the verified numerical base for the
stronger chord and additional independent finite diagnostics.
It uses the exact source recurrence, packed without coefficient
carries. Below the source center no center correction enters
either inverse quotient. All comparisons are integers.

```python
P=[[1]]
base=source_checks=first_checks=second_checks=0
minimum=None; arg=None
for m in range(1,193):
    n=2*m; L=2*(m&-m); prev,half=P[-1],P[m//2]
    w=((L*sum(prev)+(1<<n)*sum(half)).bit_length()+7)//8
    bits=8*w
    def pack(a,s=1):
        return int.from_bytes(b''.join(x.to_bytes(w,'little')+
            b'\x00'*(s-1)*w for x in a),'little')
    a=pack(prev)
    for z in range(L.bit_length()-1):
        a+=a<<(2*bits*(1<<z))
    d=n+2*(len(half)-1)+1
    b=pow(1+(1<<bits),n)*pack(half,2)
    data=(a+b).to_bytes(d*w,'little')
    p=[int.from_bytes(data[i:i+w],'little') for i in range(0,len(data),w)]
    P.append(p)
    c=d//2; H=1<<(m.bit_length()-1)
    if m>=16:
        D=[p[k]-(p[k-1] if k else 0) for k in range(c+1)]
        K=3**n
        for aa in range(1,2*H):
            for bb in range(min(aa,2*H-aa)):
                z=D[c-aa]-D[c-bb]
                assert 16*z>=K,(m,aa,bb)
                source_checks+=1
                if m<=48:
                    base+=1
                    if minimum is None or z*minimum[1]<minimum[0]*K:
                        minimum=(z,K); arg=(m,aa,bb)
    if m>=128:
        R=[];S=[];x=y=0
        for v in p[:c]:
            x=v-x;y=x-y;R.append(x);S.append(y)
        for u in range(1,H//2):
            k=c-1-u
            assert 2*R[k]>=R[k-1]+R[k+1],(m,u,1)
            assert 2*S[k]>=S[k-1]+S[k+1],(m,u,2)
            first_checks+=1;second_checks+=1
for h in (48,49):
    assert 36*(h+1)**2*3**h<=4**h
for m in (128,129):
    assert 4096*m**4*5**(m//2)<=3**(m-1)
assert 64*4**6<=9**6
assert 64*256**18*16**256<=27**256
print(base,source_checks,first_checks,second_checks,arg,minimum)
```

Executed output for the comparisons:
`21504 1363968 4095 4095 (17, 1, 0) (1169501629071848, 16677181699666569)`.
The stronger residual-budget scalar bases can be checked
independently by the last assertions. These Python checks are
not Lean kernel certificates.

## 6. Formalization and unresolved goals

New candidate Lean modules:
- BBFM7StrongChordLayer.lean: exact centered-mask expansion,
  quantitative arbitrary-mask retained-layer bound, even binomial
  weight lower bound.
- BBFM7StrongCentralChord.lean: strengthened finite bases and
  source_strict_three, using the verified #103 chord transport.
- BBFM7LinearResidualChord.lean: quotient_linear_curvature,
  residual_linear_pc and secondResidual_linear_pc, using the
  literal recurrence and #86 mass normalization.

Sections 3 and 4 are mathematical developments, not fully Lean
formalized. The #110 source growth used in Section 4 is also a
mathematical theorem awaiting formalization, and not inferred
from the passing CI of a notes-only PR. No sorry, admit, native
proof shortcut, or new axiom has been intentionally introduced.
No local lean/lake/elan/gh is installed and direct git DNS fails;
the GitHub connector substitutes for the board CLI and commits.
The new Lean modules are **candidates** until the full
`python3 scripts/check_research.py --base origin/main`
build, contribution replay and axiom audit pass. The stack is
not merged. Root #1 remains open.

Next: verify the candidate modules on the pinned toolchain;
formalize LOCAL/TAIL-Q and #110 growth; prove an actual
positive PC/mixed-slope margin for the retained upper-window
blocks at noncentral indices, including the large dyadic carry
cases. The central residual band is unconditional mathematics;
neither of the remaining global obstructions is fully closed.
