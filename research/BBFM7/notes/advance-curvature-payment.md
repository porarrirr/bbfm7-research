# Relative curvature payment for lower-index advances

Status: mathematical partial result, with scalar Lean candidate
`Swarm/Contributions/BBFM7AdvanceCurvature.lean`. Not a proof or
refutation of RevisedConjecture7. The full source-level argument is not
yet formalized. No changes to the protected problem or definitions.

## 1. The actual transport problem

Use the notation of #105 and #115. P_m = numB(2m), h = floor(m/2),
Q = P_h, B = (1+x)^(2m) Q(x^2), A = P_m - B, and R_k = A_k/B_k.
Write q_u = Q_u and D = deg(Q). All coefficient sequences are extended
by zero. The genuine prefix is Q_a = sum_{j<=a} sourceBlock(h,j).

For 1 <= ell <= m put a_ell = floor((m-ell)/2),
L_ell(u) = (Q_{a_ell})_u / q_u on 0 <= u <= D, and let H_ell(t)
be the probability that a uniform t-subset of 2m labels splits none
of ell designated pairs. The exact source-block decomposition gives

    R_k = sum_ell E_{p_k}[L_ell(u) H_ell(k-2u)],
    p_k(u) = q_u binom(2m,k-2u)/B_k.

The parity-preserving coupling from #112/#115 transports p_(k-1)
to p_(k+1) with lower index changes 0 or 1. Its advance mass at cut
u is C_u = F_(k-1)(u) - F_(k+1)(u), with F inclusive CDF.
In particular C_u >= 0 and

    C_u <= p_(k-1)(u),  C_u <= p_(k+1)(u+1).

The genuinely missing contribution is the change of L_ell on an
advance (the upper-subset size t is unchanged):

    sum_ell sum_u C_u H_ell(k-1-2u) (L_ell(u+1)-L_ell(u)).

The target normalized mixed inequality is
2(R_k-R_(k-1))(R_(k+1)-R_k) <= R_k^2 gamma, where

    gamma = B_k^2/(B_(k-1) B_(k+1)) - 1.

A sufficient two-step criterion is (R_(k+1)-R_(k-1))^2 <= 2 R_k^2 gamma.
Absolute concentration estimates do not suffice when gamma tends to
zero. Here we obtain a relative estimate for the entire advance
measure, including the endpoint contributions of the actual kernel.

## 2. Advance transport pays lower local curvature

Assume m >= 50, m+1 <= k <= m+D, the smaller-row PC(2m-1)
induction premise of #105, and the mathematical short-mask lemma
of #115. The latter gives log-concavity of

    H = (1+x)^(2m-1) Q(x^2).

The existing shape facts give positive symmetric H, and D >= 2m-4.
The smaller-row PC premise implies Growth(2m,Q): for j>=1,
j q_j <= (2m+j-1)q_(j-1), by the PC ratio recurrence (as in #122).
The differentiation/refinement rule for Growth gives
Growth(2m+1,H): writing D_p(F)=pF-(1-x)F',

    D_s((1+x)^r Q(x^2))
      = (1+x)^(r-1) ([(s-r)+(s+r-2p)x]Q(x^2)
                      +2x D_p(Q)(x^2)),

with s=2m+1, r=2m-1, p=2m.

Define on the lower support

    r_u = q_(u+1)/q_u,   s_u = q_(u-1)/q_u,
    kappa_u = 1 - q_(u-1) q_(u+1)/q_u^2,
    eta_u = min(r_u-r_(u+1), s_(u+1)-s_u)  (0<=u<D).

Here r_D=s_0=0, kappa_0=kappa_D=1; all eta_u are nonnegative.
The new all-size relative estimates are

    sum_(u=0)^(D-1) C_u eta_u <= 94 gamma,                (T1)
    sum_(u=0)^(D-1) C_u min(kappa_u,kappa_(u+1))
        <= 2^21 gamma.                                    (T2)

These are not bounds on the absolute posterior variance. They
control the actual advance coupling by the local curvature of B.

### Raw wedge comparison, including the exceptional endpoint

Let N=2m-1, beta(t)=binom(N,t), zero outside 0<=t<=N, and

    W(a,b) = beta(a)beta(b+1) - beta(a+1)beta(b), a>=b.

Binomial log-concavity gives W>=0. Adjacent binomial recurrence
gives the following exact identities (valid also at zero boundaries):

    (N-a+1)(N-b+1) W(a-1,b-1) = (a+1)(b+1) W(a,b)
                               = (N+1)(a-b) beta(a)beta(b),
    (a+2)(b+2) W(a+1,b+1) = (N-a)(N-b) W(a,b).

If 0<=b<a<N, write x=(a+1)(b+1), y=(N-a)(N-b).
Both are positive and the shifted coefficients satisfy
x W <= 4y W_left and y W <= 4x W_right. Multiplication, cancellation
of xy, and AM-GM give W <= 2(W_left+W_right). At a=N,b>=0 the
left identity alone gives W<=W_left; at b=-1,a<N the right
identity gives W<=W_right. W vanishes outside 0<=a<=N,-1<=b<a.
The only unpayable individual wedge is (a,b)=(N,-1), where
W=1 and both neighboring wedges vanish.

For H_i define its posterior F_i^H(u) from weights q_v beta(i-2v)
and the unnormalized cut flux

    W_i(u)=H_i H_(i+1)(F_i^H(u)-F_(i+1)^H(u))
          =sum_(v<=u<w) q_v q_w W(i-2v,i-2w).

Write a=H_(k-2), b=H_(k-1), c=H_k, d=H_(k+1), and at each cut
L=W_(k-2), M=W_(k-1), J=W_k. All are nonnegative.
The exceptional wedge of M occurs only at even k, with
v=(k-2m)/2, w=k/2 and w-v=m. If u<=w-2, shift w to w-1,
still across the cut. Growth bounds q_w <= 3 q_(w-1)
since w>=m, and the wedge of L for (v,w-1) is W(N-1,0)=N^2-1.
If u=w-1, shift v to v+1, still across the cut, and use
q_(v+1)>=q_v by lower symmetry and unimodality:
v<=(D-m)/2. The resulting wedge of J is again W(N-1,0).
Thus the exceptional term is at most 3(L+J), while all other
terms together are at most 2(L+J). We obtain

    M_u <= 5(L_u+J_u)                                      (3)

for every cut, not merely away from kernel endpoints.

### Integrated curvature identity

Set X=bc-ad. Log-concavity of H implies X>=0 and

    B_k^2-B_(k-1)B_(k+1) = (b^2-ac)+(c^2-bd)+X >= X.

Shifting the lower index in the expectation of r_u under H_i
gives E_i r=(H_(i+2)-q_0 beta(i+2))/H_i. Discrete summation
by parts in the difference between H_(k-2) and H_(k-1) yields

    sum_u L_u (r_u-r_(u+1))
        = X - q_0[b beta(k)-a beta(k+1)] <= X.

The bracket is nonnegative: for each v, the binomial adjacent
ratio ordering (also with zeros) gives
beta(k-1-2v) beta(k) >= beta(k-2-2v) beta(k+1); sum with q_v.

Likewise E_i s=(H_(i-2)-q_D beta(i-2(D+1)))/H_i. The upper
boundary correction vanishes at the indices in question because
k+1<=m+D+1<2(D+1). Thus

    sum_u J_u (s_(u+1)-s_u)=X.

In particular sum L eta, sum J eta <= X and (3) gives
sum M eta <= 10X. Since B=(1+x)H, the exact advance mass is

    C_u = L_u/[b(a+b)] + M_u/(bc) + J_u/[c(c+d)].

This follows by expanding the CDFs of B_(k-1)=a+b and B_(k+1)=c+d
as mixtures of those of H. The four H coefficients are positive,
a<=b<=c, d>=a by symmetric unimodality, and the Growth bound
at indices >=m gives b<=3a,c<=3b,d<=3c. Therefore

    (a+b)(c+d) sum C eta
        <= ((c+d)/b +10(a+b)(c+d)/(bc)+(a+b)/c) X
        <= (12+80+2) X.

This proves (T1).

### Convert to normalized lower curvature

For 4u>=m with C_u>0, the coupling support implies
u+1<=floor((k+1)/2), hence D-u>=m/3 by D>=2m-4 and m>=50.
Growth(2m,Q) and its reflection give 1/7<=r_u<=9. Therefore

    eta_u=min(r_u kappa_(u+1),kappa_u/r_u)
          >= min(kappa_u,kappa_(u+1))/9.

The high-cut contribution to (T2) is at most 846 gamma.

For low cuts 4u<m, compare the wedges of J and L at any pair
v<=u<w. Put a'=k-1-2v>m/2, b'=k-1-2w. If b'>=m/4
and the J wedge is nonzero, the two shift identities give

    W(a'+1,b'+1) <= 4096 W(a'-1,b'-1)

by bounding the four numerator factors by 2m and the four
denominator factors below by m/4. If b'<m/4 and the J wedge
is nonzero, then b'>=-2, w>3m/8, and w-1>u. Map w to w-1
in L. For b'+1>=0, the ratio of the J wedge to this L wedge is

    [(a'-b')/(a'-b'-2)] [beta(a'+1)/beta(a'-1)] [a'/(a'+2)]
       <= 2 * 16 * 1 = 32.

The a'-b'-2 denominator is positive, since a'-b'>m/4.
For b'+1=-1 the ratio is simply beta(a'+1)/beta(a'-1)<=16.
Growth gives q_w<=7 q_(w-1) because w>3m/8.
The map is injective on the shifted subset. Hence J_u<=4320 L_u
on low cuts. Together with (3) and the formula for C this gives

    C_u <= 25926 L_u/(ab).

On these cuts u is below the lower center, so r_u>=1 and
min(kappa_u,kappa_(u+1))<=r_u-r_(u+1). Also
(a+b)(c+d)/(ab)<=48. Thus the low-cut contribution to (T2)
is at most 25926*48 gamma. Adding the high contribution
gives 1245294 gamma < 2^21 gamma, proving (T2).

## 3. The actual one-deletion prefix has relative drift control

For this part assume the stronger simultaneous induction in which
the earlier-row geometric component LC and mixed-slope inequality
are available. This is not a consequence of the smaller-row PC
premise alone. Also use the mathematical component Growth bounds
of #110; these and the #115 short-mask lemma still need formal
verification. For h>=50 decompose Q=P_h=A_h+B_h, and put
alpha_u=A_h[u]/Q[u], beta_u=1-alpha_u.

At a positive-support position u use u_A=A_(u-1)/A_u,
v_A=A_(u+1)/A_u, and analogously u_B,v_B. Write
d_A=1-u_A v_A>=0, d_B=1-u_B v_B>=0, d_Q=kappa_u,
x=u_A-u_B, y=v_B-v_A. The earlier mixed estimate is
2xy<=d_B. With alpha=alpha_u, beta=1-alpha,

    d_Q = alpha d_A + beta d_B - alpha beta xy
         >= alpha d_A + beta d_B/2.

Set r=v_Q=alpha v_A+beta v_B>0 (u<D).
The exact fraction drift is

    alpha_(u+1)-alpha_u = -alpha beta y/r.

If 0<=v_A,v_B<=T r for T>=1, then |y|<=T r.
When d_B<=1/2, the algebraic identity

    u_B y^2 = y(d_A-d_B)+v_A xy

and multiplication by v_B show
(1-d_B)y^2 <= T^2 r^2(d_A+3d_B/2).
Therefore y^2<=T^2 r^2(2d_A+3d_B).
Weighting by (alpha beta)^2 and using alpha,beta<=1 gives

    (alpha_(u+1)-alpha_u)^2
         <= 6 T^2 alpha beta d_Q.

If d_B>=1/2, the trivial |y|<=Tr instead gives a bound
T^2(alpha beta)^2<=4 T^2 alpha beta d_Q. Apply the same
argument backwards at u+1 (reflection swaps forward and backward
ratios and swaps the mixed factors) to get both endpoint bounds.

For the genuine A_h and B_h, T=9 suffices. Indeed Growth(2h)
and symmetric unimodality give ratios between 1 and 9 in
the lower half when t+1>=h/4. For t+1<h/4 the B_h ratio is
at least (2h-t)/(t+1)>=h/(t+1) by the binomial recurrence termwise.
A_h is the sum of h ordered blocks; those with ceil(h/2)<=j<h
have at least a third of the coefficient mass by coefficientwise
block order. Their binomial lengths 2j>=h give ratio at least
(h-t)/(t+1)>=3h/[4(t+1)] termwise (the even lift is nonnegative
and new boundary terms only help). Consequently the A_h ratio
is at least h/[4(t+1)]. Both ratios are at most (9h/4)/(t+1)
by Growth. Their quotient in either direction is <=9.
Reflection treats the upper half. Thus

    (alpha_(u+1)-alpha_u)^2
       <= 486 min(alpha_u(1-alpha_u) kappa_u,
                   alpha_(u+1)(1-alpha_(u+1)) kappa_(u+1)). (D)

This is a bound for the actual top prefix, obtained from earlier
recurrence inequalities, not an assumption about arbitrary ordered
prefix sequences.

For m>=100, the indices ell with a_ell=h-1 are ell=1,2 (m even),
or ell=2,3 (m odd). For these, L_ell=alpha. If m is odd the
ell=1 prefix is the whole Q and has zero drift. Define

    c_ell = sum_u C_u H_ell(k-1-2u)|alpha_(u+1)-alpha_u|,
    R_ell(j) = E_{p_j}[L_ell(u) H_ell(j-2u)].

Cauchy-Schwarz with weights alpha_u gives
c_ell^2 <= R_ell(k-1) sum C_u H_ell(t)(delta alpha)^2/alpha_u.
The ratio comparison above gives alpha_(u+1)/alpha_u<=9.
By (D) the latter energy is at most
4374 sum C_u min(kappa_u,kappa_(u+1)). From (T2),

    c_ell^2 <= 2^34 gamma R_ell(k-1).                       (A)

This is a uniform relative-curvature estimate for the actual
first nonconstant prefix on all the middle and lower-central indices
m+1<=k<=m+D. It involves no lower bound for gamma.

## 4. Exact-integer experiments and status

Using the actual recurrence (carry-free packed integer coefficients)
for parameters 1..128:
- 88,334 adjacent fraction steps at parameters 50..128; 176,668
  exact endpoint inequalities (D) and both component ratio bounds.
- At m in {50,64,65,100,127,128}, k from m+1 to the center
  in steps of 3: 1,029 positions, 622,340 raw-cut comparisons (3),
  26,228 low-cut wedge comparisons, and both relative energy bounds
  (T1 with constant 100, and T2), all passed.
- Energies computed by rounding each exact rational summand UP to
  a grid of denominator 2^100 before the comparison. No slack
  tolerance used for the final 100 and 2^21 comparisons.
- Maximum observed upper-rounded ratios were approximately
  3.9993443 (eta energy/gamma) and 3.9944564 (min-kappa energy/gamma).
  These are finite observations, NOT a proof of a universal constant 4.

See the exact check script embedded in the appendix. For the mathematical argument,
dependencies are #105, #110, #112, #115, #122 and the source-block
decomposition. The scalar Lean candidate has no claimed kernel
verification; it covers selected algebra, not (T1), (T2), (D), or
(A) instantiated in the actual BBFM source.

## 5. Remaining core

This does not close the mixed-slope bound: the constant in (A) is too
large, and all deeper prefixes a_ell<h-1 require source-specific
drift control. In particular summing (A) does NOT prove the required
bound by R_k^2 gamma. The reverse residual / negative-variation step
also remains open. The lower-row geometric LC and mixed-slope premises
used in section 3 must be included in a correctly ordered simultaneous
induction, not assumed circularly at the current row.

A promising precise next target is a sharp weighted advance-energy
inequality for all actual lower prefixes, including the near-center
case where gamma can be arbitrarily small. The raw wedge proof removes
the kernel-endpoint issue from that target. A proof of a constant 4
in (T2) would materially reduce the loss, but the scan does not
establish it. Do not merge this as a terminal proof.

## Appendix: exact check script

```python
"""Exact recurrence checks for advance-curvature-payment.md.

Run with Python 3, no third-party dependencies. Packed integer
convolution uses a base greater than the sum of all output coefficients.
The final relative energy comparisons are certified by rounding each
summand upwards on a common integer grid.
"""
from math import comb
from fractions import Fraction as F


def rows(N):
    P = [[1]]
    for m in range(1, N+1):
        L = 2*(m & -m)
        a, q, n = P[-1], P[m//2], 2*m
        w = ((sum(a)*L + (sum(q) << n)).bit_length()+7)//8

        def pack(xs, stride=1):
            return int.from_bytes(b"".join(
                x.to_bytes(w, "little")+b"\0"*(w*(stride-1))
                for x in xs), "little")

        def unpack(z, d):
            v = z.to_bytes(d*w, "little")
            return [int.from_bytes(v[i:i+w], "little")
                    for i in range(0, len(v), w)]

        d = n+2*(len(q)-1)+1
        aa = pack(a)
        for j in range(L.bit_length()-1):
            aa += aa << (16*w*(1 << j))
        bb = pow(1+(1 << (8*w)), n)*pack(q, 2)
        A, B = unpack(aa, d), unpack(bb, d)
        P.append([a+b for a,b in zip(A,B)])
        yield m, A, B, P[-1]


def check():
    P = [[1]]
    counts = [0]*5
    maxr = maxcurv = maxM = maxR = F(0)
    for m,A,B,Q in rows(128):
        P.append(Q)
        n = 2*m
        d = len(Q)-1
        if m >= 50:
            for u in range(d):
                a,b = A[u],B[u]
                ap,bp = A[u+1],B[u+1]
                assert min(a,b,ap,bp)>0
                assert ap*b<=9*bp*a and bp*a<=9*ap*b
                w=ap*Q[u]-a*Q[u+1]
                for i in [u,u+1]:
                    gap=Q[i]**2-(Q[i-1] if i else 0)*(Q[i+1] if i<d else 0)
                    assert gap>=0
                    assert w*w*Q[i]**4<=486*A[i]*B[i]*gap*Q[u]**2*Q[u+1]**2
                    counts[0]+=1
                counts[1]+=1
        if m not in [50,64,65,100,127,128]:
            continue
        q=P[m//2]
        D=len(q)-1
        N=n-1
        bs=[comb(N,t) for t in range(n)]

        def b(t):
            return bs[t] if 0<=t<N+1 else 0

        H=[]
        z=0
        for v in B[:-1]:
            z=v-z
            H.append(z)
        assert all(z>0 for z in H) and H[-1]==B[-1]
        assert all(H[k]**2>=H[k-1]*H[k+1] for k in range(1,len(H)-1))
        rr=[F(q[u+1],q[u]) for u in range(D)]+[F(0)]
        ss=[F(0)]+[F(q[u-1],q[u]) for u in range(1,D+1)]
        kap=[F(1)]+[F(q[u]**2-q[u-1]*q[u+1],q[u]**2)
                    for u in range(1,D)]+[F(1)]
        eta=[min(rr[u]-rr[u+1],ss[u+1]-ss[u]) for u in range(D)]
        assert min(eta)>=0
        for k in range(m+1,len(B)//2+1,3):
            a,bb,c,dd=H[k-2:k+2]
            X=bb*c-a*dd
            gap=B[k]**2-B[k-1]*B[k+1]
            assert 0<=X<=gap and a<=bb<=c and c<=3*bb and dd<=3*c
            v=[0]*4
            scale=1<<100
            el=er=em=ek=0
            for u in range(D):
                for i in range(4):
                    v[i]+=q[u]*b(k-2+i-2*u)
                L=v[0]*bb-v[1]*a
                M=v[1]*c-v[2]*bb
                R=v[2]*dd-v[3]*c
                assert min(L,M,R)>=0 and M<=5*(L+R)
                counts[2]+=1
                if 4*u<m:
                    assert R<=4320*L
                    counts[3]+=1
                E=(v[0]+v[1])*B[k+1]-(v[2]+v[3])*B[k-1]
                assert E>=0

                def ceilfr(x):
                    return -(-x.numerator//x.denominator)

                el+=ceilfr(L*eta[u]*scale)
                er+=ceilfr(R*eta[u]*scale)
                em+=ceilfr(E*eta[u]*scale)
                ek+=ceilfr(E*min(kap[u],kap[u+1])*scale)
                if L+R:
                    maxM=max(maxM,F(M,L+R))
                if 4*u<m and L:
                    maxR=max(maxR,F(R,L))
            # The first two diagnostics account for rounding errors.
            assert el<=X*scale+D and er<=X*scale+D
            # Strict final upper-bound certificates, no tolerance.
            assert em<=100*gap*scale
            assert ek<=2**21*gap*scale
            if gap:
                maxr=max(maxr,F(em,gap*scale))
                maxcurv=max(maxcurv,F(ek,gap*scale))
            counts[4]+=1
        print("m",m,"checks",counts,flush=True)
    print("counts",counts,"maxeta",float(maxr),"maxcurv",float(maxcurv),
          "M",float(maxM),"R",float(maxR))


if __name__=="__main__":
    check()

```
