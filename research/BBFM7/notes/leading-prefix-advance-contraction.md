# Contraction of the actual leading-prefix advance and a stronger mass exponent

Root #1; refs #35, #105, #110, #115, #119, #122. Base main
076a1cd75734ec8b7b2f9411fd373035d2ce6d27. This is a mathematical
advance on the actual lower-prefix transport, not a terminal proof.
The new Lean module contains candidate scalar lemmas; the source
arguments below have not been formalized in Lean.

Write P_m=numB(2m), A_m=jump(m-1) P_(m-1),
B_m=(1+X)^(2m) P_floor(m/2)(X^2), R_m=A_m/B_m coefficientwise
on the positive support, and w_m=A_m/P_m=R_m/(1+R_m).
Use the exact two-level source decomposition of #105.

## 1. Unconditional all-index mass bound with exponent below one third

For m>=2 put S_m=max_k P_m[k]/A_m[k] over the support.
The following improves the 7/5 dyadic recurrence of #115:

    S_m + 4 <= 2400 (5/4)^floor(log2 m).                 (MASS)

In particular, uniformly over the full support,

    m R_m[k]^3 >= (128/125)^floor(log2 m) / 2400^3
                 -> infinity.

This is an all-size coefficientwise argument, not a fitted exponent.

Put Z=(1+X)^2, Y=1+X^2. For any n>=2, the exact ratio of the
k-th coefficient of Y(1+X)^(n-2) to choose(n,k) is

    1 - 2*k*(n-k)/(n*(n-1)) >= (n-2)/(2*(n-1)).

This holds at both boundaries as well. In particular the ratio
is >=1/3 if n>=4 and >=c=99/200 if n>=101. Iterating the
coefficientwise comparison and multiplying by nonnegative
factors gives Y^ell Z^(m-ell) >= c^ell Z^m coefficientwise
for ell<=4, 2m-6>=101.

Let m=2h with h even and h>=56. Write D_r=sourceBlock(h,r).
The literal two-level formula of #105 is

    A_m = sum_(r<h) D_r(X^2) sum_(ell=1..m-2r) Y^ell Z^(m-ell).

The term at r=h-1 contains two masks; all earlier terms contain
at least four. Thus with coefficientwise inequalities and

    c2 = c+c^2 = 29601/40000,
    c4 = c+c^2+c^3+c^4 = 1474159401/1600000000,

we have

    A_m >= Z^m (c2 D_(h-1) + c4 sum_(r<=h-2) D_r)(X^2).

The last two LOWER blocks have an exact pair replacement, since
h-2 is even and numB(h-1)=numB(h-2):
D_(h-2)=Y H, D_(h-1)=Z H, where H contains (1+X)^(2h-4).
Consequently D_(h-2)>=c D_(h-1), by the very same binomial
comparison. Write X0=D_(h-1), X1=sum_(r<=h-2)D_r. Then
X1>=c X0, and

    c2 X0+c4 X1 >= (4/5)(X0+X1).

Indeed c4>4/5 and c2-4/5+c(c4-4/5)>0, a fixed rational identity.
This proves the actual source estimate

    A_(2h) >= (4/5) Z^(2h) A_h(X^2)      (h even, h>=56).   (1)

No PC premise, no saddle approximation, no truncation of
the lower source. Thus S_(2h)<=1+(5/4) S_h.
For even m=2h>=4 in general use just the first mask in the
same formula and 1/3 in place of c to get S_m<=1+3 S_h.
For odd m>=3 the final earlier block is exactly
Y Z^(m-1) P_h(X^2), so S_m<=4. At m=2 the exact vectors are
A=[2,2,4,2,4,2,4,2,2] and B=[2,8,14,16,16,16,14,8,2],
hence S_2<=9. These comparisons establish full-support
positivity of A_m inductively. For m<112 the coarse even
recurrence gives S_m+4<=2400 (at most five applications
from m=2). For m>=112 with odd h, S_m<=13. For m>=112
with even h, (1) implies S_m+4<=(5/4)(S_h+4).
Strong induction proves (MASS).

As a consequence of (MASS), if the mathematical outer-mask estimate
of #115 is used, C_mask<=20000 sqrt(gamma R/m), then actually

    C_mask/(R^2 sqrt(gamma)) <= 20000/sqrt(m R^3) -> 0.

The stronger smallness relative to R^2 sqrt(gamma), rather than
R sqrt(gamma), matters when trying to pay for the shrinking
contraction surplus in a dyadic induction. The outer-mask estimate
itself is not yet a kernel-checked theorem. Nothing here assumes it
to prove (MASS).

## 2. The actual leading prefix has a one-step curvature contraction

A difficulty with #115 is that the induction's mixed-slope inequality
bounds a PRODUCT of two neighboring slope differences, but each
lower-index advance uses a SINGLE difference. That difference
can now be controlled at either endpoint, without assuming monotonicity
of the prefix odds or a new bound on third differences.

Let A,B be positive triples centered at i. Write

    l=A[i-1]/A[i], r=A[i+1]/A[i],
    s=B[i-1]/B[i], t=B[i+1]/B[i],
    w=A[i]/(A[i]+B[i]), Q=A+B,
    a=Q[i-1]/Q[i]=w*l+(1-w)*s,
    b=Q[i+1]/Q[i]=w*r+(1-w)*t,
    g=(1-s*t)/(s*t), G=(1-a*b)/(a*b).

Assume the previous induction step provides LC of A and B
and the literal mixed-slope inequality, in normalized form

    l*r<=1, s*t<=1, 2(l-s)(t-r)<=1-s*t.

For orientation r>=t, multiply the mixed inequality by r and use
l*r<=1. This gives

    2*s*(r-t)^2 <= (1-s*t)*(r+2*(r-t)),
    2*(r-t)^2 <= g*t*(r+2*(r-t)).                         (2)

This already controls the single discrepancy. It requires no
estimate at the next index. If 1024*g<=w^2, (2) and t<=r imply

    2*(r-t)^2 <=3*g*r^2,
    16*(r-t)<=w*r,
    2*(r-t)^2 <= g*r*t*(1+w/8).                         (3)

The middle inequality follows by squaring positive sides:
256*(r-t)^2 <=384*g*r^2 <=(3/8)*w^2*r^2.

The exact mixture identity and the mixed budget give

    1-a*b
      =w*(1-l*r)+(1-w)*(1-s*t)-w*(1-w)*(l-s)*(t-r)
      >=(1-w)*(1-w/2)*(1-s*t).                         (4)

As l*t<=l*r<=1 and s*t<=1, we have t*a<=1.
Also g=(1+g)*(1-s*t). Since 0<=w<=1 and
1024*g<=w^2, we have (1+g)*(1+w/8)<=1+w/4.
Combine (3),(4) and
(1-w)*(1+w/4)<=(1-w/4)*(1-w/2):

    2*(r-t)^2*(1-w)^2*a
        <= (1-w/4)*r*(1-a*b).                          (5)

Now w'=A[i+1]/Q[i+1]=w*r/b, so that

    (w'-w)^2/(w*w') = (1-w)^2*(r-t)^2/(r*b).

Dividing (5) by a*r*b gives the desired actual odds contraction:

    2 (w'-w)^2/(w*w') <= (1-w/4) G.                   (ADV)

If r<t, reflect the triple centered at i+1; the very same
argument uses w' and G=gamma_Q(i+1). If r=t the difference
vanishes. Thus one can choose the endpoint according to the sign
of the actual odds change, even through an oscillation.

For the actual lower row h, w=w_h=A_h/P_h is exactly the
prefix ratio L_ell=Q_a/P_h in #115 for ell=1,2 when m=2h,
and ell=2,3 when m=2h+1 (ell=1 in the odd case has L=1
and zero lower advance). To apply (ADV) the induction
must retain the already-established mixed-slope inequalities and LC
of the two summands at smaller rows, as well as source PC;
this is stronger bookkeeping than an induction storing only P_h PC,
not a new all-size premise about L. No claim that those smaller
mixed-slope inequalities have already been proved universally.

## 3. The small-curvature hypothesis is automatic asymptotically

For a symmetric nonnegative lower sequence q with interval support
and Growth(d,q), d<=2m, let B=(1+X)^(2m) q(X^2).
Growth(d,q) means u*q[u] <= (d+u-1)*q[u-1].
It is available from the smaller-source PC induction of #105
(or the mathematical unconditional growth argument of #110).

In the bulk m<=k<=deg(B)-m define W(t)=choose(2m,t)*q[(k-t)/2]
on the correct parity and zero otherwise. For t<=m/2 with
W(t)>0 we have u=(k-t)/2>=m/4, hence q[u-1]>=q[u]/10.
For m>=32, the binomial two-step ratio gives

    W(t+2) >= m^2/[20*(t+1)^2] W(t).

Therefore m W(t)/(t+1)<=3(W(t)+W(t+2)), by AM-GM.
Summing over the low t part costs at most 6 sum W.
The high part costs at most 2 sum W. Thus for the normalized
actual posterior E[1/(t+1)]<=8/m, and symmetry gives
E[1/(2m-t+1)]<=8/m.

Write L(t)=t/(2m-t+1), U(t)=(2m-t)/(t+1). They are oppositely
monotone. The actual adjacent ratios B[k-1]/B[k] and B[k+1]/B[k]
are respectively at least E L and E U; boundary contributions
outside the middle support are nonnegative. Therefore

    1-B[k-1]B[k+1]/B[k]^2
      <= 1-(E L)(E U) <= E[1-L U]
      <= E[1/(t+1)+1/(2m-t+1)] <=16/m.

For LC B and m>=32, this implies 0<=gamma_B(k)<=32/m.
With (MASS) the hypothesis 1024 gamma_B<=w_m^2 is automatic
uniformly in the bulk for floor(log2 m)>=106, since

    32*(32*2400)^2*(25/32)^106 <=1,

and the factor decreases geometrically thereafter. The threshold
is deliberately enormous: this is an asymptotic source result,
not a claim that a practical finite bridge is available.
In particular the one-step curvature contraction in Section 2
holds throughout this bulk when the preceding step's mixed
budget and summand LC are available.

## 4. Exact curvature transport into the full outer posterior

There is also an exact way to measure which lower curvature is
seen by the advances. It clarifies why an independent estimate
for each fixed outer slice cannot pay for the whole sum.

Use the common-quantile coupling of #112/#115 between the
smoothing posteriors p_- at k-1 and p_+ at k+1, with advance
mass c_u from u to u+1 (and stay otherwise).
The two-point advance coupling follows from smaller-source LC.
Write q=P_floor(m/2), r_u=q[u+1]/q[u], s_u=q[u-1]/q[u].
For a bulk k such that all touched lower indices have positive
neighbors and the shifted convolutions have no extra endpoint
terms, one has the exact identities

    sum_u c_u (r_u-r_(u+1))
      = B[k+1]/B[k-1] - B[k+3]/B[k+1],

    sum_u c_u (s_(u+1)-s_u)
      = B[k-1]/B[k+1] - B[k-3]/B[k-1].                  (FLUX)

For example the first follows by writing E_(p_j) r_u=B[j+2]/B[j]
at j=k-1,k+1; the shift in u is exact. Subtract, and only
advances survive. The second uses the backward shift similarly.
No boundary assumption is implicit: a sufficient range is
k>=2m+3 and k+1<=2 deg(q)-2. The support then avoids the
q=0 denominators and the shifted sums have no lost endpoints.

In the smaller bulk [h,deg(q)-h] with all neighboring indices
there too, Growth(d,q), d<=2h, and symmetry imply r_u,s_u
are between 1/3 and 3. Hence

    sum c_u (gamma_q(u)+gamma_q(u+1)) <= 3 V_k,

where V_k is the sum of the two right sides of (FLUX).
Indeed gamma_q(u)=(s_(u+1)-s_u)/s_u and
gamma_q(u+1)=(r_u-r_(u+1))/r_(u+1).

For even m the two leading masks have the same exact lower
prefix L=w_h. Write H=H_1+H_2 (the no-split probabilities of
#115), R12(j)=R_1(j)+R_2(j). Define the actual signed charge
D12=sum c_u H(k-1-2u)(L(u+1)-L(u)).
By (ADV), Cauchy-Schwarz and the posterior marginal bounds,

    |D12|^2 <=
      (1-inf L/4)/2 *
      sqrt(R12(k-1) R12(k+1)) *
      sum c_u H(k-1-2u) sqrt(L(u)L(u+1))
                    (gamma_q(u)+gamma_q(u+1)).

Here inf L can be taken over the touched lower indices; the
chosen endpoint in (ADV) costs no extra factor. The first
Cauchy-Schwarz factor is bounded by the geometric mean of R12
at the two endpoints since c_u<=p_-(u),p_+(u+1), and the
outer bit count is unchanged on advances. Since H<=2 and L<=1
this gives, in particular,

    |D12|^2 <= 3(1-inf L/4) sqrt(R12(k-1)R12(k+1)) V_k.

This controls the SINGLE lower advance of the literal leading
pair in terms of previous-step inequalities and transported
curvature. It is not yet the terminal bound: the weighted
curvature term must be compared to the central output gamma
with the additional relative prefix mass, not merely the
four-neighbor span. The farther prefixes L_ell for ell>=3
(even m) or ell>=4 (odd m) also still need control.
Do not sum the separate estimates and claim the required
mixed-slope inequality. Reverse variation is independently open.

## 5. Exact arithmetic checks

Executed integer/rational script on rows m<=128:
- 35,089 generic six-tuples satisfying the signed hypotheses
  (352 satisfy the small-curvature premise).
- 100,605 actual coefficients satisfy (MASS).
- 7,989 actual coefficients in m divisible by 4, m>=112
  satisfy (1).
- 80,929 bulk coefficients satisfy both curvature upper bounds.
- 80,832 actual adjacent odds discrepancies satisfy (2)
  and the mixed-slope hypotheses at the selected orientation.
- 3,274 nonzero actual discrepancies satisfy the small-curvature
  premise and (ADV).
- 15 exact two-way posterior flux identities, on m=16,24,32,48,64.

Reproducer (Python standard library; integer packing has radix
greater than total mass, so no coefficient carries):

~~~python
from math import comb
from fractions import Fraction as F
from itertools import product
C=F(99,200);c2=C+C*C;c4=sum(C**l for l in range(1,5))
assert c2-F(4,5)+C*(c4-F(4,5))>0
assert 125<128
assert 32*(32*2400)**2*F(25,32)**106<=1
scalar=strong=0
for a0,a1,a2,b0,b1,b2 in product(range(1,9),repeat=6):
    da=a1*a1-a0*a2;db=b1*b1-b0*b2
    if da<0 or db<0:continue
    x=a0*b1-b0*a1;y=b2*a1-a2*b1
    if 2*x*y>a1*a1*db or a2*b1<a1*b2:continue
    q0,q1,q2=a0+b0,a1+b1,a2+b2;dq=q1*q1-q0*q2
    w=F(a1,q1);wp=F(a2,q2);g=F(db,b0*b2);G=F(dq,q0*q2)
    e=F((a2*b1-a1*b2)**2,a1*a2*b1*b2)
    E=(wp-w)**2/(wp*w);z=F(a2*b1,a1*b2)
    assert e<=g/2+g*(1-1/z)
    assert E==(1-w)*(1-wp)*e
    assert dq*b1>=(q1-a1*F(1,2))*db
    assert E<=(1+g)*(1-w)/(1-w/2)*G*(F(1,2)+1-1/z)
    scalar+=1
    if g<=(w/32)**2:
        assert 2*E<=(1-w/4)*G;strong+=1
assert (scalar,strong)==(35089,352)

P=[[1]];AA=[None];cnt=[0]*6;strongpositive=0
for m in range(1,129):
    q=P[m//2];L=2*(m&-m);d=2*m+2*(len(q)-1)+1
    mass=L*sum(P[-1])+(1<<(2*m))*sum(q)
    w=(mass.bit_length()+7)//8
    def pack(a,step=1):
        return int.from_bytes(b''.join(v.to_bytes(w,'little')+
            b'\0'*w*(step-1) for v in a),'little')
    def unpack(x):
        z=x.to_bytes(w*d,'little')
        return [int.from_bytes(z[i:i+w],'little') for i in range(0,len(z),w)]
    a=pack(P[-1]);mask=(1+(1<<(8*w)))**(2*m)
    for j in range(L.bit_length()-1):a+=a<<(16*w*(1<<j))
    A=unpack(a);B=unpack(mask*pack(q,2))
    Q=[x+y for x,y in zip(A,B)];P.append(Q);AA.append(A)
    if m>=2:
        e=m.bit_length()-1
        assert all(a>0 and (p+4*a)*4**e<=2400*5**e*a
                   for a,p in zip(A,Q))
        cnt[0]+=d
    if m>=112 and m%4==0:
        T=unpack(mask*pack(AA[m//2],2))
        assert all(5*a>=4*t for a,t in zip(A,T))
        cnt[1]+=d
    if m>=32:
        for k in range(m,d-m):
            b0,b1,b2=B[k-1:k+2];db=b1*b1-b0*b2
            assert db>=0 and m*db<=16*b1*b1 and m*db<=32*b0*b2
            cnt[2]+=1
        for k in range(m,d-m-1):
            a0,a1,a2=A[k-1:k+2];b0,b1,b2=B[k-1:k+2]
            if a2*b1<a1*b2:
                a0,a1,a2=A[k+2],A[k+1],A[k]
                b0,b1,b2=B[k+2],B[k+1],B[k]
            q0,q1,q2=a0+b0,a1+b1,a2+b2
            db=b1*b1-b0*b2;da=a1*a1-a0*a2;dq=q1*q1-q0*q2
            assert da>=0 and db>=0
            assert 2*(a0*b1-b0*a1)*(b2*a1-a2*b1)<=a1*a1*db
            num=(a2*b1-a1*b2)**2
            z=F(a2*b1,a1*b2);g=F(db,b0*b2)
            er=F(num,a1*a2*b1*b2)
            assert er<=g/2+g*(1-1/z)
            cnt[3]+=1
            if db*32**2*q1*q1<=b0*b2*a1*a1:
                E=F(num,a1*a2*q1*q2)
                assert 2*E<=(1-F(a1,q1)/4)*F(dq,q0*q2)
                cnt[4]+=1;strongpositive+=num>0
    if m in (16,24,32,48,64):
        N=len(q)-1;n=2*m;cs=[comb(n,j) for j in range(n+1)]
        def W(k,u):
            t=k-2*u
            return q[u]*cs[t] if 0<=u<=N and 0<=t<=n else 0
        for k in sorted(set([3*m+2,(3*m+d//2)//2,d//2-2])):
            if not(3*m+2<=k<d//2-1):continue
            den=B[k-1]*B[k+1];cm=cp=0;fw=bw=F(0)
            for u in range(N+1):
                wm,wp=W(k-1,u),W(k+1,u)
                cm+=wm;cp+=wp
                c=cm*B[k+1]-cp*B[k-1]
                assert 0<=c<=wm*B[k+1]
                if c:
                    assert 1<=u<N-1
                    fw+=c*(F(q[u+1],q[u])-F(q[u+2],q[u+1]))
                    bw+=c*(F(q[u],q[u+1])-F(q[u-1],q[u]))
            assert cm==B[k-1] and cp==B[k+1]
            assert fw/den==F(B[k+1],B[k-1])-F(B[k+3],B[k+1])
            assert bw/den==F(B[k-1],B[k+1])-F(B[k-3],B[k-1])
            cnt[5]+=1
assert cnt==[100605,7989,80929,80832,3274,15]
assert strongpositive==3274
~~~

## Verification and remaining goal

The new Lean file formalizes the normalized mixture margin, the
single-step odds bound and contraction, and the exact rational
paired-mass upgrade as candidate lemmas. Local lean/lake/elan/gh
are absent and GitHub DNS fails; repository actions used the
connector rather than the prescribed CLI. No local kernel check
or axiom audit is claimed. Run
`python3 scripts/check_research.py --base origin/main`
on the pinned toolchain. Source mass comparison, binomial
curvature upper bound and (FLUX) need source-level formalization.
The mathematical open step is the weighted curvature comparison
for the full prefix mixture (including farther cutoffs), and
the separate reverse-residual obstruction. No protected source
changed, no terminal theorem, no claim of closing #1.
