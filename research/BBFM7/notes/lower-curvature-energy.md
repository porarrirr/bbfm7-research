# Lower-source curvature energy transported by the two-step binomial flux

Root #1, task #35. Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
This is a mathematical all-index bound, not a terminal proof.
It attacks the lower-prefix advance charge left by #115, rather than the
outer-mask stay charge already treated there. The source identification in
#105 is CI-green. The shorter-mask mathematical argument in #115 is used
below only with its stated shape/PC hypotheses; #115's Lean CI failed
(run 46437749583). No kernel verification of the new all-index argument
is claimed.

## 1. Main theorem

Let q_0,...,q_D be a positive log-concave sequence with D>=1, extended
by zero outside its support. Let n>=10, and set

    B_j = sum_i q_i choose(n,j-2i),
    H_j = sum_i q_i choose(n-1,j-2i).

Binomial coefficients are zero outside their natural range. Fix any
interior k with B_(k-1) B_(k+1)>0. Use the exact nearest-neighbor
two-step coupling of #112 and #115, and write c_i for the probability
of advance from i to i+1, s_i for the probability of stay at i.
Let

    r_i=q_(i+1)/q_i       (r_D=0),
    z_i=q_(i-1)/q_i       (z_0=0).

For 0<=i<D define e_i as the minimum of the following nonnegative
quantities (omit a listed relative drop when its denominator is zero
or the indicated index does not exist):

    1, r_i-r_(i+1), z_(i+1)-z_i,
    r_(i-1)/r_i-1       (i>=1),
    r_i/r_(i+1)-1       (i+1<D).

Then the following **all-index transport estimate** holds with no
unimodality, symmetry, or PC premise on q:

    (n+2) sum_i c_i e_i <= 600 sum_i s_i.                (1)

If H is LC at k-1 and k, this gives the dimension-free bound

    sum_i c_i e_i <= 300 gamma,
    gamma = B_k^2/(B_(k-1) B_(k+1))-1.                  (2)

The constants are conservative. Crucially, (2) has no growing factor
of n, including when gamma is arbitrarily small. No assumption about
the distance from the center or the number of lower support indices
is needed. In the actual source induction, H has precisely the
one-bit-deleted mask covered by the mathematical shorter-mask result
of #115. Thus (2) applies under the already available smaller-source
double-PC premise, not an additional unproved source LC conjecture.

## 2. Exact forward and backward curvature representations of stay mass

Put K_i=choose(n,k-1-2i), J_i=choose(n,k+1-2i)=K_(i-1),
W=B_(k-1), V=B_(k+1). For inclusive CDFs of the two posteriors,
c_i=F_-(i)-F_+(i) and s_i=F_+(i)-F_-(i-1). Ordinary LC and binomial
TP2 imply both masses nonnegative by the exact interlacing argument
of #112. In particular sum_i c_i+sum_i s_i=1. Direct finite expansion
gives

    WV c_i = sum_(a<=i<b) q_a q_b (K_a J_b-J_a K_b).    (3)

Every determinant here is nonnegative by binomial TP2, including
the zero-support cases. Let S=WV sum_i s_i. From the CDF difference
or from expectation of the change in lower index,

    S = WV + V sum_i i q_i K_i - W sum_i i q_i J_i.

Using J_i=K_(i-1), V=q_0 J_0+sum_i q_(i+1)K_i, obtain the exact
forward representation

    S = q_0 J_0 sum_i (i+1) q_i K_i
        + sum_(a<b) (b-a) K_a K_b q_a q_b (r_a-r_b).   (4)

Reflecting the two posteriors gives the exact backward representation

    S = q_D K_D sum_i (D+1-i) q_i J_i
        + sum_(a<b) (b-a) J_a J_b q_a q_b (z_b-z_a).   (5)

These boundary terms must NOT be dropped from the identities.
They are nonnegative and can therefore be dropped when obtaining
lower bounds. Both double sums in (4),(5) are nonnegative by LC.

## 3. The full lower-curvature charge and the three pair classes

Multiply (3) by e_i and sum, exchanging finite sums:

    WV sum_i c_i e_i
      = sum_(a<b) q_a q_b (K_a J_b-J_a K_b)
                     * sum_(i=a..b-1) e_i.            (6)

Let N=n+2, x=k+1-2a, y=k+1-2b, and
M_a=choose(N,x), M_b=choose(N,y).
If either M vanishes, both corresponding K,J vanish, so the
term is zero. Otherwise 0<=y<x<=N, x-y=2(b-a). The exact relations

    N(N-1) K_a = x(x-1) M_a,
    N(N-1) J_a = (N-x)(N-x-1) M_a

(and the same for b) yield the new two-bit minor identity

    N^2(N-1)^2 (K_a J_b-J_a K_b)
      = (N-1)(x-y)[N(x+y-1)-2xy] M_a M_b.

The bracket is <=N(N-1), since
N^2-Nx-Ny+2xy=(N-x)(N-y)+xy>=0. In particular

    N (K_a J_b-J_a K_b) <= (x-y) M_a M_b.              (7)

Split the pairs into the following disjoint classes.

**Class I: y>=N/3.** Then x,y>=N/3. Since N>=12,
t>=N/3 implies t-1>=N/4, hence
12t(t-1)>=N^2>=N(N-1). Consequently
M_a<=12 K_a and M_b<=12 K_b. By (7) and telescoping
sum_(i=a..b-1)e_i <= r_a-r_b,

    N q_a q_b (K_a J_b-J_a K_b) sum_i e_i
      <=288 (b-a) K_a K_b q_a q_b (r_a-r_b).

Summing this class costs at most 288 S by (4).

**Class II: y<N/3 and x<=2N/3.** Now N-x,N-y>=N/3,
so M_a<=12 J_a, M_b<=12 J_b. Using the other telescoping
sum_i e_i<=z_b-z_a proves the same bound with J weights
and z differences. Summing costs at most 288 S by (5).

**Class III: y<N/3 and x>2N/3.** Here d=b-a>N/6,
so d>=2 and d-1>=N/12. The determinant is at most K_a J_b.
For i=a,...,b-2 the relative drops telescope multiplicatively:

    sum_(i=a..b-2) e_i
      <= sum_(i=a..b-2) (r_i/r_(i+1)-1)
      <= r_a/r_(b-1)-1.

The last term e_(b-1) is bounded by the preceding
relative drop and hence also by r_a/r_(b-1)-1.
All denominators in these bounds are positive, since b<=D.
Using J_b=K_(b-1), q_b=r_(b-1) q_(b-1), therefore

    q_a q_b (K_a J_b-J_a K_b) sum_i e_i
      <= 2 K_a K_(b-1) q_a q_(b-1) (r_a-r_(b-1)).

Multiply by N<=12(d-1). The pair (a,b) maps injectively
to (a,b-1), which is ordered and belongs to (4).
Thus this whole remote class costs at most 24 S.
The important point is that the remote pair is paid by a SHORTER
aligned source minor, not by an inaccurate estimate of the ratio J/K
near a binomial endpoint.

Adding the three classes proves (1). This proof covers every possible
positive kernel support boundary. It does not require concentration,
a central limit theorem, or a tail truncation.

## 4. Conversion to actual smoothing curvature

Suppose H is LC at k-1 and k. The exact selected-bit probabilities
pi_j=H_(j-1)/B_j are nondecreasing across k-1,k,k+1 (by Pascal).
With x0=pi_(k-1), y0=pi_k, z0=pi_(k+1), all in [0,1],
the following identity and inequality hold:

    z0(1-x0)-y0(1-y0)-(z0-x0)y0(1-y0)
      =(z0-y0)(1-y0)^2+(y0-x0)y0^2+(z0-y0)(y0-x0)>=0.

Also 1+gamma=z0(1-x0)/(y0(1-y0)) when the interior H entries
are positive. This gives z0-x0<=gamma. At an interior k
with W,V>0 the two H entries at k-1,k are indeed positive:
the support of H is the entire interval [0,2D+n-1] for n>=2.
In the two-step coupling the number of selected bits increases by
two on a stay and by zero on an advance. Hence
2 sum s_i=n(z0-x0), so 2S<=n (B_k^2-WV).
Combine with (1), N=n+2, to obtain (2).

## 5. Connection with the literal remaining source advance term

Use the same definitions as #115:
m>=50, n=2m, h=floor(m/2), q_i=numB(m)[i],
L_l(i)=prefixNumerator(h,floor((m-l)/2))[i]/q_i, and
H_l(t) the no-split probability of l marked pairs of outer bits.
For the actual ratio R=A_m/B_m its two-step advance contribution is

    T_adv = sum_i c_i sum_(l=1..m)
                H_l(k-1-2i) (L_l(i+1)-L_l(i)).

This is an identity using the actual lower prefixes, not a replacement
by freely varying coefficients. The first charge in Cauchy-Schwarz for
this expression is now paid, with an absolute constant, by the
actual smoothing curvature (2). More explicitly, where e_i>0 put

    G_i = sum_l H_l(k-1-2i) (L_l(i+1)-L_l(i)).

Then

    |sum_(e_i>0) c_i G_i|^2
         <= 300 gamma * sum_(e_i>0) c_i G_i^2/e_i.

If e_i=0, that index must be handled separately; no division by zero
or automatic vanishing of G_i is asserted. The estimate eliminates
the growing n factor in the generic transport energy, but the
actual weighted quotient G_i^2/e_i still needs a source-specific
bound and the zero-energy indices need control. In particular this
does NOT prove a mixed-slope inequality or even prove that the whole
advance term is negligible. The outer mask result of #115 alone
cannot do that either.

There is a concrete positive diagnostic for the actual first
lower prefix. Let L=A_h/P_h, where P_h=numB(2h) and
A_h=jump(h-1)*P_(h-1). For every 25<=h<=128 and
0<=i<center(2h), all 49028 comparisons below held in exact arithmetic:

    9 (L(i+1)-L(i))^2 <= e_i min(L(i),L(i+1))^2.

This is a much sharper diagnostic than a generic LC estimate,
but is NOT an all-size theorem and does not include arbitrary lower
prefixes. Maximum observed normalized quotient was about 0.100176
at h=32,i=132. Proof of this source-sensitive gradient estimate
(or a weighted aggregate analogue with sufficient constants)
is the next genuinely mathematical step. It cannot follow solely
from positivity of q and LC, because arbitrary L on a flat
positive LC sequence can change while e_i=0.

## 6. Independent exact checks and reproducibility

The following checks (1), the two representations of S, and (2)
whenever the one-bit LC hypothesis holds. Python integers/Fraction
are used; no floating point decides a pass. It includes 23092
generic comparisons of positive integer LC sequences of lengths
2..6 with entries 1..4, mask n in {10,12,16,20}, and every interior
index. The actual source scan uses 910 odd lower-half positions
across m=8,12,16,24,32,48,64,96. Both scans passed. The maximum
observed E/gap was approximately 3.45960 (generic) and 3.99570
(actual source); these figures are diagnostics, not claimed constants.
Both stay representations were also checked on 1000 randomly
generated positive rational LC sequences.

~~~python
from fractions import Fraction as F
from math import comb
from itertools import product

def C(n,t): return comb(n,t) if 0<=t<=n else 0

def energy(q,n,k):
    D=len(q)-1
    K=[C(n,k-1-2*i) for i in range(D+1)]
    J=[C(n,k+1-2*i) for i in range(D+1)]
    W=sum(x*y for x,y in zip(q,K))
    V=sum(x*y for x,y in zip(q,J))
    if W*V==0:return
    r=[F(q[i+1],q[i]) for i in range(D)]+[F(0)]
    z=[F(0)]+[1/v for v in r[:-1]]
    e=[]
    for i in range(D):
        opts=[F(1),r[i]-r[i+1],z[i+1]-z[i]]
        if i:opts.append(r[i-1]/r[i]-1)
        if i+1<D:opts.append(r[i]/r[i+1]-1)
        e.append(min(opts))
    flow=0;S=0;E=F(0)
    for i in range(D+1):
        flow+=q[i]*(K[i]*V-J[i]*W)
        assert 0<=flow<=q[i]*K[i]*V
        S+=q[i]*K[i]*V-flow
        if i<D:E+=flow*e[i]
    assert flow==0 and (n+2)*E<=600*S
    B=sum(q[i]*C(n,k-2*i) for i in range(D+1))
    H=[sum(q[i]*C(n-1,j-2*i) for i in range(D+1))
       for j in range(k-2,k+2)]
    if H[0]*H[2]<=H[1]**2 and H[1]*H[3]<=H[2]**2:
        gap=B*B-W*V
        assert gap>=0 and 2*S<=n*gap and E<=300*gap

count=0
for D in range(1,6):
    for q in product(range(1,5),repeat=D+1):
        if any(q[i-1]*q[i+1]>q[i]**2 for i in range(1,D)):continue
        for n in (10,12,16,20):
            for k in range(1,n+2*D):
                energy(q,n,k);count+=1
assert count==23092

# Exact source recurrence with no carries in packed coefficients.
P=[[1]];gcount=0;acount=0
for h in range(1,129):
    q=P[h//2];prev=P[-1];n=2*h;L=2*(h&-h)
    d=n+2*(len(q)-1)
    w=((L*sum(prev)+(1<<n)*sum(q)).bit_length()+7)//8
    x=1<<(8*w)
    def pack(a,s=1):
        return int.from_bytes(b''.join(v.to_bytes(w,'little')+
              b'\0'*(w*(s-1)) for v in a),'little')
    def unpack(v):
        b=v.to_bytes(w*(d+1),'little')
        return [int.from_bytes(b[i*w:(i+1)*w],'little')
                for i in range(d+1)]
    a=pack(prev)
    for j in range(L.bit_length()-1):a+=a<<(16*w*(1<<j))
    A=unpack(a);B=unpack(pow(1+x,n)*pack(q,2))
    p=[x+y for x,y in zip(A,B)]
    P.append(p)
    if h in (8,12,16,24,32,48,64,96):
        for k in range(1,d//2+1,2):
            energy(q,n,k);acount+=1
    if h<25:continue
    r=[F(p[i+1],p[i]) for i in range(d)]+[F(0)]
    z=[F(0)]+[1/v for v in r[:-1]]
    ell=[F(a,b) for a,b in zip(A,p)]
    for i in range(d//2):
        opts=[F(1),r[i]-r[i+1],z[i+1]-z[i]]
        if i:opts.append(r[i-1]/r[i]-1)
        if i+1<d:opts.append(r[i]/r[i+1]-1)
        e=min(opts)
        assert e>0
        assert 9*(ell[i+1]-ell[i])**2<=e*min(ell[i],ell[i+1])**2
        gcount+=1
assert acount==910 and gcount==49028
print(count,acount,gcount)
~~~

## 7. Lean and board status

New candidate module Swarm/Contributions/BBFM7LowerCurvatureEnergy.lean
contains the two-bit determinant identity, interior one-third budget,
multiplicative relative-drop inequality, remote-pair compensation and
scalar three-class normalization. The full finite-sum/source application
in sections 1--5 has not yet been formalized or audited in Lean.
Do not mistake scalar helpers for a source-level terminal theorem.
Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). Keep #1 and #35 open. No existing Lean module,
protected source, registry or verification script was modified.
