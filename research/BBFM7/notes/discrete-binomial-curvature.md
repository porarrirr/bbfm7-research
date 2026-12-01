# Fourier-free small-z curvature from an exact binomial score

Status: new mathematical argument for an unbounded source region, **not yet
a kernel-checked source theorem**. The Lean contribution proves candidate
algebraic ingredients; the literal terminal conjecture remains open.
Issue #137 / root #1. Related #86, #157, #158, #160, #161, #162, #165, #167.
During this session #167 independently found the same exact binomial score
method for z<=1/16,N>=64 and z<=1/8,N>=256. The distinct improvement here
is the N>=15 entry, explicit m>=4096 domain, and stronger uniform margin
1/(288N); both approaches require source formalization.
The recent #160 and #161 report paper-level all-row coverage, including an
external finite check. This note is an independent simplification of the
small-z part, rather than a claim of a new globally complete proof.

## Result

Let P_m=numB(2m), and C_m be the positive core from #86, so
P_m=zeroBlock(2m)+(1+X)^2 C_m. Let F=P_m, (1+X)C_m, or C_m,
respectively, with d=0,1,2 unit factors deleted. Put

- w_i=2^i, m_i=floor(m/w_i), p_i=z^w_i/(1+z^w_i), p=p_0,
- mu(z)=sum_i 2m_i w_i p_i, N=mz.

For **every m>=4096, 0<z<=1/8, N>=15**, and every integral
k=mu(z)-(3/2+(d-1)p), the following mathematical bound holds:

  1 - F[k-1]F[k+1]/F[k]^2 >= 1/(288N).

In cases A and B below the bound is >=1/(64N). The proof is direct
for the actual tilted coefficient distribution. It uses no earlier-row
LC/PC hypothesis, Fourier inversion, Gaussian approximation, interval
mesh, or finite cutoff in m. It does not establish the other tilt regions,
the external finite-check soundness, or a terminal Lean theorem.

## 1. Literal path decomposition

Write J_r=sum_{j=0}^{2 lowbit(r)-1} X^(2j). The protected recurrence is

  P_m=J_m P_(m-1)+(1+X)^(2m) P_floor(m/2)(X^2).

Define Q_(m,a)=P_a product_{a<r<=m} J_r, for 0<=a<=m.
Since J_r=(1+X^2) for odd r and J_r=(1+X^2) J_(r/2)(X^2)
for even r, recurrence unrolling gives exactly

  Q_(m,a)=sum_{j=0}^a (1+X)^(2j) (1+X^2)^(m-j)
                              Q_(floor(m/2),floor(j/2))(X^2).

Iterate until m_i=0. Paths are j_i<=m_i and
j_(i+1)<=floor(j_i/2), all j_i>=0. With l_i=m_i-j_i their
polynomial is product_i (1+X^w_i)^(2j_i)(1+X^(2w_i))^l_i.
For d>0 exclude j_0=0 and remove d unit factors, exactly the
positive core and its once-smoothed version (the core recurrence
follows immediately by deleting the zero-root path). On evaluating
at positive z, path weights are proportional to product_i r_i^l_i,
where r_i=1-2p_i(1-p_i)=(1+z^(2w_i))/(1+z^w_i)^2.
Thus the normalized tilted distribution of F is a mixture of
independent Bernoulli sums along these paths. No replacement by a
surrogate distribution is made.

Condition on preceding l_i. The allowed current lag interval has
minimum L_i=m_i-floor(j_(i-1)/2) <= (l_(i-1)+1)/2, and a finite upper
cap. Future completion mass is antitone in the current lag since
increasing that lag only restricts the future feasible paths.
Consequently the excess e_i=l_i-L_i satisfies the stronger survival
ratio Pr(e_i>=s+h | past)<=r_i^h Pr(e_i>=s | past): shift the tail
by h and use antitonicity of future mass. Root has L_0=0 (and for
d>0 an upper cap m-1). In particular

  E e_i <= r_i/(1-r_i),
  E e_i^2 <= r_i(1+r_i)/(1-r_i)^2.

For the root survival ratio, writing T(s)=Pr(l_0>=s), use
sum_{h>=1}T(s+h)<=r_0 T(s)/(1-r_0), sum over s>=1, and
E l_0^2 = sum_{s>=1}(2s-1)T(s), to get
E l_0^2 <= (1+r_0)/(1-r_0) E l_0.

Set a_i=2w_i(p_i-p_(i+1)), D=sum a_i l_i, so the conditional path
mean is mu-dp-D. At the root, with r=r_0,
p-p_1=p(1-p)(1-2p)/r, a_0 r/(1-r)=1-2p<=1,
and a_0(1+r)<=2(1-r). For the last inequality square
(1-2p)(1+r)<=2r and use (1-2p)^2=2r-1 and
4r^2-(2r-1)(1+r)^2=(1-r)(2r^2+r+1)>=0.
It follows that

  E(a_0 l_0)<=1,    E(a_0 l_0-1)^2<=1.

For z<=1/8, the geometric second moment implies
||p_i e_i||_2<=1/(sqrt(2)(1-p_i)), <=4/5 at root
and <=3/4 thereafter. For i>=1, p_i/p_(i-1)<=9/64
and p_i/2<=1/130. Minkowski, l_i<= (l_(i-1)+1)/2+e_i,
and induction therefore give ||p_i l_i||_2<=1 for all i.
Let H bound the high-stride deficit in L2. Both estimates hold:

  H=||sum_{i>=1} a_i l_i||_2
      <=2 sum_{w>=2 dyadic} min(w,m z^w),
  H<=2m z^2/(1-z^2).

Consequently E D<=1+H and E(D-1)^2<=(1+H)^2.

## 2. Exact binomial quadratic score

Write b_n(j)=choose(n,j)p^j(1-p)^(n-j), zero outside [0,n].
Let B(t)=b_(n+2)(t), M=max B, A=(n+2)p(1-p), a=1-2p,
T=(n+2)(n+1)p^2(1-p)^2, t=j+1 and u=t-((n+1)p+1/2).
The identities multiplying each b_n(j-1), b_n(j), b_n(j+1)
by T yield, including the exterior immediate neighbors,

  T (2 b_n(j)-b_n(j-1)-b_n(j+1))
      = B(t) [ A+a^2/4-u^2 ].

This is exact; e.g. the middle multiplier is
2t(n+2-t)p(1-p), the left one t(t-1)(1-p)^2, the right
one (n+2-t)(n+1-t)p^2. Outside these indices both sides vanish.

For the global envelope put s=(n+3)p, t0=floor s (a mode of B),
f0=s-t0 and x=t-s. For t>=t0, each upward ratio B(j+1)/B(j)
has loss (j+1-s)/((j+1)(1-p)), denominator >=(n+3)p(1-p).
For t<t0, each downward ratio B(j-1)/B(j) has loss
(s-j)/((n+3-j)p), with the same lower denominator bound.
Sum these nonnegative losses and use product(1-loss)>=1-sum(loss).
Their summed numerator is (x^2+x+f0(1-f0))/2, bounded by
(x+1/2)^2/2. The bounds continue to the first zero outside the
support by the last ratio being zero, and farther outside since
the squared distance increases. As x+1/2=u+a,

  M[1-(u+a)^2/(2A)] <= B(t) <= M.

For A>=4 and 0<=a<=1 this implies the signed envelope

  T Delta b_n(j) >= M[A-(3/2)u^2-a u-a^2/2].

Indeed write S=A+a^2/4-u^2, q=(u+a)^2/(2A). If S<=0,
use B<=M and the difference between S and the bracket is
(u+a)^2/2+a^2/4. If S>=0, use B>=M(1-q).
When S<=A, q(S-A)<=0; when S>A, u^2<a^2/4 and hence
q<=1, so q(S-A)<=a^2/4. The desired inequality follows in
either case from S(1-q)>=S-(u+a)^2/2-a^2/4.
The key point is that the envelope covers the entire integer
line, not only a concentration window.

## 3. Conditional binomial extraction and averaging

Choose f from the table below, L=ceil(f m), good event G={l_0<=L},
n=2m-2L-d. Its complement has mass beta<=r_0^L<=
exp(-2 f N/(1+z)^2). For every good path extract the *same*
n unit bits as an independent binomial b_n, conditional on that
path, and let R be the remaining weighted Bernoulli sum.
For fixed k at the claimed saddle, u=k+1-R-((n+1)p+1/2)
has conditional mean D-1, so

  E[1_G u^2] <= V_R+(1+H)^2,
  E[1_G u] <= H+beta,

where V_R=E[1_G Var(R|path)]. The latter follows from D>=0
and E D<=1+H. A variance upper bound is

  V_R <= 2fN + 4Nz/(1-2z^2) + Eextra + 2z,
  Eextra=4(1+z)(z+4z^2/(1-4z^2)).

Indeed the remaining unit bits number at most 2L; the high
singleton variance is at most 2m sum_{w>=2} w z^w;
the doubled bits contribute at most
4 sum_w w^2 E l_i z^(2w) <=4 sum_w w^2 z^w(1+z^w).
These geometric majorants use the dyadic ratios bounded by 2z^2
and 4z^2 respectively from w>=2.

Let h_k denote the tilted, normalized coefficient mass of F.
For bad paths Delta h_k >= -1 conditionally (the two different
neighbor events have total probability <=1). Average the envelope
on good paths and subtract beta. With bracket

  K=A(1-beta)-(3/2)(V_R+(1+H)^2)-H-beta-1/2

we get Delta h_k >= M K/T-beta. The term -a E[1_G u]
was bounded below by -H-beta, and -a^2 Pr(G)/2 by -1/2.
Also h_k <= max b_n + beta <= M/(1-p)^2+beta,
because B=b_n convolved with two additional Bernoulli bits.
Chebyshev on B gives M>=1/(6 sqrt A) for A>=4: at least
3/4 mass is within 2sqrt A of the mean, on <=4sqrt A+1 integers.

## 4. Uniform scalar budgets (no interval mesh)

All five cases together cover m>=4096 and 0<z<=1/8, N>=15:
if 15<=N<=32 then z<=1/128; otherwise N>=32. In cases
C,D,E the z lower endpoint and m>=4096 imply the stated N minimum.

| Case | Domain | f | A/N upper | K/N lower | beta upper rate |
|---|---|---:|---:|---:|---:|
| A | 15<=N<=32, z<=N/4096 | 3/10 | 141/100 | 1/4 | 59/100 |
| B | N>=32, z<=1/64 | 1/6 | 17/10 | 2/5 | 8/25 |
| C | N>=64, 1/64<=z<=1/32 | 1/8 | 2 | 1/3 | 23/100 |
| D | N>=128, 1/32<=z<=1/16 | 1/12 | 2 | 1/2 | 14/100 |
| E | N>=256, 1/16<=z<=1/8 | 1/16 | 47/25 | 1/10 | 9/100 |

Here beta<=exp(-rate*N). In every case
A/N>=(2-2f-2/4096)/(1+Z)^2, where Z is the upper z
endpoint (n+2=2m-2ceil(fm)-d+2), so A>=4.
Upper A/N follows from (2-2f+2/4096).

A: H<=N^2/2000; V_R/N<=3/5+N/1000+1/500<=634/1000.
The convex function (1+N^2/2000)^2/N is <=83/1000 on [15,32]
by endpoint comparison (expand as 1/N+N/1000+N^3/4000000).
Thus (V_R+(1+H)^2)/N<=717/1000, (H+beta)/N<=161/10000.

B-E: use min(w,m z^w)<=sqrt(w m z^w) to bound H/sqrt N.
For B, 2sqrt(2z)/(1-sqrt(2)z)<= (9/25)/(1-3/128)<3/8.
For C-E bound the w=2 contribution by 4/sqrt N and
w>=4 by 4 z^(3/2)/(1-sqrt(2)z^2). Upper bounds respectively
are 1/2+(9/400)/(1-3/2048)<21/40,
71/200+(1/16)/(1-3/512)<21/50, and
1/4+(9/50)/(1-3/128)<7/16.
Thus use h=3/8,21/40,21/50,7/16 and r=9/50,1/8,9/100,1/16
as bounds on H/sqrt N and 1/sqrt N. Put W=V_R/N+(h+r)^2.
The table lower bound for K/N follows from

  lower(A/N)*(1-1/10000) - 3W/2 - h*r
                           - 1/(10000 Nmin) - 1/(2Nmin).

Use beta<=1/6000 for A, beta<=1/10000 otherwise. The tail
payments also give beta<=M/(16N) in A/B and beta<=M/(72N)
in C-E: use M>=5/(36sqrt N),1/(8sqrt N),1/(9sqrt N)
respectively, and exact Taylor lower bounds for exp(rate*Nmin).
The function N^(3/2) exp(-rate*N) decreases beyond Nmin.
All scalar comparisons can be checked by the following small
rational script. It also checks the signed score and eligible
envelope directly for 10650 index cases, merely as diagnostics.

```python
from fractions import Fraction as F
from math import comb, factorial

def b(n,k,p):
    return F(comb(n,k))*p**k*(1-p)**(n-k) if 0<=k<=n else F(0)
count=0
for n in range(1,61):
 for z in [F(1,2),F(1,8),F(1,16),F(1,64),F(1,128)]:
  p=z/(1+z); A=(n+2)*p*(1-p); a=1-2*p
  T=(n+2)*(n+1)*p*p*(1-p)**2
  M=max(b(n+2,k,p) for k in range(n+3))
  for j in range(-2,n+3):
   u=j+1-((n+1)*p+F(1,2)); S=A+a*a/4-u*u
   lhs=T*(2*b(n,j,p)-b(n,j-1,p)-b(n,j+1,p))
   assert lhs==b(n+2,j+1,p)*S
   if A>=4: assert lhs>=M*(A-F(3,2)*u*u-a*u-a*a/2)
   count+=1
print('score/eligible envelope tests',count)
rows=[('A',15,F(1,128),F(3,10),F(141,100),F(1,4),F(59,100),F(31,8),F(576,5),6000),
('B',32,F(1,64),F(1,6),F(17,10),F(2,5),F(8,25),F(17,3),128,10000),
('C',64,F(1,32),F(1,8),F(2),F(1,3),F(23,100),F(8),648,10000),
('D',128,F(1,16),F(1,12),F(2),F(1,2),F(14,100),F(23,2),648,10000),
('E',256,F(1,8),F(1,16),F(47,25),F(1,10),F(9,100),F(16),648,10000)]
hs=[None,F(3,8),F(21,40),F(21,50),F(7,16)]
rs=[None,F(9,50),F(1,8),F(9,100),F(1,16)]
for i,(name,N,Z,f,ahi,bmin,rate,sq,coef,bd) in enumerate(rows):
 al=(2-2*f-F(2,4096))/(1+Z)**2
 assert al*N>=4 and rate<=2*f/(1+Z)**2 and sq*sq>=N
 e=sum((rate*N)**j/F(factorial(j)) for j in range(33))
 assert e>max(bd,coef*N*sq)
 if i==0:
  assert all((1+F(t*t,2000))**2/t<=F(83,1000) for t in [15,32])
  W=F(717,1000)
  br=al*(1-F(1,6000))-F(3,2)*W-F(161,10000)-F(1,30)
  assert bmin/ahi**2>=F(1,8)
 else:
  h=hs[i];r=rs[i]; assert r*r*N>=1
  E=4*(1+Z)*(Z+4*Z*Z/(1-4*Z*Z))
  vr=2*f+4*Z/(1-2*Z*Z)+(E+2*Z)/N
  W=vr+(h+r)**2
  br=al*(1-F(1,10000))-F(3,2)*W-h*r-F(1,10000*N)-F(1,2*N)
  assert bmin/ahi**2 >= (F(1,8) if i==1 else F(1,36))
 assert br>=bmin
 print(name,'bracket/N >=',float(br),'margin coefficient',float(bmin/ahi**2))
```

Actual output (all assertions passed):

```
score/eligible envelope tests 10650
A bracket/N >= 0.25273497986899823 margin coefficient 0.12574820180071425
B bracket/N >= 0.4715563097249503 margin coefficient 0.1384083044982699
C bracket/N >= 0.3700015171659855 margin coefficient 0.08333333333333333
D bracket/N >= 0.5582179165339604 margin coefficient 0.125
E bracket/N >= 0.10843820074484767 margin coefficient 0.028293345405160705
```

Finally T<=A^2. The bracket and beta estimates give
Delta h_k>=M/(16N) in A/B, >=M/(72N) in C-E. Also
h_k<=2M since p<=1/9 and beta<=M/(16N) or M/(72N).
As Delta h_k>0, h_k>0 and the average of its two nonnegative
neighbors is h_k-Delta h_k/2. AM-GM therefore gives
1-h_(k-1) h_(k+1)/h_k^2 >= Delta h_k/(2h_k),
proving the claimed bound. The common tilt factors cancel.

## Remaining proof obligations

- Formalize the prefix recursion/path decomposition, survival ratio,
  binomial mode loss and all conditional moment calculations.
  The new Lean file only attempts the interior score and real signed
  envelope. It does not prove the source bound or cover boundary
  indices of the binomial score yet.
- The direct proof avoids an interval/Fourier certificate for small z
  but not the remainder of #158/#160/#162. At m>=8192 the saddle
  family can be connected to the existing candidate outer/edge
  ranges; no new global coverage claim is made here.
- Verify actual source inequalities and the complete finite bridge
  in Lean before claiming any terminal theorem. Local execution is
  unavailable (no lean, lake or gh; direct git DNS blocked).
  A GitHub connector was used for the branch/board/PR.
  No protected files, terminal statements, or axioms are changed.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
