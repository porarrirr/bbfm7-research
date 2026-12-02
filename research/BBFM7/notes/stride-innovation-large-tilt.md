# Direct core curvature at large tilt: conditional stride innovations

Refs #1, #86, #105, #126, #139, #141–#143. This is a mathematical proof
candidate, with executed rational scalar certificates and an unverified
Lean module for the elementary algebra; not a Lean-certified source
theorem or a terminal proof. Base: 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Dependencies at paper level: the positive dyadic path expansion in #105/#126
and the positive-core identity in #86. The Gaussian product comparison is
proved below, following the real-integral strategy of #139/#143.

## Proposed result

Let F be the literal P_m, C_m, or (1+X)C_m, where
P_m=numB(2m), P_m=T_(2m)+(1+X)^2 C_m. Put z=exp(-lambda),
lambda>1, N=m*z, and let mu,V be the mean and variance of the
full unmerged reference path. At an integral reference saddle k=mu,
for 4096<=N<=65536, the candidate establishes F[k]>0 and

    1-F[k-1]*F[k+1]/F[k]^2 >= 1/(16 V) >= 1/(16 m^2).

The new point is a summation-by-parts of the literal mean/variance defect:
a centered conditional excess has orthogonal innovations, rather than
requiring a large marginal lag bound at each stride. This pays the
large-tilt region at one sixteenth of the N cutoff in #143. It does not
change the small-tilt shoulder cutoff; no smaller-row LC/PC, mixed-slope
or reverse-variation hypothesis is used.

## 1. Literal path law and innovations

Use dyadic strides w_i=2^i, m_i=floor(m/w_i), 0<=i<=d=floor(log2 m).
A path has 0<=j_i<=m_i and j_(i+1)<=floor(j_i/2), lag l_i=m_i-j_i,
and factors (1+X^w_i)^(2j_i)(1+X^(2w_i))^l_i. The path with j_0=0 is
the all-ones term T. For q=1,2 restrict to j_0>=1 and remove q unit
factors. The three families q=0,1,2 are exactly P_m,(1+X)C_m,C_m.
At positive z the tilted path probabilities are proportional to the
product of r_i^l_i, where p_i=z^w_i/(1+z^w_i),
Q_i=p_i(1-p_i), r_i=1-2Q_i. Removing q factors is a common
normalizing multiplier on the restricted family.

Given earlier lags, the minimum admissible lag L_i is
m_i-floor((m_(i-1)-l_(i-1))/2) for i>=1, and L_0=0.
Set e_i=l_i-L_i. The suffix completion weight is nonincreasing in l_i
(by nested feasible sets), so shifting the conditional tail by s gives
Pr(e_i>=s | past)<=r_i^s, including the truncated j_0>=1 law.
Thus with Y_i=p_i e_i,

    E[Y_i|past]<=1/2,
    E[Y_i^2|past]<=3/4.

Indeed a geometric variable with tail r^s has moments r/(1-r),
r(1+r)/(1-r)^2. Substitute r=1-2p(1-p); the inequalities follow by
p<=1/2, 4(1-p)^2*3/4-r(1+r)>=0, or factor the latter as
(1-2p)*(1+2p-3p^2+2p^3). Also r_i<=exp(-p_i) implies
E exp(aY_i)|past <=1/(1-a) for 0<=a<1, by integrating the tail.

Let h_i=w_i*l_i, with h_(-1)=h_(d+1)=0. Then for i<=d

    h_i-h_(i-1) = w_i e_i + epsilon_i, |epsilon_i|<=w_i/2

(and epsilon_0=0), since 2L_i-l_(i-1) is -1,0,or 1. All h_i are
in [0,m], so |h_i-h_(i-1)|<=m also for the final boundary.
Replacing 2l_i Bernoulli bits at stride w_i by l_i at stride 2w_i
and deleting q unit factors gives the EXACT summation-by-parts formulas

    delta=mu-mu_path=2 sum_(i=0..d+1) (h_i-h_(i-1))*p_i + q*p_0,
    V-V_path=2 sum_(i=0..d+1) (h_i-h_(i-1))*w_i*Q_i + q*Q_0.

In particular the tail boundary must not be dropped. Since
E(Y_i-E[Y_i|past] | past)=0, these centered innovations are pairwise
orthogonal in L2, and each variance is <=3/4. For any initial set of
strides J this yields

    ||2 sum_J w_i Y_i||_2 <= sum_J w_i + sqrt(3 sum_J w_i^2).
    E |2 (h_i-h_(i-1))*w_i*Q_i| <= w_i^2
       (i<=d),

where the second inequality follows from
2p_i(1-p_i)*(E e_i+1/2)<=(1-p_i)(1+p_i)<=1.
This is the new moment estimate: it uses the innovations, not the
uncentered lag itself. In particular it remains valid with arbitrarily
many dyadic levels.

For W=8, J={1,2,4,8}, sum=15, sum of squares=85.
All these strides exist since m>=4096/z. Write z<=3/8 (lambda>1).
For any dyadic tail starting w, the sums of z^w_i and w_i z^w_i
are bounded by z^w/(1-z^w) and w*z^w/(1-2z^w), respectively.
For N<=65536, the mean tail from w=16 costs <=
2*65536*(3/8)^15/(1-(3/8)^16)<1/16, and the variance tail costs
<=32*65536*(3/8)^15/(1-2*(3/8)^16)<1.
The rounding mean charge sum_(w<=8) w z^w<1, deletion <=6/11,
and variance deletion <=1/2. Hence

    ||delta||_2 <=33, E|V-V_path|<=87.                  (A)

For z<=1/4 and N<=8192 take W=4: mean tail <101/100,
variance tail <81/10, low-stride sums 7 and 21, deletion mean<=2/5.
These yield instead

    ||delta||_2<=17, E|V-V_path|<=30.                   (B)

For the retained variance event also use the marginal exponential
moment. Since p_i<=p_(i-1), p_i l_i<=p_(i-1)l_(i-1)/2+1/4+Y_i.
Iterating and conditioning from the largest index down gives

    E exp(3 p_i l_i/4)
       <= exp(3/8) product_(r>=0)(1-(3/4)2^-r)^-1
       <=4 exp(63/40)<20.

For r>=1 use -log(1-u)<=8u/5 when u<=3/8. The last strict inequality
follows e<11/4 and (11/4)^63<5^40.

## 2. Reference moments, retained reserve, deterministic tails

The reference V=sum_i 2m_i w_i^2 Q_i. It satisfies
3N/2<=V<=5N and V<=m^2. For the lower bound if z<=1/8 use
2N/(1+z)^2>=128N/81. Otherwise use the unit stride lower bound
128N/121 and the second stride lower bound
(15/4)N z/(1+z^2)^2, which is increasing up to 3/8.
At z=1/8 their sum exceeds 3N/2. For 1/4<z<=3/8 one can improve
to 2N<=V<=4N: add the fourth stride lower bound
(15/2)N z^3/(1+z^4)^2 and evaluate these increasing terms at z=1/4.
Their sum plus 128N/121 exceeds 2N. Here floor factors lose at most
1/16 because m>=4096/z. For the upper bounds use
V/N<=2/(1+z)^2+4z+8z^3/(1-2z^4) (<=5 throughout and <=4 for z>1/4).
V<=m^2 follows Q<=1/4 and sum w_i<=2m.

Define B_r(path)=sum over actual bits p_i*w_i^r. The bit count at each
stride, including the final double stride, is <=4m/w_i, so B_3<=14N,
B_4<=36N by geometric dyadic tails, and for z<=1/4 B_3<=10N,
B_4<=17N. Explicitly the bound divided by N is at most
4*(1+2^(r-1)*z+4^(r-1)*z^3+8^(r-1)*z^7/(1-2^(r-1)*z^8)).

Use three regimes:
I: z>1/4, 4096<=N<=65536;
II: z<=1/4, 4096<=N<=8192;
III: z<=1/4, 8192<=N<=65536.
Retain reference strides w<=4 for I, w<=2 for II/III.
Let V0 be their variance, S=sum w^2 (21 or 5),
R=2 sum w^2 p_i l_i. The discarded variance is <=
2m sum_(w>cut) w z^w. Thus V0>=15V/16 for I (tail <=
16N z^7/(1-2z^8)), V0>=10V/11 for II/III (tail <=
8N z^3/(1-2z^4)). By convexity of exp and the exponential moment,

    Pr(R>c V)<=20 exp(-3cV/(8S)).

Take c=1/8 for I and 1/16 for II/III. Their bad probabilities are
<=20 exp(-N/224) in I and <=20 exp(-9N/1280) in II/III
(and <=20 exp(-N/448) in III).
On good paths even after deletion of q units and omission of any
two further bits, retained variance >= V0-R-q/4-2*cut^2/4,
at least 4V/5 in I and 5V/6 in II/III. At |theta|<=1/cut,
retained Bernoulli moduli obey
|phi_bit|<=exp(-2Q sin^2(w theta/2))<=exp(-(9/20)Q w^2 theta^2)
since sin(t/2)>=23t/48 for |t|<=1 in absolute value.
The same bound holds for the real part or the matching Gaussian factor.
Thus after omitting two bits, products still have damping
exp(-9s^2/25) in I, exp(-3s^2/8) in II/III, s=theta sqrt(V).

On ALL paths with l_0<=m/2 at least 15m/16 unit bits survive, and
Q_0>=z/2. Since |sin(theta/2)|>=|theta|/pi on [-pi,pi],
the product is bounded by exp(-s^2/48) for I (V<=4N), and
exp(-s^2/64) for II/III (V<=5N), using pi^2<10.
The conditional excess tail at i=0 gives
Pr(l_0>m/2)<=exp(-N/4).
These two estimates bound the high Fourier integral and also the
bad-event contribution to the low integral without a naked bad
probability times the entire integral range.

## 3. Real Fourier error

For a centered bit with variance v and stride w,
|Im phi|<=p w^3 |theta|^3/6 and
|Re phi-exp(-v theta^2/2)|<=p w^4 theta^4/6.
This is the third-order sine and fourth-order cosine remainder
plus the quadratic Gaussian remainder. For a product of bit factors,
telescope replacing complex factors by their real parts: each real
error contains one imaginary part of a product of other factors,
which telescopes again. It is therefore bounded by the sum of
unordered products of imaginary-bit bounds with at most two factors
omitted. The imaginary error is bounded by the one-factor sum.
Replace real parts by matching Gaussian factors via one-factor
telescoping. Finally the conditional centering offset delta costs
delta^2 theta^2/2 for its cosine and |delta theta| times the imaginary
error for its sine; replacing V_path by V costs
|V_path-V| theta^2/2 times exp(-min(V_path,V)*theta^2/2).
On good paths all these terms retain the damping derived in section 2.

Consequently the averaged real error from the Gaussian, on the low
range and the good event, is bounded by exp(-a s^2)/N times:

    I   294 s^2 + 21 s^4 + (7/20) s^6,   a=9/25
    II  107 s^2 + 16 s^4 + (1/2) s^6,    a=3/8
    III 392 s^2 + 39 s^4 + s^6,          a=3/8.

For clarity these constants come from
(||delta||_2^2+E|V_path-V|)/(2V),
B_4/(6V^2)+||delta||_2 B_3/(6V^2), and
B_3^2/(72 V^3). In I use (A) and V>=2N:
B_3/(6 V^(3/2)) <=5/(6 sqrt N), cross term <=39/(2N).
In II use (B), V>=3N/2:
B_3/(6 V^(3/2))<=1/sqrt N, cross term<=14/N.
In III use (A), V>=3N/2:
B_3/(6 V^(3/2))<=4/(3 sqrt N), cross term<=36/N.
All averaging can be over the unrestricted path law for these
nonnegative moments, even though damping is on the good event.

On the bad event use 2 times its probability times the all-path
unit-good damping and additionally exp(-N/4) for the unit-bad
event. The comparison Gaussian is bounded by the same damping.

## 4. Executed exact integral payments

Use the half-line Gaussian integral g=sqrt(pi/2)>6/5.
Let b be the actual centered inversion integral and d be its
second difference integral with multiplier 2V(1-cos(s/sqrt V)).
That multiplier lies in [0,s^2], and differs from s^2 by
<=s^4/(12V). The Gaussian multiplier error is <=8/N.
Since k=mu is integral, inversion gives b/(pi sqrt V) as the
tilted point probability and d/(pi V^(3/2)) as the tilted additive
second difference. The tails are bounded as follows:
I starts above s=22 (sqrt(2N)/4>=22), hence
exp(-s^2/48)<=exp(-10-(11/12)(s-22)).
II starts above s=39 (sqrt(3N/2)/2>=39), hence
exp(-s^2/64)<=exp(-23-(39/32)(s-39)).
III can conservatively start above s=27 (sqrt(3N/2)/4>=27),
giving exp(-s^2/64)<=exp(-11-(27/32)(s-27)).
All Gaussian comparison tails use exp(-100) times the moments of
exp(-s^2/4). The whole finite actual integral is over s<=pi sqrt V
<=8 sqrt N<=2048, so the unit-bad term costs at most
exp(-100)*2048^(r+1) for r=0,2.

The following exact rational calculation was executed with Python 3
(only the displayed decimals are approximate). I_a(r) is the upper
bound on the even Gaussian moment, recursively I_a(r+2)=(r+1)I_a(r)/(2a).
The tail integrals use the binomial expansion and factorial integrals
of an exponential on [0,infinity).

```python
from fractions import Fraction as F
from math import comb, factorial
z=F(3,8)
assert F(128,121)+F(15,4)*F(1,8)/(1+F(1,8)**2)**2>F(3,2)
assert F(128,121)+F(15,4)*F(1,4)/(1+F(1,4)**2)**2+F(15,2)*F(1,4)**3/(1+F(1,4)**4)**2>2
assert F(32,25)+4*z+8*z**3/(1-2*z**4)<4
assert F(11,4)**63 < 5**40
assert 2*65536*z**15/(1-z**16)<F(1,16)
assert 32*65536*z**15/(1-2*z**16)<1
assert 15+16+1+F(6,11)+F(1,16)<33
assert 8*F(1,4)**3/(1-2*F(1,4)**4)<F(3,22)
assert 16*z**7/(1-2*z**8)<F(3,32)
assert (F(15,16)-F(1,8))*8192-F(17,2)>=F(4,5)*8192
assert (F(10,11)-F(1,16))*6144-F(5,2)>=F(5,6)*6144
assert F(14,6)**2<=F(5,6)**2*2**3
assert 33**2*F(1,2)*F(5,6)**2<=F(39,2)**2
assert F(14,6)**2<=F(4,3)**2*F(3,2)**3
assert 33**2*F(2,3)*F(4,3)**2<=36**2
u=F(1,4)
assert 2*8192*u**7/(1-u**8)<F(101,100)
assert 16*8192*u**7/(1-2*u**8)<F(81,10)
assert 7+8+sum(w*u**w for w in (1,2,4))+F(2,5)+F(101,100)<17
assert 21+F(81,10)+F(1,2)<30
assert F(10,6)**2<=F(3,2)**3 and 17**2*F(2,3)<14**2
for x,b3,b4 in [(z,14,36),(u,10,17)]:
    for r,bound in [(3,b3),(4,b4)]:
        j=r-1
        assert 4*(1+2**j*x+4**j*x**3+8**j*x**7/(1-2**j*x**8))<bound
for name,N,a,I0,c2,c4,c6,eb,db,st,et,rate in [
    ("I",4096,F(9,25),F(3,2),294,21,F(7,20),18,(7,192),22,10,F(11,12)),
    ("II",4096,F(3,8),F(29,20),107,16,F(1,2),28,(8,256),39,23,F(39,32)),
    ("III",8192,F(3,8),F(29,20),392,39,1,18,(8,256),27,11,F(27,32))
]:
    def I(r):
        ans=I0
        for i in range(1,r,2): ans*=F(i)/(2*a)
        return ans
    for r in (0,2):
        good=(c2*I(r+2)+c4*I(r+4)+c6*I(r+6))/N
        bad=40*F(10,27)**eb*db[r//2]
        high=F(10,27)**et*sum(F(comb(r,j)*st**(r-j)*factorial(j))/rate**(j+1) for j in range(r+1))
        rare=F(10,27)**100*2048**(r+1)
        gauss=F(10,27)**100*(2 if r==0 else 4)
        grid=F(8,N) if r==2 else 0
        total=good+bad+high+rare+gauss+grid
        print(name,r,float(total))
        assert total < (F(1,5) if r==0 else F(41,40))
```

The respective bounds on |b-g| and |d-g| are:
I <0.199250, <1.012607; II <0.087007, <0.464099;
III <0.135650, <0.692353. All three give b>0 and d>=b/8,
since g>=6/5 and the errors are <1/5 and <41/40.
Thus the normalized additive second difference t>=1/(8V).
The neighboring tilted probabilities are nonnegative, hence t<=2.
Writing their ratios to the positive central probability as a,b_,
a+b_=2-t, their product <=(1-t/2)^2. The normalized Turan
margin is at least t-t^2/4>=t/2>=1/(16V). Positive exponential
tilting cancels from the normalized Turan ratio.

## 5. Coverage and unresolved issues

If #143's paper-level N>=65536 bound is accepted, the large-tilt
side now extends to N=4096, not just N=65536. At the endpoint
z=4096/m, mu<=2m sum_i z^w_i<=2*4096/(1-z); for sufficiently
large m this is <=8193 (for example m>=2*4096^2+4096).
Reference mean is continuous and strictly decreasing in lambda
(its derivative is -V), so every integer between endpoint reference
means is covered, when the other tilt ranges' hypotheses hold.
This substantially lowers the fixed-index bridge threshold in the
paper-level strategy, without any finite search over m. In particular
using the cubic edge candidate of #139 one may take K=8193 instead of
4*65536 for its edge/bulk overlap. This is not a proof of the finite
rows below that cubic cutoff. #141/#142 still leave the nontrivial
shoulder between the inner 4m and outer 13m central distances.
Those analytic statements and all the new probability and inversion
estimates need Lean formalization and audit. No terminal theorem is
claimed and no issue is closed.

The Lean file BBFM7StrideInnovation contains only scalar algebra
candidates, not the main analytical theorem. No Lean/lake/elan/gh was
available locally and direct git clone failed DNS. Branch, commits
and board use the GitHub connector, and
python3 scripts/check_research.py --base origin/main
must be run by a Lean-capable environment. Protected sources are
unchanged. Do not interpret successful scalar CI as proving the
source-level curvature result.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
