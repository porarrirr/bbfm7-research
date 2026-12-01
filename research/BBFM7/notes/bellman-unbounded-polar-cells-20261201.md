# Full unbounded polar count replay from the signed Bellman square

Root #1, task #228, claim 7307705433. Stacked on #471 exact head
27899d804977d6bf69f6854e1a396b638a8a0271 (itself on verified #410).
No dependency on the failed #462 Lean factor modules; the scalar
formula is attributed to #462, with the two explicit changes below.

## Mathematical result: all physical counts, not sampled rows

Put z in (0,1/3], N=m*z>=49, m>=2048, and let the physical
cell be [l,Z]=[j/96,(j+1)/96]. Use exactly the root weight
q=1/(1-v(z)/16), v=z/(1+z)^2. The Bellman inequality of #471 is
for the literal source law, with no independent-lag premise.

Write w=2^i, x=z^w, and M_i=floor(m/w).
Scale each #471 step by w, denoting its U,V and parity budget
by u_i,v_i,b_i. With factor f=32/31 at w=1 and f=1 elsewhere,
the following simultaneous bounds are valid:

    s_i=w*f*(1+Z^w)
    t_i=2*s_i
    c_i=2*Z^(w-1)
    B_i=2*w*Z^(2*w)
    u_i <= min(s_i,N*c_i)+B_i
    v_i <= min(t_i,N*c_i)+2*B_i
    b_i <= B_i.

Indeed, A=carryCoeff <=2*p(x)<=2*x, and
2*p(x)=(1-rho(x))*(1+x). At descendants q=1; at the root

    (1-rho)/(1-rho*q)=(32/31)*(1-(1-rho)/32)<=32/31.

The geometric saturation terms are therefore <=f*(1+x)
and <=2*f*(1+x), respectively. The finite capacity term satisfies
w*A*M_i <= 2*m*x <= 2*N*Z^(w-1).
This proves the actual row cap, including the floor and parity
correction. No guessed depth or separate marginal law enters.

Unrolling #471 exactly gives, at S=1+C_actual,

    extra = sum_i u_i max(0,v_i+2 sum_(j>i) u_j-2*S)
    0<=C_actual<=sum_i b_i.

Here u_i,v_i,b_i are the scaled literal Bellman rows, not the upper
rows. The coefficient of the tail sum is exactly 2, since scaling
4*meanCap by w produces twice the child scaled row sum.

### Entire infinite-depth tail

Only strides 1,2,4,8,16,32 are evaluated in the certificate.
For any deeper stride w>=64 (even), put P=3^(-w/2), T=sqrt(N)>=7.
Then min(a,b)^2<=a*b, Z<=1/3, and w>=3 give

    min(s_i,N*c_i) <= 2*w*P*T
    min(t_i,N*c_i) <= 3*w*P*T
    B_i <= 2*w*P <= w*P*T.

For example s_i<=2w, c_i<=2*3^(1-w), so
s_i*N*c_i <= 12*w*P^2*T^2 <= 4*w^2*P^2*T^2.
The v_i comparison similarly uses 24*w<=9*w^2.
Thus u_i<=3*w*P*T, v_i<=5*w*P*T, b_i<=2*w*P.
The quantity w*3^(-w/2) contracts by at least 1/2 at doubling.
Consequently every finite depth, with no upper m or d, satisfies

    sum_tail u <= 6*64*3^(-32)*T < 10^-12*T
    sum_tail v <= 10*64*3^(-32)*T < 10^-12*T
    sum_tail b <= 4*64*3^(-32) < 10^-12.

The six head strides have u_i<=3*w, so sum_head u<=189<=40*T.
Since max(0,x+h)<=max(0,x)+h for h>=0, splitting the exact
Bellman score at stride 64 costs at most

    2*(sum_head u)*(sum_tail u)
      +(sum_tail u)*(sum_tail v+2*sum_tail u)
    <= (80*10^-12+3*10^-24)*N < 10^-9*N.

Use C=sum_head B_i+10^-12, so 1<=S<=1+C. Replacing S by 1
inside the adverse max is safe while paying (1+C)^2 outside.
Writing U_i,V_i for the six capped rows, the final bound is

    E[q^l0 (meanLoss-1)^2] <= (32/31)*N*H,
    H >= ((1+C)^2+sum_i U_i max(0,V_i+2 sum_(j>i) U_j-2))/N
             +10^-9.

### The unbounded count maximum, without breakpoint optimization

The numerator F(N) in the quotient above is nonnegative and
monotone for every N>=0. It is bounded by F_sat, computed by
replacing each min by its saturation value. Let n=max(49,2048*l).
For i=0,...,19 define L=n*(3/2)^i, U=3*L/2. For all real
N in [L,U], F(N)/N<=F(U)/L, not just at integer N.
For N>=n*(3/2)^20, F(N)/N<=F_sat/(n*(3/2)^20).
Take the maximum of these 21 explicit rational quantities,
then add 10^-9. This is exactly squaredBudget. The 32 rational
witnesses D_j are verified against that quantity, not accepted
as external assumptions.

The same weighted law pays the adverse signed first moment,
without any stop-loss or extra stochastic premise:
for a=D_j sqrt(N)>0,

    2*a*max(0,L) <= L^2+a^2,
    E W<=32/31, E[W L^2]<=(32/31)*a^2
    implies E[W max(0,L)]<=(32/31)*a.

Here W=q^l0 and L=meanLoss-1. Thus all three moment budgets
of #462 Section 7 are provided at the actual shift-one saddle.

## Scalar integration budget and exact replay

In the original #462 cell formula replace its old D by the
checked rational witness D_j. In addition use the elementary
sixth degree Taylor inequality

    exp(-x) <= 1/(sum_(k=0)^6 x^k/k!)   (x>=0).

It replaces all 32 directed exponential squarings, whose former
replay module had a failed CI run (exit 134). It is deliberately
a weaker exponential enclosure but the improved moment budget
leaves ample positive margin. All other #462 variance, cubic,
quartic, angular and Gaussian integral constants are retained.

Executed exact Fraction diagnostic: all 32 D witnesses pass;
all 32 margins exceed 1/5; minimum
130374580397483/625000000000000 = 0.2085993286359728 (cell 2).
The old #462 directed scalar minimum was
12598204239977/625000000000000 = 0.0201571267839632.
This is a comparison of scalar proof budgets, not two verified
source curvature theorems. No broader parameter region is claimed.

### Reproduction (Python 3, exact arithmetic)

```python
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache
Q=10**16; pad=F(1,10**12); M=2048; a=F(1,4)
ws=[1,2,4,8,16,32]
Dnum=[296,391,440,388,340,310,291,279,274,274,279,288,301,326,360,387,395,406,407,398,390,383,377,372,367,363,360,359,358,358,360,363]
def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sl(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
@lru_cache(None)
def ex(x):
 assert x>=0
 return hi(1/sum(x**j/factorial(j) for j in range(7)))
@lru_cache(None)
def I(d,r):
 assert d>0 and r%2==0
 s=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):s=hi(s*(j-1)/(2*d))
 return s
@lru_cache(None)
def TG(d,b):
 assert d>0 and b>0
 c=2*d*b
 return hi(ex(d*b*b)*(b*b/c+2*b/c**2+2/c**3))
def square_budget(Z,n):
 ts=[]
 for w in ws:
  fac=F(32,31) if w==1 else F(1)
  sat=w*fac*(1+Z**w)
  ts.append((sat,2*sat,2*Z**(w-1),2*w*Z**(2*w)))
 C=sum(t[3] for t in ts)+pad
 def num(N):
  U=[(min(s,N*c) if N is not None else s)+p for s,v,c,p in ts]
  V=[(min(v,N*c) if N is not None else v)+2*p for s,v,c,p in ts]
  return (1+C)**2+sum(u*max(0,v+2*sum(U[i+1:])-2) for i,(u,v) in enumerate(zip(U,V)))
 pts=[n*F(3,2)**j for j in range(21)]
 h=max([num(U)/L for L,U in zip(pts,pts[1:])]+[num(None)/pts[-1]])
 return h+F(1,10**9)
def cell(j):
 l=F(j,96);Z=F(j+1,96);n=max(F(49),M*l);D=F(Dnum[j],1000)
 assert 0<D and square_budget(Z,n)<=D**2
 rs=[]
 for w in ws:
  x,y=l**w,Z**w
  rs.append(dict(w=w,Vlo=lo(l**(w-1)/(1+y)**2),Vhi=hi(Z**(w-1)/(1+x)**2),Wlo=lo(l**(2*w-1)/(1+y*y)**2),Whi=hi(Z**(2*w-1)/(1+x*x)**2)))
 vl=lo(sum(2*r['w']*r['Vlo']*(1-F(r['w'],M)) for r in rs))
 vu=hi(sum(2*r['w']*r['Vhi'] for r in rs)+pad)
 J3=C4=pad
 for r in rs:
  w=r['w'];vu1=Z*r['Vhi'];vu2=Z*r['Whi']
  den1=1-vu1*min(4,(w*a)**2);den2=1-vu2*min(4,(2*w*a)**2)
  assert den1>0 and den2>0
  J3+=hi(w*w*max(2*r['Vhi']*(1-l**w)/(1+l**w)/den1,8*r['Whi']*(1-l**(2*w))/(1+l**(2*w))/den2))
  C4+=hi(w**3*2*r['Vhi']*vu1/(4*den1))
 S=hi(2/(2-a*a))
 G=2*rs[0]['Vlo']*(1-a*a/12)
 for r in rs[1:3]:
  w=r['w'];G+=w*(1-F(w,M))*min(2*r['Vlo']*(1-(w*a)**2/12),4*r['Wlo']*(1-(2*w*a)**2/12))
 d=lo(G/(2*vu));dh=lo(F(9,10)*(rs[0]['Vlo']-2/n)/vu)
 assert 0<vl<=vu<=5 and d>0 and dh>0
 c2=hi(S*D*D/(2*vl));c4=hi(S*D*J3/(6*sl(n)*vl**2));c6=hi(S*J3*J3/(72*n*vl**3))
 err=hi(c2*I(d,4)+c4*I(d,6)+c6*I(d,8))
 s0=a*sl(vl*n)
 tail=TG(dh,s0)+F(1,1000)
 ref=TG(F(1,2),s0)+I(F(1,2),4)/(12*vl*n)+2*C4*I(F(1,2),6)/(vl*vl*n)
 return lo(F(5,4)-err-tail-ref)
assert 10*64*F(1,3)**32<F(1,10**12)
assert 4*64*F(1,3)**32<F(1,10**12)
vals=[cell(j) for j in range(32)]
print('32 norm witnesses checked, positive margins:',sum(v>F(1,5) for v in vals))
print('minimum:',min(vals),float(min(vals)),'cell',vals.index(min(vals)))
assert min(vals)>F(1,5)
```

## Formalization and remaining boundary

New modules:
- BBFM7BellmanCountMesh: signed score append payment and sound
  geometric count mesh over arbitrary real N>=n.
- BBFM7BellmanSourceEnvelope: source row caps, exact Bellman
  unrolling, correction, all-depth tail and actual_cell_square.
- BBFM7BellmanPolarReplay: directed scalar evaluator with
  expUpper_sound, D witnesses and separate checkD/checkMargin.
- BBFM7BellmanPolarCells0..3: 64 closed kernel-decision attempts
  in independent blocks (32 D witnesses, 32 margins).
- BBFM7BellmanPolarMoments: actual_cell_three_moments, statement
  has only physical parameter assumptions.

These are Lean proof candidates, not yet compiled; the workspace
has no Lean/Lake/gh and direct GitHub DNS fails. Required
python3 scripts/check_research.py --base origin/main and axiom
audit could not run. #471 is an unverified dependency, and the
new scalar arithmetic is not a substitute for checking it.
Even after these candidates pass, #462's polar factor/source
proofs, deterministic interval transport, Gaussian integration,
high-arc bound and source LC endpoint need verified composition.
Do not close #228/#1 or claim the complete conjecture.
