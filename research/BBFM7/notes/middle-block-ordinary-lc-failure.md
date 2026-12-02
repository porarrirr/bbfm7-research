# Ordinary mixed-LC failure in the unbounded cubic middle

Root #1; base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Status: exact integer witnesses and an all-index mathematical obstruction
to a blockwise closure strategy. **Not a counterexample to BBFM7 and
not a terminal proof.** The Lean module is a candidate, not locally
kernel-checked. No protected source is changed.

## 1. Obstruction (infinitely many genuine middle indices)

Use the literal unrolling in `BBFM/Binary/Blocks.lean`:
```
F_j = sourceBlock(m,j)
    = tailFactor(m,j) (1+X)^(2j) numB(j)(X^2).
numB(2m) = sum_{j=0}^m F_j.
```
For every integer k>=64 put m=512(k+1)^2 and take A=F_(m/2), B=F_m.
Then, at k, **both A and B are strictly log-concave, but their ordinary
mixed LC defect is strictly negative**. Even their positive rescaling
with equal middle coefficients is not log-concave at k:
```
A_k^2 > A_(k-1) A_(k+1),   B_k^2 > B_(k-1) B_(k+1),
2 A_k B_k < A_(k-1) B_(k+1) + B_(k-1) A_(k+1).
G = B_k A + A_k B,
G_k^2 < G_(k-1) G_(k+1).
```
This rules out the ordinary mixed-LC analogue of the already-failed
pairwise mixed-PC route (#38), and also any argument which puts all
upper blocks in a convex cone of LC polynomials. Unlike a fixed-index
edge failure, these are infinitely many indices strictly within the
unresolved region of #104:
```
2m < 16(k+2)^3,   k+2^floor(log2 m) < center(2m),   k+1 < center(2m).
```
Indeed 64(k+1)^2 <= k(k+1)^2 < (k+2)^3, and m is even so
center(2m)=m+2 center(m)>=2m. The last two inequalities follow from
k+1<m and 2^floor(log2 m)<=m.

## 2. Proof of the unbounded obstruction (ordinary mathematics)

Let j>=m/2, j<=m, N=2j, and write the exact block as
F_j=(1+X)^N H_j(X^2). By the verified jump geometric formula,
```
H_j(Y) = numB(j)(Y) * product_{i=j}^{m-1} U_(jumpLength i)(Y),
U_L(Y)=1+Y+...+Y^(L-1).
```
Put h_l=[Y^l]H_j and h_0=b(j)>0. We have the unconditional coefficient
majorant 0<=h_l<=h_0(2m)^l. To see this, expand numB(j) by its source
partitions. Each summand is a product of at most
sum_{a>=0} floor(j/2^a)<=2j elementary binomial factors
1+Y^(2^a). Including the m-j uniform factors, there are at most
m+j<=2m factors, each with coefficients 0 or 1 and constant 1.
The coefficient at l is bounded by the number of weak compositions
of l into those factors, at most (2m)^l (each composition is the
histogram of at least one length-l word). There are b(j) partitions.

For 0<=r<=k+1 put q_r=2m r^2/(N-r+1)^2. Then
```
h_0 C(N,r) <= F_j[r] <= h_0 C(N,r)/(1-q_r).
```
This is the exact binomial coefficient formula for F_j[r], followed
by C(N,r-2l)/C(N,r) <= (r/(N-r+1))^(2l) and the geometric series.
Under m>=512(k+1)^2, N>=m and k+1<=m/2, q_r<=1/64.
In particular all three coefficients are positive.

**Individual LC, without assuming smaller-source PC.** For k>=1
give l in [0,floor(k/2)] weight
p_l=h_l C(N,k-2l)/F_j[k]. These weights sum to one and p_l<=q_k^l.
Define
```
a_l=(k-2l)/(N-k+2l+1),
b_l=(N-k+2l)/(k+1-2l).
```
The adjacent ratios are F_j[k-1]/F_j[k]=sum p_l a_l<=a_0
and F_j[k+1]/F_j[k]=sum p_l b_l + eta, where eta is zero
unless k is odd, in which case eta=h_((k+1)/2)/F_j[k].
Because k<=N/2,
```
b_l/b_0-1 = 2l(N+1)/((N-k)(k+1-2l))
          <= 6l(2l+1)/(k+1).
```
Here (N+1)/(N-k)<=3 and (k+1)/(k+1-2l)<=2l+1.
For l>=1, l(2l+1)<=3*4^(l-1), so the geometric sum gives
sum_{l>=1} l(2l+1)q_k^l <= 3q_k/(1-4q_k)<=1/20.
In the odd case,
eta/b_0 <= h_((k+1)/2)/(h_0 C(N,k+1))
          <= q_(k+1)^((k+1)/2) <= 1/(32(k+1)).
The last inequality uses 2s/64^s<=2/64 for positive integer s.
Consequently
```
F_j[k+1]/F_j[k] <= b_0*(1+(3/10+1/32)/(k+1))
                 < b_0*(1+1/(2(k+1))).
F_j[k-1] F_j[k+1] / F_j[k]^2
 < k/(k+1)*(1+1/(2(k+1))) < 1-1/(2(k+1)).
```
This proves the individual strict LC claim for every upper block
in this quadratic regime, with an explicit relative margin.

**Mixed failure.** For A and B the two binomial mask degrees are
m and 2m. Let L=h_0(A) h_0(B) C(m,k) C(2m,k)>0. The center
product is at most (64/63)^2 L. The lower bound on the cross
product from the unshifted binomial terms is
```
(A[k-1]B[k+1]+B[k-1]A[k+1])/L
 >= k/(k+1) * ((2m-k)/(m-k+1)+(m-k)/(2m-k+1))
 >= (64/65)*(12/5) > 2*(64/63)^2.
```
The two terms in parentheses are at least 2 and 2/5 since
k>=64 and m>=5k+2. This proves the strict mixed failure.

For the rescaled polynomial, put u_A=A[k-1]/A[k], v_A=A[k+1]/A[k]
and similarly for B. The same leading-term estimate gives
```
(u_A+u_B)(v_A+v_B)
 >= (63/64)^2 * k/(k+1) *
    ((m-k)/(m-k+1)+(2m-k)/(2m-k+1)
    +(2m-k)/(m-k+1)+(m-k)/(2m-k+1))
 >= (63/64)^2 * (64/65) * (2*(63/64)+12/5) > 4.
```
For the first two terms, m-k>=63 and 2m-k>=63.
G_k=2 A_k B_k, and G_(k-1)G_(k+1)/(A_k B_k)^2 is the
left-hand side. Hence G fails LC. This is not the actual sum
numB(2m); its block weights are fixed by the source, not adjustable.

## 3. Exact smaller witnesses at literal source n=100

At m=50,j=25,k=5:
```
A=(26645122,282076340,2524774806)
B=(3232483744,64131088720,1058698267758)
A defect = 12294128859399268
B defect = 690571600083816912448
mixed defect = -190712450550560540
full numB(100) defect = 22190877898360517467356
```
At the same m,j and k=16:
```
A=(9826366909699840,37958033810205270,139826682497626060)
B=(521121350562164918400,3222806380278785047228,18783515432926928464880)
A defect = 66824044748907914781212373942500
B defect = 597990034053496024199519930216015724691984
equalized mixture defect =
-7443167726272117986695593480095972424866046291110831939425309251476371200
full numB(100) defect = 5423635765549171678992661510354834317361920
```
These are integer results, not floating-point approximations. Both
positions are in the literal remaining cubic middle: center(100)=276,
2^floor(log2 50)=32, and 100<16(k+2)^3. The candidate theorem
`Swarm.BBFM7.MiddleBlockMixedLC.ordinary_mixed_lc_counterexample`
formalizes the first witness using protected numB(24) and numB(50)
coefficient certificates and the exact jump recurrence. Its Lean
compilation and kernel/axiom audit are pending.

## 4. Reproducer and scope

The following script was executed with Python integer arithmetic.
It constructs exact truncated source and block polynomials; all
factors have nonnegative exponents, so truncation does not alter
the reported coefficients. The carry counts in block() follow by
counting multiples of powers of two in (j,m].
```python
from math import comb
K=48
def conv(a,b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(K+1)]
def lift(a):
    return [a[k//2] if k%2==0 else 0 for k in range(K+1)]
def binom(n):
    return [comb(n,k) if k<=n else 0 for k in range(K+1)]
def center(n):
    return 0 if n<2 else n//2+2*center(n//2)
def block(P,m,j):
    a=conv(binom(2*j),lift(P[j//2]))
    d=2
    while d<=K:
        c=m//(d//2)-j//(d//2)
        a=conv(a,[comb(c,k//d) if k%d==0 and k//d<=c else 0
                  for k in range(K+1)])
        d*=2
    return a
P=[[1]+[0]*K]; count=0
for m in range(1,1201):
    L=2*(m&-m)
    a=[sum(P[-1][k-2*t] for t in range(min(L-1,k//2)+1))
       for k in range(K+1)]
    b=conv(binom(2*m),lift(P[m//2]))
    P.append([x+y for x,y in zip(a,b)])
    if m<50 or m%2: continue
    A,B=block(P,m,m//2),block(P,m,m)
    for k in range(2,K):
        if not (2*m<16*(k+2)**3 and
                k+(1<<(m.bit_length()-1))<center(2*m)): continue
        a,b,c=A[k-1:k+2]; x,y,z=B[k-1:k+2]
        if b*b>=a*c and y*y>=x*z and 2*b*y<a*z+x*c:
            count+=1
        if m==50 and k in (5,16):
            print(k,(a,b,c),(x,y,z),b*b-a*c,y*y-x*z,
                  2*b*y-a*z-x*c,(2*b*y)**2-(a*y+b*x)*(c*y+b*z),
                  P[m][k]**2-P[m][k-1]*P[m][k+1])
print(count)
assert count==24768
```

## 5. Research implication

The individual LC margin is not sufficient to take a nonnegative sum.
In particular, even eliminating all pairwise mixed-PC demands and
asking merely for ordinary mixed LC fails unboundedly in the cubic
middle. A successful aggregate proof must use the literal coefficient
weights. For the exhibited far-separated blocks A and B, the binomial
bound gives A[k]/B[k]<=(64/63)*2^(-k), since b(m/2)<=b(m)
and C(m,k)/C(2m,k)<=2^(-k). Thus those negative cross terms have
very small actual mass, explaining why they do not refute the
source. This suggests using a quantitative weighted covariance of
block ratios, with the coefficient weights themselves, rather than
pairwise cross-sign requirements. The all-index bound on that
weighted covariance is not proved here. In particular neither the
reverse-variation nor the remaining mixed-slope obligation of #105
has been discharged.

Local Lean/lake/gh executables and direct git transport are unavailable.
The board and branch operations use the GitHub connector. The mandated
next verification command is
`python3 scripts/check_research.py --base origin/main`; do not merge
without successful Research verification and review. Keep root #1 open.
