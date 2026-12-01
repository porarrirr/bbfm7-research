# Growing PC band of the exact first residual by mass absorption

Root #1; related task #76 (reverse-variation route). This is a different
route, independent of that conjectural variation inequality. It uses the
verified even-binomial central curvature lemma from PR #81 (head
626f2e9ece2d8a37496edfb854578491e6825fb1). The new Lean modules are
**unverified candidates**: this environment has no Lean/lake/gh and its
git connection fails DNS. The proof below records the mathematical
argument separately, not a claim of a successful Lean check.

## 1. Exact normalized mass

Write P_m = numB(2m), R_m = residual(2m), c_m = center(2m),
A_m = P_m(-1), M_m = P_m(1). Put L_i = jumpLength(i), J_i = jump(i).
The proved source recurrence is

    P_m = J_(m-1) P_(m-1) + (1+X)^(2m) P_floor(m/2)(X^2).

A_m > 0, A_m <= 2^(2m), and A_(m+1)=L_m A_m. The exact identities
L_(2h)=2 and L_(2h+1)=2 L_h follow from jump_even_index and
jump_odd_index by evaluation at one. Induction on h gives

    A_(2h) = 2^(2h) A_h,
    A_(2h+1) = 2^(2h+1) A_h.

In particular A_m=2^m A_floor(m/2). Dividing the mass recurrence
M_m=L_(m-1)M_(m-1)+2^(2m)M_floor(m/2) by A_m yields the exact
normalized recurrence

    W_0 = 1,
    W_m = W_(m-1) + 2^m W_floor(m/2),  W_m=M_m/A_m.

Thus W_m is an integer. Strong induction gives W_m <= 5^m: for m>=1,
2^m * 5^floor(m/2) <= 4*5^(m-1). For m=2h, h>=1, this is
20^h <= 20*25^(h-1); for m=2h+1 it is 2*20^h <= 4*25^h.
This is an exponential mass bound for the exact source, not a
surrogate coefficient recurrence.

By prefix_total_mass_ratio, for E=prefixNumerator(m,j), j<=m,

    E(1) = A_m W_j <= A_m*5^j.

## 2. Split the corrected residual

For i>=1 set

    G_(m,i) = tailFactor(m,i) (1+X)^(2i-1) numB(i)(X^2).

Then (1+X)G_(m,i)=sourceBlock(m,i). Set j=floor(m/2),
U=sum_(j<i<=m)G_(m,i), V=R_m-U. By the exact residual identity
and unrolled source recurrence,

    (1+X)V = E - (-1)^c_m A_m X^c_m.

For 0<=k<c_m, V_k+V_(k-1)=E_k, with V_(-1)=0. The prefix has
nonnegative coefficients. Induction therefore gives

    |V_k| <= sum_(a=0)^k E_a <= E(1) <= A_m 5^j.

For k=c_m-1-u with u>=1 and k>=1, all three coefficients lie
strictly below c_m. With curvature C(F,k)=2F_k-F_(k-1)-F_(k+1),

    C(V,k) >= -4 A_m 5^j.

No unimodality or PC of V is assumed.

## 3. Every high block helps

Assume m>=1024 and 64(u+1)^2<=m. For i>j, t=floor(m/8),
r=2i-1-(2t+1), d=c_m-1-t. Then r>=m-i+1. Pair each of the
m-i sparse jumps with one Bernoulli factor using

    (1+X)J_a = uniform(2L_a).

At least one Bernoulli factor remains to smooth numB(i)(X^2).
The existing shape closures give symmetric nonnegative unimodal
shape of Q=tailFactor(m,i)(1+X)^r numB(i)(X^2), of degree 2d.
The degree assertion follows from center_double and center_step;
it can also be proved by induction on m with variable r.

Exactly G_(m,i)=(1+X)^(2t+1)Q. Write
H=(1+X)^(2t)Q. Then

    C((1+X)H,k)=C(H,k)+C(H,k-1).

Both even-mask terms are nonnegative by PR #81:
the offsets from its even center d+t are u and u+1, and
2(2v-1)^2 <= 8(u+1)^2 <= t+1 for v=u,u+1.
Thus C(G_(m,i),k)>=0 for every upper block. This holds for
all dyadic jump lengths and does not depend on source PC.

## 4. The top block absorbs the prefix

Put t=m-2, d=2center(m)+1, K=3^(m-1), B=(1+X)^(2t+1),
Q=(1+X)^2 numB(m)(X^2). Q has symmetric nonnegative unimodal
shape of degree 2d. Duplicated coefficients give exactly

    Q_d-Q_(d-1) = numB(m)[center(m)] - numB(m)[center(m)-1].

The existing strong_even slope invariant, with odd/even reduction,
bounds this by 3^(2 floor(m/2))>=K. Hence Q-K X^d is still of
the same shape. Since G_(m,m)=B Q and d+t=c_m-1, the odd-mask
argument above now gives

    C(G_(m,m), k) >= K C(B,t-u).

Let r=t-u and b=choose(2t,r). By the adjacent binomial identities,

    ((t+1)^2-u^2) C((1+X)^(2t),t-u)
       = (2(t+1)-4u^2) b.

Here u<t and 4u^2<=t+1. Consequently
(t+1) C((1+X)^(2t),t-u)>=b. The extra curvature at t-u-1
is nonnegative by PR #81 (Q=1, offset u+1), so

    (t+1) C(B,t-u)>=b.

The middle binomial coefficient dominates the mean of its row:

    2^(2r) <= (2r+1) choose(2r,r) <= (2r+1) b.

Since t+1<=m and 2r+1<=2m, setting v=C(B,t-u) gives

    2^(2r) <= 2m^2 v.

We have exactly 2^(2m)=16*4^u*2^(2r). It remains to bound K.
The elementary inequality 5^floor(m/2) 2^floor(m/4)<=3^m
follows by reducing m modulo 4 and stepping by four (50<=81).
Let q=floor(m/8)>=128. Then 2u+q<=floor(m/4) and
2^q>=24576(q+1)^2>=384m^2. The first inequality follows
by induction starting at q=128 since 2(q+1)^2 >= (q+2)^2.
Therefore

    3^m >= 5^j 4^u 2^q >= 384m^2 4^u 5^j,
    K >= 128m^2 4^u 5^j.

Combining the displayed inequalities,

    K v >= 128m^2 4^u 5^j v
        >= 64*4^u*5^j*2^(2r)
         = 4*2^(2m)*5^j
        >= 4*A_m*5^j.

The top block pays the entire prefix error; all other upper blocks
have nonnegative curvature.

## 5. Consequence

The mathematical argument gives

    m >= 1024, 1 <= u, 64(u+1)^2 <= m
      => C(R_m,c_m-1-u) >= 0.

The known nonnegative symmetric unimodal shape gives a,b,c>=0,
a<=b<=c at these indices. For every p>=1,

    p(b^2-ac)-(b-a)(c-b)
       = p*b*(2b-a-c) + (p-1)*(b-a)*(c-b) >= 0.

Thus PC holds locally for every p>=1, in particular for the
parameter required by the DoublePC induction. The immediate central
plateau also follows from symmetry and unimodality. This argument
does not prove PC outside the indicated band, nor does it prove the
global mixed-slope proximity estimate. It does not close #76 or #1.

## 6. Exact finite checks

Independent Python integer arithmetic (no floats, no Lean shortcuts)
checked A_m=2^m A_floor(m/2) and M_m<=A_m 5^m for 1<=m<=4096;
all 14,471 pairs (m,u) with 1024<=m<=4096, u>=1,
64(u+1)^2<=m satisfy the claimed numerical absorption bound.
The smallest observed bit-length gap between K C(B,t-u) and
4*2^(2m)*5^j was 413, at (1024,1). These checks cover the scalar
budget, not every coefficient of the source or residual.

Reproduce with Python 3:

```python
from math import comb, isqrt
A=[1]; M=[1]; checks=0; smallest=None
for m in range(1,4097):
    L=2*(m&-m)
    A.append(L*A[-1])
    M.append(L*M[-1]+(1<<(2*m))*M[m//2])
    assert A[m]==(1<<m)*A[m//2]
    assert M[m]<=A[m]*5**m
    if m<1024: continue
    t=m-2
    k=t-1; C=comb(2*t+1,k)
    K=3**(m-1); target=4*(1<<(2*m))*5**(m//2)
    for u in range(1,isqrt(m//64)):
        assert k==t-u
        prev=C*k//(2*t+2-k)
        nxt=C*(2*t+1-k)//(k+1)
        curv=2*C-prev-nxt
        assert K*curv>=target
        assert 3**(m-1)>=128*m*m*4**u*5**(m//2)
        assert K*curv>=4*(A[m]//A[m//2])*M[m//2]
        checks+=1
        gap=(K*curv).bit_length()-target.bit_length()
        if smallest is None or gap<smallest[0]: smallest=(gap,m,u)
        C=prev;k-=1
print(checks, smallest)  # 14471 (413, 1024, 1)
```

## 7. Lean verification and remaining work

New candidate modules: BBFM7MassNormalization, BBFM7ResidualCentralBlocks,
BBFM7ResidualCentralAssembly, BBFM7ResidualCentralBudget,
BBFM7ResidualCentral. Endpoint: Swarm.BBFM7.ResidualCentral.residual_central_pc.
The stack is based on PR #81 to import its checked generic theorem,
rather than copy it or alter an existing protected module. The new code
has no local compile evidence; check the current PR head/base in CI,
repair diagnostics, and only then consider merging. Run
python3 scripts/check_research.py --base origin/main after integrating
the dependency and rebasing. Exact remaining goal: global residual PC
outside the growing central band and the all-index mixed-slope budget.
