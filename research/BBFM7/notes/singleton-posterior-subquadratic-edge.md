# Singleton-pair posterior transport and an unconditional subquadratic core edge

Root #1; related #86, #105, #157, #158. Main base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Mathematical proof candidate with exact integer/rational diagnostics; NOT a kernel-certified Lean theorem, NOT a terminal proof. No preceding-row LC/PC, mixed-slope, or reverse-variation assumption.

## Statement

Let C_m denote the literal positive core of #86, P_m=zeroBlock(2m)+(1+X)^2 C_m. Put M=m-1 and K=k+2. For all integers k>=128 and M^2>=64 K^3, the argument below proves

    C_m[k]>0,
    1-C_m[k-1] C_m[k+1]/C_m[k]^2 >= 1/(2(k+1)).

This is an elementary edge reaching k of order m^(2/3), instead of the order sqrt(m) of the quadratic edge in #157/#158. It does not extend the *already proposed* combined analytic coverage (the Fourier saddle candidates cover a larger region for large m); the gain is a new exact coefficient mechanism, without Fourier or saddle estimates. In particular it does not by itself reduce the current all-outer-prefix row threshold of #158, which needs only small k for edge overlap. The initial small-z saddle/cubic-edge attempt of this branch was superseded by concurrent #147--#158 and is not resubmitted.

## 1. Exact pair decomposition

Use the verified two-level identity sourceBlock_twoLevel and prefixNumerator_eq_blocks of #105 (head 3c5554930c84434e416e120d9f04f24dc0f4d6c6), with the positive-core decomposition of #86 (c9d267244ce395f56181035d28673ac7b6b034db). With h=floor(m/2), s=j-1 and

    Q_s(Y)=prefixNumerator(h,floor((s+1)/2))(Y),

the actual core is

    C_m(X)=sum_(s=0..M) (1+X)^(2s)(1+X^2)^(M-s) Q_s(X^2).

This is the positive block sum with j>=1 and two unit factors removed. Q_s has nonnegative coefficients, coefficientwise nondecreasing in s by the prefix sum of nonnegative source blocks. Write

    R_(s,u)(Y)=(1+Y)^(M-u) Q_s(Y),
    T_v=2^u sum_s choose(s,u) R_(s,u)[v], u=r-2v,

for fixed output index r, 0<=v<=floor(r/2). Expanding each paired unit factor as (1+X)^2=(1+X^2)+2X proves C_m[r]=sum_v T_v exactly. In its positive combinatorial law, u counts pairs selected at one of their two unit positions; v counts all contributions of paired or larger even degrees, in half-degree units.

We also retain the original slice expansion

    C_m[r]=sum_(s,l) h_(s,l) choose(2s,r-2l),
    h_(s,l)=[Y^l](1+Y)^(M-s) Q_s(Y).

These two posterior laws are marginals of the SAME positive law (expand the unit pairs by 0,1,2 selected positions, and choose the remaining even contribution l). In that joint law l<=v, since v=l plus the number of doubly occupied unit pairs. No independence is assumed.

## 2. Exact derivative transport on the actual singleton posterior

Assume r<=k+1, M>K. In each literal dyadic path summand of Q_s, the number of factors of stride w=2^i is at most 4h/w (including the doubled final stride); at unit stride it is at most 2h. This follows directly from the two-level path law: the count at a stride is the current 2j_i plus the preceding lag, and the latter is <=2h/w. Multiplication by (1+Y)^(M-u) leaves the exponent times the stride <=2m at EVERY stride. Differentiating each nonnegative product and comparing its product with one factor removed to the original gives

    d R_(s,u)[d] <= 2m sum_(w<=d, w dyadic) R_(s,u)[d-w].

This is a coefficient inequality, not a complex-variable or asymptotic estimate.

For a term w<=v put u'=u+2w and v'=v-w. Then u'+2v'=r and R_(s,u)=(1+Y)^(2w) R_(s,u'). For 1<=d<=v' the literal unit binomial factor (1+Y)^(M-u') gives, by convolution with the nonnegative Q_s,

    R_(s,u')[d-1] <= rho R_(s,u')[d],
    rho=K/(2(M-K)).

Indeed the adjacent backward binomial ratio is at most d/(M-u'-d+1), with d<=K/2, u'+d<=r. Iterating and expanding (1+Y)^(2w) yields

    R_(s,u)[v'] <= (1+rho)^(2w) R_(s,u')[v'].

Apply the already-verified #105 binomialMoment_ratio_step (BBFM7UniformMomentMargin.lean) with monotone nonnegative weights R_(s,u')[v']. It states (M-j) B_j <= (j+2) B_(j+1), for B_j=sum_s choose(s,j) times those weights. For j between u and u'-1 the ratio bound is at most K/(M-K). Therefore

    sum_s choose(s,u) R_(s,u')[v']
      <= (K/(M-K))^(2w) sum_s choose(s,u') R_(s,u')[v'].

The singleton factors contribute 2^u/2^u'=2^(-2w). Combining with the derivative inequality proves the new ACTUAL posterior transport

    v T_v <= 2m sum_(w<=v, w dyadic) a^w T_(v-w),     (1)
    a=(K(1+rho)/(2(M-K)))^2.

This does not replace Q_s by a constant weight, nor impose monotonicity of h_(s,l), which need not be available.

## 3. Moments and rare-event bound from (1)

Normalize T by its positive sum and let V denote the integer v in this law. Put lambda=2m a/(1-a). Sum (1) to obtain EV<=lambda. Multiply (1) by v-1 and sum again, using nonnegative terms, to obtain

    E[V(V-1)] <= lambda EV+2m a^2/(1-a)^2,
    EV^2 <= lambda^2+2lambda             (a<=1/2).

If F(t)=E[t^V], t>=1 with at<1, then (1) also gives F'(t)<=2m sum_(w dyadic) a^w t^(w-1) F(t). Integration from 1 gives

    log F(t)<=2m sum_(w dyadic) a^w(t^w-1)/w
            <=2m at/(1-at).

All polynomial sums on the left are finite; using the convergent positive geometric series only enlarges the upper bounds.

Under M>=8 K^(3/2), k>=128, we have K/M<=1/64, rho<=1/126, m/M<=65/64, a<=K^2/(3M^2)<=1/12288. Thus lambda<=K^2/M<=sqrt(K)/8. At t=8 the preceding mgf bound is <=exp(9lambda) (i.e. F(8)<=exp(9lambda)). For both r=k-1 and r=k+1, Markov gives

    Pr(V>(k-1)/8)<= exp(9 sqrt(K)/8) 8^(-k/8)
                  <= 1/(100 k^3).                    (2)

In the first inequality, 8V is an integer, so 8V>k-1 implies 8V>=k. For the second, k^3 times the upper bound is decreasing for real k>=128, since its log derivative is 3/k+9/(16sqrt(k+2))-log(8)/8<0 (log(8)>2). At k=128 use 9sqrt(130)/8<13 and e<11/4; exact rational check 128^3 (11/4)^13/8^16<1/100.

## 4. Actual conditional deficit, and forward-ratio variance

Conditional on v, the weights on s are choose(s,u) R_(s,u)[v]. The latter factor is nondecreasing in s. Translating s to s+d increases that factor, and the ratio of the binomial coefficients is <=(s/(s+d))^u <=(1-d/M)^u. Summing over s<=M-d proves

    Pr(M-s>=d | V=v) <= (1-d/M)^u,

with the trivial bound 1 for u=0. For real d use its ceiling. Integration yields, for D=M-s,

    E[D/M | V=v] <= 1/(u+1),
    E[(D/M)^2 | V=v] <= 2/((u+1)(u+2)).

Now take the actual joint law at r=k-1. For each original slice (s,l) of positive mass, set h0=k-2l>=1 and

    U=(k/h0)(s/M-(h0-1)/(2M)).

We have 0<=U<=k. The exact forward ratio of that slice at k-1 is (2M/k)U; the product of two consecutive forward ratios is <=(2M/k)^2 (k/(k+1)) U^2, since h0/(h0+1)<=k/(k+1) and the remaining number of unit positions decreases by one. Zero remaining positions give a zero ratio, including at the boundary.

Slices that contribute newly at k may be discarded in a lower bound. A slice newly appearing at k+1 must have 2l>k-1 (if the binomial degree at k-1 exceeded 2s it cannot appear later). Let beta be its total normalized mass at index k+1. Then l<=V in the coupled law there, so (2) gives beta<=1/(100 k^3). Consequently

    C_m[k] >= C_m[k-1] (2M/k) EU,
    (1-beta) C_m[k+1] <= C_m[k-1] (2M/k)^2 k/(k+1) E[U^2].

On V<= (k-1)/8 we have h0>=3k/4, u>=3(k-1)/4, and the exact expression U-1=(2l/k - D/M -(h0-1)/(2M))/(1-2l/k) gives

    (U-1)^2 <= (16/9)(4V^2/k^2+(D/M+k/(2M))^2).

The cross term omitted here is nonpositive. The conditional deficit estimates on this event bound E(D/M) by 4/(3k) and E(D/M)^2 by 32/(9k^2), without treating l or s as independent. On the other event use (U-1)^2<=k^2. Hence

    W=E[(U-1)^2]
     <= (64/9)(lambda^2+2lambda)/k^2
         +512/(81k^2)+64/(27M)+4k^2/(9M^2)
         +k^2 Pr(bad).

Multiplying by k, using lambda<=sqrt(K)/8, K/k<=65/64, sqrt(K)/k<=(9/8)/11, M>=8K^(3/2), k>=128, and (2), gives

    k W <= 65/576+2/11+4/81+8/297+1/144+1/100
         =553031/1425600 < 2/5.

## 5. Strict margin and remaining obstacle

The top binomial block and positive constant of Q_M guarantee positivity at k-1,k,k+1. Since EU>=1-sqrt(W)>=15/16, Var(U)<=W, and k Var(U)/(EU)^2<=512/1125, the two coefficient ratio inequalities give

    C_m[k-1] C_m[k+1]/C_m[k]^2
      <= k/((k+1)(1-beta)) (1+Var(U)/(EU)^2).

Thus the normalized Turan margin is at least

    (1-(k+1)beta-k Var(U)/(EU)^2)/((k+1)(1-beta))
      >= 1/(2(k+1)),

because 512/1125+1/100<1/2. This proves the stated mathematical candidate.

The key advance is the derivative transport (1) for the actual singleton-pair posterior, rather than a comparison of each shifted coefficient to the leading coefficient independently. Its second moment is O((k^2/m)^2+k^2/m), which explains the k^(3/2) threshold. To reach a linear threshold by this mechanism, one would need a centered variance estimate for the actual ratio (in particular the correlated even contribution l), not just the upper factorial moments in (1). An upper tail/derivative inequality alone cannot in general control centered variance at order lambda: mixtures of a point mass at zero and a large Poisson component are an obstruction to that inference. The intermediate shoulder and full finite base remain unresolved. No claim is made about improved coverage over the existing combined saddle regions.

## Exact diagnostics and verification status

Executed 3375 checks of (1) on the literal positive recurrence, with an independent comparison sum_v T_v=C_m[r] for each tested index and monotonicity of every tested prefix. Rows (m,maximum r) were (8,5), (12,8), (16,12), (24,16), (32,20), (48,24), (64,30), (96,40), (128,48), (192,56), (256,64). All checks use integer coefficients and rational a; they verify the transport on these examples, not the infinite theorem. The exact scalar inequalities in Sections 3-5 were also checked. Local Lean/lake/elan/gh were absent and direct git DNS failed. The board claim/branch/commit use connector equivalents. The proof argument has NOT been formalized in Lean, the pinned local check could not run, and neither a terminal theorem nor any Lean helper is submitted in this note-only contribution. No protected/pre-existing files changed. Keep root #1 open; even successful note-only CI does not certify these mathematical arguments.

## Reproducer (Python 3 standard library)

```python
from fractions import Fraction as F
from math import comb

def ch(n,k): return comb(n,k) if 0 <= k <= n else 0

def mul(a,b,L):
    out=[0]*(L+1)
    for i,x in enumerate(a[:L+1]):
        if x:
            for j,y in enumerate(b[:L+1-i]):
                if y: out[i+j]+=x*y
    return out

def jump(m,L):
    return [int(i%2==0 and i//2<2*(m&-m)) for i in range(L+1)]

def dil(a,L): return [a[i//2] if i%2==0 and i//2<len(a) else 0 for i in range(L+1)]
def binom(n,L): return [ch(n,i) for i in range(L+1)]

def source(m,L):
    P=[[1]+[0]*L]; C=[0]*(L+1)
    for j in range(1,m+1):
        J=jump(j,L); Q=dil(P[j//2],L)
        a=mul(J,P[-1],L); b=mul(binom(2*j,L),Q,L)
        C=[x+y for x,y in zip(mul(J,C,L),mul(binom(2*j-2,L),Q,L))]
        P.append([x+y for x,y in zip(a,b)])
    return P,C

def diag(m,R):
    M=m-1; H=m//2; L=R//2
    P,C=source(m,R)
    Q=[None]*(H+1); tail=[1]+[0]*L
    for j in range(H,-1,-1):
        Q[j]=mul(P[j][:L+1],tail,L)
        if j: tail=mul(tail,jump(j,L),L)
    assert all(x<=y for a,b in zip(Q,Q[1:]) for x,y in zip(a,b))
    tests=0
    for r in range(1,R+1):
        K=r+1
        assert M>K
        rho=F(K,2*(M-K)); a=(F(K,2*(M-K))*(1+rho))**2
        T=[]
        for v in range(r//2+1):
            u=r-2*v
            T.append(2**u*sum(ch(s,u)*sum(ch(M-u,v-j)*x for j,x in enumerate(Q[(s+1)//2][:v+1])) for s in range(u,M+1)))
        assert sum(T)==C[r],(m,r)
        for v in range(1,len(T)):
            rhs=F(0); w=1
            while w<=v:
                rhs+=2*m*a**w*T[v-w];w*=2
            assert v*T[v]<=rhs,(m,r,v)
            tests+=1
    return tests

if __name__=='__main__':
    assert sum([F(65,576),F(2,11),F(4,81),F(8,297),F(1,144),F(1,100)])<F(2,5)
    assert F(128**3)*F(11,4)**13/8**16<F(1,100)
    assert F(512,1125)+F(1,100)<F(1,2)
    assert (F(64,63)*(1+F(1,126))/2)**2<F(1,3)
    assert F(2,3)*F(65,64)/(1-F(1,12288))<1
    assert F(8)/(1-8*F(1,12288))<9
    checks=0
    for m,R in [(8,5),(12,8),(16,12),(24,16),(32,20),(48,24),(64,30),(96,40),(128,48),(192,56),(256,64)]:
        n=diag(m,R);checks+=n;print(m,R,n,flush=True)
    print('all exact checks passed:',checks)
```
