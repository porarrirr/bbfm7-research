# Exact finite transport of the literal joint source law

Claim 7307411085 on #446. Dependencies: #410, #463, #465, #466; this branch is stacked on the pinned #466 head 93c234e5cb9970172b54e18e00ad85dd8b74ab8d. This is a mathematical proof candidate, not a kernel-certified result. No terminal log-concavity proof is claimed.

## The missing identity

The pointwise carry-residue formulas alone do not identify the entire normalized dependent source expectation. The following argument supplies the missing transport, including the denominator and the finite recursive evaluator.

Write M_i=floor(m/2^i), z_i=z^(2^i), j_i for the retained row index, and l_i=M_i-j_i. The actual conditional probability is proportional to

    (1+z_i)^(2*j_i) (1+z_i^2)^(M_i-j_i)
    * P(M_i/2,j_i/2,z_i^2) / P(M_i,a_i,z_i),

where P is the exact evaluated source prefix and a_i is the conditional retained-index cap. Along a prefix, every internal child partition factor cancels the next denominator. Removing the common positive baseline (1+z_i)^(2*M_i) leaves the ratio r_i=(1+z_i^2)/(1+z_i)^2 raised to l_i. The final conditional partition factor is retained exactly, not replaced by an independent tail.

For h+1 exposed layers set M=M_h, eps_i=M_i mod 2. The support is exactly l_i<=2*l_(i+1)+eps_i and l_h<=M; the earlier capacity constraints follow by backwards induction. Its raw weight is prod_i r_i^l_i times G(l_h), where G is the literal residual dyadic partition at row M/2 and cap floor((M-l_h)/2), and G=0 outside 0..M.

Let d_i=2^(h-i), a_i=l_i mod d_i, q_i=floor(l_i/d_i). Define f_0=0 and f_i=1 if a_(i-1)>2*a_i+eps_(i-1), otherwise 0. The carry constraint is equivalent to q_i>=q_(i-1)+f_i. Hence g_0=q_0, g_i=q_i-q_(i-1)-f_i are nonnegative, with inverse

    q_i=sum_(j<=i)(g_j+f_j), l_i=d_i*q_i+a_i.

Since d_h=1, a_h=0 and l_h=sum_i(g_i+f_i). This gives a genuine finite bijection: digits lie in the rectangular digit box, each g_i<=M, and the single terminal simplex cutoff suffices. Unused coordinates are zeroed so inverse equalities hold for the finite function sets themselves.

Define P_i=prod_(j>=i) r_j^d_j, C_i=sum_(j>=i) B_j*d_j, c=sum f_i,
w=prod_i(r_i^a_i P_i^f_i), x=sum_i(B_i*a_i+C_i*f_i).
The entire raw source measure, including its actual terminal factor, then equals

    w * prod_i P_i^g_i * G(c+sum g_i).

The exposed linear score equals x+sum_i C_i*g_i. The equality of finite sums holds for arbitrary signed payoffs F, not just positive or monotone ones. The same formula with F=1 identifies the normalizer. Since G vanishes outside the simplex, the sum extends to the rectangular box g_i<K=M+1. By induction, rawOne/raw over the list (P_i,C_i) enumerates exactly this box; thus this is the existing #466 finite terminal evaluator, not a new surrogate.

Consequently the cumulative residue-class payment hypothesis in #466 transfers directly to the actual jointExpect. No assumption of independent lags or equality of the two normalizers is needed.

## Lean candidates

* BBFM7LiteralJointPrefix: joint_prefix_cross, joint_prefix_raw, joint_prefix_normalized, raw_mass_positive.
* BBFM7LiteralPrefixSupport: lagSet_spec, prefixPay_sum, prefixWeight_literal.
* BBFM7LiteralJointResidue: encode_decode_finite, decode_encode_finite, prefixPay_residue_sum, actual_joint_residue_sum.
* BBFM7LiteralJointTerminal: raw_box_sum, residue_sum_raw, actual_joint_raw_payment, actual_joint_terminal_payment.

All are new files. No protected source, target, or verifier modifications. The final payment theorem retains an explicit finite cumulative residue-class bound; it is not unconditional LC.

## Exact independent diagnostics

Executed Python Fraction tests, not floating-point simulations:
- m=0..24, h=0..3, z in {1/3,3/5,8/9}: 300 complete normalized path laws, 28,986 individual paths, all exactly equal after reindexing. Normalizers also exactly equal.
- m=0..12, h=0..3, z in {1/3,8/9}, B_i=(i+1)/(i+2), F in {1, x^2-3*x+1, max(0,x-1)}: 312 exact raw-fold/actual-payoff comparisons, all equal.

Reproduce with the following standalone Python 3 code.

```python
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import prod
@lru_cache(None)
def mass(m,a,z,raw=False):
    if m==0: return Q(1)
    r=(1+z*z)/(1+z)**2
    return sum((r**(m-j) if raw else (1+z)**(2*j)*(1+z*z)**(m-j))
               * mass(m//2,j//2,z*z,raw) for j in range(a+1))
@lru_cache(None)
def law(m,a,z,n):
    if not n: return {():Q(1)}
    return {(m-j,)+l: (1+z)**(2*j)*(1+z*z)**(m-j)
            *mass(m//2,j//2,z*z)/mass(m,a,z)*p
            for j in range(a+1)
            for l,p in law(m//2,j//2,z*z,n-1).items()}
def comps(n,cap):
    if not n: yield ()
    else:
        for j in range(cap+1):
            for t in comps(n-1,cap-j): yield (j,)+t
def data(m,z,h):
    M=m//2**h
    e=[m//2**i%2 for i in range(h+1)]
    d=[2**(h-i) for i in range(h+1)]
    r=[(1+z**(2**(i+1)))/(1+z**(2**i))**2 for i in range(h+1)]
    B=[Q(i+1,i+2) for i in range(h+1)]
    P=[prod(r[i]**d[i] for i in range(j,h+1)) for j in range(h+1)]
    C=[sum(B[i]*d[i] for i in range(j,h+1)) for j in range(h+1)]
    G=lambda k: mass(M//2,(M-k)//2,z**(2**(h+1)),True) if k<=M else Q(0)
    return M,e,d,r,B,P,C,G
def digits(e,d,r,P):
    for a in product(*(range(n) for n in d)):
        f=(0,)+tuple(int(a[i-1]>2*a[i]+e[i-1]) for i in range(1,len(d)))
        yield a,f,prod(r[i]**a[i]*P[i]**f[i] for i in range(len(d)))
def encoded(m,z,h):
    M,e,d,r,B,P,C,G=data(m,z,h)
    out={}
    for a,f,w in digits(e,d,r,P):
        if sum(f)>M: continue
        for g in comps(h+1,M-sum(f)):
            q=0;l=[]
            for i in range(h+1):
                q+=g[i]+f[i];l.append(d[i]*q+a[i])
            assert tuple(l) not in out
            out[tuple(l)]=w*prod(P[i]**g[i] for i in range(h+1))*G(q)
    den=sum(out.values())
    assert den==mass(m,m,z,True)
    return {l:p/den for l,p in out.items()}
def raw(K,rs,F,c,x):
    if not rs:return F(c,x)
    p,b=rs[0]
    def go(k,c,x):
        if not k:return Q(0)
        return raw(K,rs[1:],F,c,x)+p*go(k-1,c+1,x+b)
    return go(K,c,x)
N=paths=checks=0
for m in range(25):
    for h in range(4):
        for z in (Q(1,3),Q(3,5),Q(8,9)):
            a=law(m,m,z,h+1)
            assert a==encoded(m,z,h) and sum(a.values())==1
            N+=1;paths+=len(a)
for m in range(13):
    for h in range(4):
        for z in (Q(1,3),Q(8,9)):
            M,e,d,r,B,P,C,G=data(m,z,h)
            for F in (lambda x:Q(1),lambda x:x*x-3*x+1,lambda x:max(Q(0),x-1)):
                v=sum(w*raw(M+1,list(zip(P,C)),lambda k,y:G(k)*F(y),
                            sum(f),sum(B[i]*a[i]+C[i]*f[i] for i in range(h+1)))
                      for a,f,w in digits(e,d,r,P))
                assert v==mass(m,m,z,True)*sum(
                    p*F(sum(B[i]*l[i] for i in range(h+1)))
                    for l,p in law(m,m,z,h+1).items())
                checks+=1
print(N,paths,checks)
```

## Verification status

Repaired in commit `0510d99`: `lake build Swarm` completes and `python3 scripts/check_research.py` passes locally. The principal transport endpoints report only the standard `propext`, `Classical.choice`, and `Quot.sound` axioms. The PR is retargeted to `main` because the original stacked parent contained the broken inherited modules that had to be repaired. Unverified numerical replay cell claims were removed rather than retained as proof attempts; the finite class-bound hypothesis remains explicit, so this is not a terminal LC proof.
