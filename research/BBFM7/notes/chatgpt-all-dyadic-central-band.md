# Central curvature for every large parameter, not just large last jumps

Root #1, task #33. This extends the generic binomial argument of PR #37. The candidate endpoint is `Swarm.BBFM7.AllDyadicBand.all_band_lc`: for every n>=128 and s>=1 satisfying 16*s^2 <= floor(n/2), the actual source coefficients at k=center(n)-s are log-concave. The symmetric upper half follows from the existing source symmetry. There is no condition on the last jump. This does NOT settle the unrestricted middle/edge range.

## Mathematical argument

Put n=2m, c=center(2m), j=floor(m/2), q_i=jumpLength(i), and J_i=jump(i). The exact unrolled recurrence splits

    numB(2m) = prefixNumerator(m,j) + sum_{r=j+1}^{m-1} sourceBlock(m,r) + sourceBlock(m,m).

All three terms and each summand have the same center c. The center equality follows by telescoping center_step:
center(2m) = center(2j) + sum_{i=j}^{m-1}(q_i-1).

1. Prefix. Choose a power of two p with s<=p<2s. Since m-j>=2s, some integer h in (j,m] is divisible by p. Then a=h-1 is in the tail and q_a>=s. Write T=product_{i=j}^{m-1}J_i and T'=T/J_a (a product over the erased index, not a polynomial division). Existing strong_even gives an odd-degree symmetric unimodal residual R=residual(2j), because j>=32. Multiplying an odd-degree symmetric unimodal polynomial by any even-step geometric interval preserves that shape; the existing polynomial_odd_geometric_lower_mono proves the monotonic part, and reflection and nonnegative support prove the other parts. Consequently Q=T'R has odd degree d=2c-2q_a+1 and the same shape. By the exact residual identity,

    prefixNumerator(m,j) = uniform(2q_a)*Q + T*C((-1)^center(2j)*amplitude(2j))*X^center(2j).

The core curvature at c-s is nonnegative by uniform_central_concavity: d<=2(c-s)+1 and 2(c-s-2q_a)<d. The signed correction has every coefficient between ±amplitude(2m): this follows by iterating the exact even-geometric coefficient sum and amplitude_even, since each J_i has q_i unit coefficients. Thus the prefix curvature is at least -4*amplitude(2m).

2. Upper blocks. For r>j, reserve t=floor(m/8) and u=2r-(m-r)-2t>=1. Each of the m-r remaining jumps consumes one Bernoulli factor, using (1+X)*J_i=uniform(2q_i). The exact block becomes

    sourceBlock(m,r) = (1+X)^(2t) * [ (1+X)^u * numB(r)(X^2) * product_{i=r}^{m-1}uniform(2q_i) ].

The bracket has symmetric nonnegative unimodal shape by binomial_comp_square_shape and ordinary interval shape closure. Its degree is 2(c-t), since the degree of each uniform factor is 2q_i-1 and the center telescopes. Since 4s^2<=2t+2, the generic paired-binomial central band lemma (PR #37) gives nonnegative curvature for every such block. The generic proof is adapted in BBFM7BandGeneric.lean with the prior deprecation, dependent rewrite and unused simp diagnostics addressed; this is not a claim of a new kernel check.

3. Final block strict margin. Set P=numB(m), Q=(1+X)^2 P(X^2), c'=2*center(m)+1 and K=3^(m-1). Its central first difference is exactly P.coeff(center(m))-P.coeff(center(m)-1), by duplicate-and-add, hence at least K by the existing strong_even slope bound and odd/even reduction. Subtracting K*X^c' leaves a symmetric nonnegative unimodal polynomial. The same generic band theorem applies to that remainder after the remaining 2(m-1) Bernoulli factors.

The central monomial contributes K times the curvature of B=(1+X)^(2t') at t'-s, where t'=m-1. With b=choose(2t',t'-s), the adjacent binomial identities give

    (m^2-s^2)*curvature(B,t'-s) = (2m-4s^2)*b.

The band bound implies curvature(B,t'-s)>=b/m. The elementary bound choose(N,r)>=2^r for 2r<=N follows from Pascal, central symmetry, and monotonicity in N. Also 32d*2^d<=3^d for d>=32 by induction, and 2^(3s)<=3^(2s). Take d=m-1-2s>=m/2 and r=m-1-s. These give

    4*m*2^(2m) <= 32*d*2^(2m-2) <= 3^(m-1)*2^r <= K*b.

Therefore the monomial contribution is at least 4*2^(2m)>=4*amplitude(2m). It pays the entire signed prefix correction.

Summing the three curvature bounds gives nonnegative discrete curvature of the exact numerator. Nonnegative coefficients turn it into log-concavity. Odd n uses numB_even_part and center_even_part. This establishes the proposed region mathematically, conditional only on the generic binomial mask argument already developed in PR #37, not on the full LC conjecture.

## Exact supplemental screening

A local Python arbitrary-precision calculation checked 331 triples for all even n=128..400 and offsets satisfying 16*s^2<=n/2. For every triple, prefix curvature >= -4*amplitude(n), final block curvature >= 4*amplitude(n), middle aggregate curvature >=0, and the explicit final binomial estimate >=4*2^n. No violations. The smallest theoretical final-layer margin / actual correction budget in the scanned range occurred at n=128,s=2 and exceeded 2.6e26. This calculation is supplementary evidence, not an infinite proof or a Lean certificate.

Reproduce using Python 3 (carry-free packed coefficient arithmetic, with the radix larger than the exact mass):

```python
from math import comb,isqrt
rows=[[1]];amp=[1];count=0
for m in range(1,201):
    n=2*m;q=2*(m&-m);prev,half=rows[-1],rows[m//2]
    mass=q*sum(prev)+(1<<n)*sum(half)
    w=(mass.bit_length()+7)//8;bits=8*w
    def pack(row,s=1):
        return int.from_bytes(b''.join(v.to_bytes(w,'little')+b'\0'*(w*(s-1)) for v in row),'little')
    def jump(P,q):
        for z in range(q.bit_length()-1):
            P+=P<<(2*bits*(1<<z))
        return P
    d=2*len(half)-1+n
    F=jump(pack(prev),q);S=pack(half,2)*pow(1+(1<<bits),n);P=F+S
    data=P.to_bytes(d*w,'little')
    rows.append([int.from_bytes(data[i:i+w],'little') for i in range(0,len(data),w)])
    amp.append(q*amp[-1])
    if m<64: continue
    j=m//2;prefix=pack(rows[j]);qs=[]
    for i in range(j+1,m+1):
        qi=2*(i&-i);qs.append(qi);prefix=jump(prefix,qi)
    c=d//2;mask=(1<<bits)-1
    def val(P,k):return (P>>(bits*k))&mask
    def curv(P,k):return 2*val(P,k)-val(P,k-1)-val(P,k+1)
    for s in range(1,isqrt(m//16)+1):
        k=c-s;bound=4*amp[m]
        assert max(qs)>=s
        C=curv(prefix,k);T=curv(S,k);M=curv(P,k)-C-T
        assert C>=-bound and T>=bound and M>=0
        t=m-1
        b=2*comb(2*t,t-s)-comb(2*t,t-s-1)-comb(2*t,t-s+1)
        K=3**(m-1)
        assert T>=K*b>=4*(1<<n)
        assert b*m>=comb(2*t,t-s)
        count+=1
print(count) # 331
```

## Verification and next action

Four candidate Lean modules use the corrected generic proof, prefix correction bound, upper-block factorization, and final budget. The local runtime has no Lean, Lake or gh; git access fails DNS. Main's binary-only maintenance commit a40611a3968f053a93bd51d6e6c03085c4e9489f now passes Research verification (run 46396587401); the previous PR #47 also passes (run 46397034526). This new branch needs independent CI and peer review. If the earlier generic proof is integrated, consolidate the adapted module rather than keeping duplicates. The unrestricted interior and mixed residual inequality remain open. Do not close root #1.
