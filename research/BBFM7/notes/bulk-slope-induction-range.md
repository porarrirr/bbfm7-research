# Bulk mixed-slope scan and induction-range ratio obstruction

Root #1, task #76; related #35 and #120. Base main:
`076a1cd75734ec8b7b2f9411fd373035d2ce6d27`.
Main Research run 46404904383 was successful.

## Result and limitations

The two hypotheses of `VariationAndSlopeObstructions` remain open.
The exact recurrence, with P_m = numB(2m), is

    P_m = A_m + B_m
    A_m = J_m P_(m-1)
    B_m = (1+X)^(2m) P_floor(m/2)(X^2)
    J_m = sum_{0 <= j < 2*(m & -m)} X^(2j).

Unlike the earlier m=5 example in #120, an actual failure of decreasing
A/B ratios occurs inside the induction range m >= 50:

    m=79, k=452, center(158)=497
    A(453) B(452) > A(452) B(453).

The two ratios are approximately 0.6578558528387416 and
0.65785585410396, respectively. The exact cross-product is positive,
not a rounding artifact. This is NOT a counterexample to the mixed
slope inequality or the conjecture. The witness is within the central
band of the independent #103 approach, so it does not rule out ratio
ordering on a compressed middle domain.

The new Lean module `BBFM7BulkSlope.lean` proposes a kernel-computable
proof of the witness via the existing packed-numerator identity and
digit extraction, and a literal negation of global decreasing ratio
ordering on m>=50. It is an uncompiled candidate, not a verified theorem.
The general digit lemma avoids trusting a supplied coefficient list.

## Exact mixed-slope scan

Computed all 132299 triples 50 <= m <= 200 and
1 <= k <= center(2m) using GMP integer arithmetic:

    checked=132299 bad=0 max m,k=64,329 ratio=0.188839

The final displayed quotient is rounded; comparisons were exact.
The tested inequality is the actual second conjunct of
`VariationAndSlopeObstructions`, not a surrogate:

    2*(A(k-1)*B(k)-B(k-1)*A(k))*(B(k+1)*A(k)-A(k+1)*B(k))
      <= A(k)^2*(B(k)^2-B(k-1)*B(k+1)).

The positive-RHS maximum was selected by exact cross multiplication.
Thus the finite scan also gives evidence of substantial margin, but no
uniform estimate follows. It complements the existing k<=49 scan in
the #76 thread.

## Rejected numerical variation witness

A floating-point calculation suggested a failure at m=1025, k=6529,
p=4098. Exact directed integer interval arithmetic refutes this
candidate. Here k+1 is below center(2048)=11264, so the coefficients of
the corrected source (1+X)*residual(2048) agree with P_1024.

Let r_j be the source coefficient and d_j the forcing gap defined in
BBFM7ReverseBernoulli. With a=r_(j-1), x=r_j, b=r_(j+1) and zero padding,

    d_j = x*(x*x-a*b)/((x+a)*(x+b))
          - a*x*(a-x)^2/((p-2)*(a+x)^3)
          - x*b*(x-b)^2/((p-2)*(x+b)^3).

This identity follows by putting the two harmonic terms over a common
denominator. Normalize all gaps by r_k and scale by S=2^64. Compute
the three rational terms using integer floors. If L_j is the floor
of the first term minus the floors of the other two minus 2, the
scaled gap lies in [L_j,L_j+3]. Consequently the absolute second
difference has upper bound |L_j-2L_(j-1)+L_(j-2)|+6 and lower bound
max(0,|L_j-2L_(j-1)+L_(j-2)|-6).
The scaled RHS 3*d_k-d_(k-1) lies in
[3*L_k-L_(k-1)-3,3*L_k-L_(k-1)+9].

    variation bounds 577688491976 577688538175
    rhs bounds       91971817684792 91971817684804
    certified pass True

The upper ratio is less than 0.006282. This excludes that one apparent
counterexample; it is not a proof of the variation family.

## Reproduction (external arithmetic, not kernel proof)

The following Python program reconstructs both experiments. The local
large-row run used an equivalent GMP implementation of packed
multiplication and sliding sums for speed. The packed base exceeds the
total nonnegative coefficient mass, so the products are carry-free.
Truncation is safe because all exponents are nonnegative.

```python
from functools import lru_cache
from math import comb

@lru_cache(None)
def mass(m):
    if m == 0:
        return 1
    return 2*(m & -m)*mass(m-1) + (mass(m//2) << (2*m))

@lru_cache(None)
def degree(m):
    if m == 0:
        return 0
    return degree(m-1)+2*(2*(m & -m)-1)

def scan(M, K, check=False):
    # A common byte-aligned base, larger than every row mass.
    import sys
    sys.setrecursionlimit(max(10000, 4*M))
    width = (mass(M).bit_length()+7)//8
    bits = 8*width
    mask = (1 << bits)-1
    rows = [1]
    count = bad = 0
    best = (0, 1, 0, 0)
    def pack(vals):
        return int.from_bytes(b''.join(
            int(v).to_bytes(width,'little') for v in vals),'little')
    def unpack(v, n):
        buf = v.to_bytes(width*n,'little')
        return [int.from_bytes(buf[i:i+width],'little')
                for i in range(0,len(buf),width)]
    for m in range(1, M+1):
        n = min(K,degree(m))+1
        L = 2*(m & -m)
        limit = (1 << (bits*n))-1
        # multiply the exact geometric factor, truncate.
        J = ((1 << (2*bits*L))-1)//((1 << (2*bits))-1)
        a = (rows[-1]*J)&limit
        child = unpack(rows[m//2],min(K,degree(m//2))+1)
        C = pack(v for x in child for v in (x,0))
        D = pack(comb(2*m,j) for j in range(min(2*m,K)+1))
        b = (C*D)&limit
        rows.append(a+b)
        if m==79 or (check and m>=50):
            A,B=unpack(a,n),unpack(b,n)
            if m==79:
                assert A[453]*B[452]>A[452]*B[453]
            if check and m>=50:
                for k in range(1,min(degree(m)//2,n-2)+1):
                    l=2*(A[k-1]*B[k]-B[k-1]*A[k])*(B[k+1]*A[k]-A[k+1]*B[k])
                    r=A[k]**2*(B[k]**2-B[k-1]*B[k+1])
                    count+=1
                    bad+=l>r
                    if r>0 and l>0 and l*best[1]>r*best[0]:
                        best=(l,r,m,k)
    if check:
        print(count,bad,best[2:],best[0]/best[1])
    return unpack(rows[-1],min(K,degree(M))+1)

def gap_check(r,k,p):
    u=r[k]; S=1<<64
    def fl(a,b): return (a*S)//(b*u)
    def corr(a,b):
        return fl(a*b*(a-b)**2,(p-2)*(a+b)**3)
    ls=[]
    for j in range(k+1):
        a=r[j-1] if j else 0; x=r[j]; b=r[j+1]
        ls.append(fl(x*(x*x-a*b),(x+a)*(x+b))-corr(a,x)-corr(x,b)-2)
    prev=pp=0; vlo=vhi=0
    for l in ls:
        v=l-2*prev+pp
        vlo+=max(0,abs(v)-6); vhi+=abs(v)+6
        pp,prev=prev,l
    lo=3*ls[-1]-ls[-2]-3; hi=3*ls[-1]-ls[-2]+9
    print(vlo,vhi,lo,hi,vhi<=lo)

# Smaller scan; this also asserts the strict m=79 cross-product.
scan(200,10000,True)
# Large scan: use GMP or ample RAM for the packed integers.
# gap_check(scan(1024,6531),6529,4098)
```

## Verification and next task

The local environment did not provide Lean, Lake or gh; direct GitHub
DNS/clone also failed. The connector was used to record the claim and
commit a separate branch. The mandatory local
`python3 scripts/check_research.py --base origin/main` could not run.
Submit as draft; check Research CI for the exact head before relying
on any Lean candidate. No existing Lean file, registry, toolchain,
dependency or verifier was modified.

Next: an all-m relative curvature estimate, or a signed/weighted bound
on the two cross-determinants, rather than global monotone A/B ordering.
Both quantified hypotheses remain unresolved; do not close #76 or #1.
