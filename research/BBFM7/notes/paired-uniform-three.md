# Positive three-term uniform quotient and paired recurrence

Root issue #1. Related residual induction #27, #34, #35. This is an independent structural route and a locally kernel-compiled Lean candidate, not a terminal theorem.

## Exact algebra

Put (P_m=\mathrm{numB}(2m)), (J_m=\mathrm{jump}(m)), (U=1+X+X^2=\mathrm{uniform}(3)).
The existing recurrence is
```
P_m = J_(m-1)*P_(m-1) + (1+X)^(2m)*P_(floor(m/2))(X^2).
```
For m=1, P_1=2U. For m>=2, if P_(m-1)=U Q_(m-1) and P_(floor(m/2))=U Q_(floor(m/2)), the identity
```
(1+X)*U(X^2) = U(X)*(1+X^3)
```
gives the exact positive quotient recurrence
```
Q_1=2
Q_m=J_(m-1)*Q_(m-1)+(1+X)^(2m-1)*(1+X^3)*Q_(floor(m/2))(X^2).
```
All factors and summands are coefficientwise nonnegative. The quotient has contiguous strictly positive support: for m>=2 the kernel (1+X)^(2m-1)*(1+X^3) has a strictly positive coefficient at every integer index 0..2m+2, since the two shifted binomial intervals overlap. The stretched previous quotient has positive coefficients at every even index through twice its degree. Their convolution is positive across the full support required by center_double, including both endpoints. Beyond that support a positive quotient coefficient would, by multiplying with the X^2 term of U, contradict the already proved source support. Ordinary uniform convolution then transfers LC of Q_m to LC of P_m. The source cases m=3 and m=4 are separately finite certificates (odd source n reduces to even). Thus the sufficient infinite hypothesis is exactly LC of Q_m for every m>=5. Note that LC of Q_m is not proved merely by nonnegativity.

The n=4r+2 two-step recurrence uses the same half-source for both adjacent smoothing terms, since numB(2r+1)=numB(2r), and jump(2r)=1+X^2. Write S=(1+X)^(4r-1)*numB(2r)(X^2). Then the signed-corrected residual R satisfies
```
R_(4r+2) =
  J_(2r)*(J_(2r-1)*R_(4r-2)+signedCorrection(2r-1))
  + signedCorrection(2r) + 2*U*S.
```
The factor 2U arises from (1+X^2)+(1+X)^2=2U. Under half-source PC(2r-1), existing refinement closure yields PC(4r-2) for S; uniform closure costs one, so 2U*S has PC(4r-1), stronger than target PC(4r). The old two-jump geometric term and its mixed contribution still need universal control.

## Exact mass-weighted defect

For D(p,a,b,c)=p(b^2-ac)-(b-a)(c-b) and triples of geometric and smoothing coefficients (a,b,c), (A,B,C), direct expansion gives
```
b B D(p,a+A,b+B,c+C)
 = (b+B)(B D(p,a,b,c)+b D(p,A,B,C))
   -(p-1)(a B-A b)(C b-c B).
```
This avoids the squared weighted-denominator bound in PR #30, and is an exact criterion for total PC on positive middle coefficients. With W denoting the last product, the stronger one-sided sufficient bound W<=B^2 D_F, together with D_G>=0, implies the mixed defect is nonnegative (expand the separate mixed defect). The weaker bound W<=(b+B)B D_F suffices for the sum even if mixed PC itself is not needed, assuming D_G>=0. These are algebraic reductions, not established inequalities for all parameters.

## Exact computation

Independent Python carry-free recurrence runs through n=256 found:
- All 50,218 lower-half quotient positions (including zero and center, even n=10..256) have positive coefficients, monotonicity, LC and PC at p=n-3. The stronger quotient fails at n=6,k=3 (32,32,36) and n=8,k=9 (876,876,920), using actual coefficient indices, not the zero-padded list indices used in the script; these two n are handled separately by the candidate source certificates. In the scan's zero-padded quotient indexing, the quotient triples are at k=3 and k=9 respectively.
- At 21,591 lower-half paired-residual positions for n=102,106,...,254, both individual PC and their mixed PC at p=n-2 are nonnegative, as is the one-sided squared-ratio budget from PR #30.
- At 44,167 lower-half original residual positions for even n=100..256, W<=B^2 D_F held in every case. The analogous W<=b^2 D_G failed 305 times, and the mass-weighted smoothing-only bound W<=(b+B)b D_G failed 270 times. Thus the geometric-side budget is empirically the appropriate direction.
- Merely using PC and the full universal allowed ratio envelope is insufficient: the corresponding worst-case ratio bounds fail extensively. The actual coupling of the two source summands is essential.

Reproduction (standard Python arbitrary-precision integers; no floating point arithmetic). The quotient check includes k=0, and the residual check uses the exact lower-half coefficients; the last entry is duplicated by odd symmetry.

```python
rows = [[1]]
quot_count = pair_count = slope_count = 0
prevS = None
bad_smoothing = bad_smoothing_mass = 0
for m in range(1, 129):
    n = 2*m
    L = 2*(m & -m)
    prev, half = rows[-1], rows[m//2]
    mass = L*sum(prev) + (1<<n)*sum(half)
    w = (mass.bit_length()+7)//8
    def pack(row, stride=1):
        return int.from_bytes(b''.join(x.to_bytes(w,'little') +
            b'\x00'*(w*(stride-1)) for x in row), 'little')
    def unpack(x, length):
        z = x.to_bytes(length*w,'little')
        return [int.from_bytes(z[i:i+w],'little')
                for i in range(0,len(z),w)]
    G = pack(prev)
    for j in range(L.bit_length()-1):
        G += G << (16*w*(1<<j))
    S = pow(1+(1<<(8*w)),n)*pack(half,2)
    length = len(prev)+2*(L-1)
    row = unpack(G+S,length)
    rows.append(row)
    mid = length//2
    q = []
    for i,x in enumerate(row):
        q.append(x-(q[-1] if i else 0)-(q[-2] if i>=2 else 0))
    assert q[-2:]==[0,0]
    q = q[:-2]
    if n>=10:
        for k in range(len(q)//2+1):
            a,b,c = q[k-1] if k else 0,q[k],q[k+1]
            p = n-3
            assert 0<b and a<=b and a*c<=b*b
            assert p*(b*b-a*c)>=(b-a)*(c-b)
            quot_count += 1
    def residual(arr):
        s = [0]
        for x in arr[:mid]:
            s.append(x-s[-1])
        return s+[s[-1]]
    def D(p,a,b,c):
        return p*(b*b-a*c)-(b-a)*(c-b)
    if n>=100:
        F,H = residual(unpack(G,length)),residual(unpack(S,length))
        p=n-2
        for k in range(mid):
            a,b,c=F[k:k+3]; A,B,C=H[k:k+3]
            W=(p-1)*(a*B-A*b)*(C*b-c*B)
            d,e=D(p,a,b,c),D(p,A,B,C)
            assert W<=B*B*d
            bad_smoothing += W>b*b*e
            bad_smoothing_mass += W>(b+B)*b*e
            slope_count+=1
        if n%4==2:
            old=pack(prevS)
            old+=old<<(16*w)
            F,H=residual(unpack(G-old,length)),residual(unpack(S+old,length))
            for k in range(mid):
                a,b,c=F[k:k+3]; A,B,C=H[k:k+3]
                d,e=D(p,a,b,c),D(p,A,B,C)
                u,v=b+(p-1)*a,B+(p-1)*A
                K=p*p*(p-1)*(a*B-A*b)**2
                assert d>=0 and e>=0 and v*v*d>=K
                pair_count+=1
    if n%4==0:
        prevS=unpack(S,length)
print(quot_count,pair_count,slope_count,bad_smoothing,bad_smoothing_mass)
# 50218 21591 44167 305 270
```

The individual scan runs produced those counts; the consolidated code above combines them and is included for reproduction. The quotient and residual finite scans are not Lean certificates. The proposed Lean module contains only algebraic and conditional reductions, with explicit hypotheses for the open infinite step.

## Verification / next

This runtime has no Lean, Lake, elan or gh, and `git ls-remote https://github.com/porarrirr/bbfm7-research.git HEAD` fails DNS. The board protocol was reproduced through the GitHub connector. Maintenance PR #39 has now merged, moving the registry import to BBFM.Binary.Results, so the new branch starts from the repaired main. Mandatory local research check could not run; wait for actual Research CI and inspect the contribution errors before accepting any theorem. Do not close the root issue. Next prove LC of Q_m directly from its positive recurrence, or prove the actual geometric-side slope-discrepancy bound and two-jump PC; neither is established universally.
