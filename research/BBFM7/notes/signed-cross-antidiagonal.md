# Alternative signed refinement: the anti-diagonal slope invariant

Companion to signed-weight-window.md and #69. The new Lean candidate is `Swarm/Contributions/BBFM7SignedCross.lean`; no pinned-toolchain verification is claimed yet.

For a positive lower slope f extended by zero, set g(i)=f(i)-f(D-i). For an ordinary cross-center pair i<j put t=D-1-j. The exact signed nonlocal defect is
```text
D_p(g;i,j) = p*(f_i*f_t-f_(i+1)*f_(t+1))
             -(j-i)*(f_(i+1)-f_i)*(f_(t+1)-f_t).
```
Whenever a binomial wedge of order p is positive, its positive-product entries imply 2*(j-i)<=p+1. Thus j-i<=p for p>=1, and i+t>=D-1-floor((p+1)/2). If f_i*f_t>=f_(i+1)*f_(t+1), the cross defect is nonnegative:
- Oppositely signed differences make the second term nonnegative.
- If both differences are nonnegative, their product must be zero by the product inequality and nonnegativity of f.
- If both differences are nonpositive, f_i*f_t-f_(i+1)*f_(t+1) is at least their product; p>=j-i suffices.

For positive support [0,M], descending adjacent ratios in the cross-product sense propagate the product inequality from the single anti-diagonal i+t=H to every i+t>=H, provided H>=M. Take i0=H-t<=i. The ordered-ratio inequality and the product inequality at (i0,t) give the new one by cancellation of f_i0>0. Here H=D-1-floor((p+1)/2).

For odd D, the pair containing the single central bridge g_i=A, g_(i+1)=-A also needs attention. Against the negative side with g_j=-b and g_(j+1)=-a its defect is
```text
A*[p*(a+b)+2*(j-i)*(b-a)].
```
The local PC inequality with positive next coefficient b gives a<=(p+1)*b. Together with 2*(j-i)<=p+1 this makes the expression nonnegative: if b>=a immediate; otherwise bound it below by A*((2p+1)*b-a). Reflection gives the other bridge orientation. Same-side pairs use the ordinary nonlocal PC argument of #71. The clipped last positive output, zero-boundary cases and integration into the exact dyadic formula still need explicit proof.

Hence the actual-source ordinary signed cross-center obstruction reduces to one anti-diagonal product invariant, plus ordinary PC and endpoint handling. This is distinct from universal canonical-weight positivity; no implication from ordinary PC alone is asserted.

## Exact recurrence scan

This checks actual lower slopes and alternating-division residual lower slopes for even n=20..400. There are 20,055 and 19,864 comparisons, respectively, all strict. The residual coefficients are formed below the center by R_i=P_i-R_(i-1). This is finite evidence, not an all-n proof.

```python
from math import comb
rows=[[1]]
counts=[0,0]; strict=[0,0]
for m in range(1,201):
    n=2*m; q=2*(m&-m)
    prev,half=rows[-1],rows[m//2]
    L=2*len(half)-1+n
    a=[0]*L; B=[0]*L
    for i,v in enumerate(prev):
        for j in range(q): a[i+2*j]+=v
    mask=[comb(n,j) for j in range(n+1)]
    for i,v in enumerate(half):
        for j,w in enumerate(mask): B[2*i+j]+=v*w
    row=[x+y for x,y in zip(a,B)]; rows.append(row)
    if n<20: continue
    C=len(row)//2
    R=[]; v=0
    for x in row[:C]: v=x-v; R.append(v)
    for typ,(P,p,N,D) in enumerate(((row,n-2,C,2*C+1),(R,n-3,C-1,2*C))):
        f=[P[i]-(P[i-1] if i else 0) for i in range(N+1)]+[0]
        assert min(f[:-1])>0
        H=D-1-(p+1)//2
        for i in range(max(0,H-N),min(N,H)+1):
            j=H-i; counts[typ]+=1
            h=f[i]*f[j]-f[i+1]*f[j+1]
            assert h>=0,(n,typ,i,j)
            strict[typ]+=h>0
print(counts,strict)
# [20055, 19864] [20055, 19864]
```

Remaining: prove the anti-diagonal invariant by a source-specific induction or close the universal active-weight route; handle endpoint clipping and connect the resulting signed refinement to the mixed and central terms. Neither route is a terminal proof of BBFM7.
