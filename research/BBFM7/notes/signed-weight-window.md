# Signed dyadic canonical weights: active-window extension

This is a partial result toward BBFM7, not a proof/refutation of the conjecture. It addresses the signed refinement obstruction in #69 (and the canonical triangular basis in issue comment 7276116946). The companion Lean module is `Swarm/Contributions/BBFM7SignedWeightWindow.lean`. The Lean code is a candidate pending pinned-toolchain kernel verification.

## 1. Exact normalization and extension theorem

Use the convention of #69:
```text
D_p(i,j) = p*(f(i+1)*f(j)-f(i)*f(j+1))
           -(j-i)*(f(i+1)-f(i))*(f(j+1)-f(j))
E_ab = D_p(a-1,b)
```

If q(a,d) is the coefficient of f_a*f_(a+d) in a quadratic Q, its unique canonical expansion in the E_ab basis satisfies
```text
(p+d+1) w(a,d) = q(a,d) + d*(w(a,d-1)+w(a+1,d-1))
                 +(p-d+1)*w(a+1,d-2).
```
Terms with negative d are absent. The negative last factor at d>p+1 prevents direct positivity induction.

For p>=0 define positive s_0=p+1 and s_(d+1)=s_d*(p+d+2)/(d+1). For integral p, s_d=(p+d+1)*binom(p+d,d). Set
```text
u(a,d) = s_d*w(a,d)
Q(a,d) = s_d*q(a,d)/(p+d+1)
g(d) = p*(p+1)/((d+2)*(d+1)).
```
Then the exact recurrence is
```text
u(a,0) = Q(a,0)
u(a,1) = Q(a,1)+u(a,0)+u(a+1,0)
u(a,d+2) = Q(a,d+2)+u(a,d+1)+u(a+1,d+1)
           -u(a+1,d)+g(d)*u(a+1,d).
```
The gain g(d) is nonnegative at every gap, even where p-d+1 is negative.

Suppose q(a,d)=0 unless [a,a+d] lies entirely in [l,r]. Suppose w>=0 on intervals contained in [l,r]. Then w>=0 on **every** interval. Indeed, simultaneously induct on d:
* u(a,d)>=0 for every a;
* if a<l, u(a,d+1)>=u(a+1,d);
* if a+d+1>r, u(a,d+1)>=u(a,d).

The base follows from the first two recurrence equations. For d+2 outside the window to the left, the difference from u(a+1,d+1) is u(a,d+1)-u(a+1,d)+g(d)*u(a+1,d)>=0. To the right, the difference from u(a,d+1) is u(a+1,d+1)-u(a+1,d)+g(d)*u(a+1,d)>=0. The two extension inequalities give nonnegativity outside; inside it is assumed. Scaling back proves the theorem.

This removes the entire unbounded-gap region without estimating individual cancellations. The same induction with nonnegative forcing gives positivity of the inverse triangular recurrence (a Green function), though folded q itself need not be nonnegative.

## 2. Specialization to reflected dyadic refinement

Let r=p+1, D=2c-1 or 2c, and let b(t)=binom(r,t) extended by zero. The signed/clipped refinement rows are
```text
K(s,i) = b(s-2i)-b(s-2(D-i))
         if 0<=i, 2i<D, 2s<2D+r, else 0.
A_i=K(k-1,i), B_i=K(k,i), C_i=K(k+1,i).
Q=(p+1)(sum B_i*f_i)^2
   -(sum B_i*f_i)(sum (A_i+C_i)*f_i)
   -(p-1)(sum A_i*f_i)(sum C_i*f_i).
```
On the lower half, x=s-2i>y=s-2(D-i) and x+y=2s-2D<r. Consequently if x is outside [0,r], y<0 too. All three rows vanish outside
```text
l = max(0, floor((k-r)/2))
u = min(c-1, floor((k+1)/2)).
```
Thus the monomial forcing q is supported on pairs in this single window, whose size is at most floor((r+2)/2)+1. By the extension theorem it is sufficient to establish nonnegativity of the canonical weights for intervals contained in this window. Crucially this no longer depends on the degree of the input or the total size of the triangle.

Each weight depends only on forcing on subintervals of its own interval. For fixed integral p the overlap-region tests can therefore be reduced to one sufficiently long representative, c=p+3, both parities D=2c-1,2c, and the translated contact indices. Smaller c truncates the left window, which cannot change the coefficients on surviving subintervals; larger c adds only zero-forcing intervals. Outside overlap, the unreflected kernel result applies (the general unsigned coefficient argument is in PR #71; it is not a new result of this note). When the middle row is clipped to zero, the right row is zero too and the defect vanishes.

## 3. Two earliest negative contacts

Before the earliest negative input, the folded kernel agrees with the ordinary refinement. For a nonnegative first negative-input magnitude x, at the first contact only C is replaced by C-x. The power defect increases by
```text
x*(B+(p-1)*A).
```
At the second contact the changes are B -> B-x and C -> C-(p+1)*x. The quadratic terms in x cancel and the increase equals
```text
x*(C-(p+1)*B+p^2*A).
```
The latter is nonnegative using the existing even-refinement growth bound (see protected `BBFM/Binary/RefinementExtremal.lean`, `lower_refinement_growth`) on the unsigned preceding terms. The companion file formalizes these algebraic inequalities. To apply them to the actual signed convolution, the indexing and the preceding unsigned PC hypotheses still need to be connected; the general overlap region remains open.

A naive stronger comparison with the sum of unsigned canonical weights is **false**: p=8, r=9, c=1, D=1, k=4. The unsigned, reflected and folded row triples are respectively (84,126,126), (9,36,84), (75,90,42). Their canonical diagonal weights are respectively 4704, 336, 4480. Thus folded positivity holds in this example but folded >= unsigned+reflected is false (even folded >= unsigned is false).

## 4. Reproducible exact integer scan

This checks the *active* weights, not the original conjecture. The integer scaling is T_d=(p+d+1)!/p!, so z_d=T_d*w_d, and positivity is equivalent. The computation uses unbounded Python integers, never floats.

```python
from math import comb
import sys
limit = int(sys.argv[1]) if len(sys.argv)>1 else 128
count = forms = 0
for p in range(1,limit+1):
    r=p+1
    mask=[comb(r,t) for t in range(r+1)]
    c=p+3
    def W(t):
        return mask[t] if 0<=t<=r else 0
    for D in (2*c-1,2*c):
        for k in range(D if D%2 else D+1,D+(r-1)//2+1):
            l=max(0,(k-r)//2)
            u=min(c-1,(k+1)//2)
            def K(s,i):
                return W(s-2*i)-W(s-2*(D-i)) if 2*s<2*D+r else 0
            A,B,C=([K(s,i) for i in range(l,u+1)] for s in (k-1,k,k+1))
            n=len(B)
            def q(a,b):
                return r*B[a]*B[b]-B[a]*(A[b]+C[b])-(p-1)*A[a]*C[b]
            prev2=[]; prev=[]; scale=1
            for d in range(n):
                if d: scale*=p+d
                cur=[]
                for a in range(n-d):
                    b=a+d
                    qab=q(a,b)+(q(b,a) if d else 0)
                    z=qab*scale
                    if d: z+=d*(prev[a]+prev[a+1])
                    if d>1: z+=(p-d+1)*(p+d)*prev2[a+1]
                    if z<0:
                        print('FAIL',p,D,k,l+a,l+b,z,flush=True)
                        sys.exit(1)
                    cur.append(z); count+=1
                prev2,prev=prev,cur
            forms+=1
    if p%32==0: print(p,forms,count,flush=True)
print('PASS',limit,forms,count,flush=True)
```

Observed output at limit=160:
```text
32 544 27728
64 2112 370208
96 4704 1760624
128 8320 5390912
160 12960 12911760
PASS 160 12960 12911760
```

This gives evidence for the remaining all-p binomial inequality on 12,960 active forms / 12,911,760 weights, with no negative weight. It does not prove the unbounded p case or the full signed refinement theorem in Lean.

## 5. Remaining obligations

* Prove the active canonical weights nonnegative for all p in the reflected overlap region. The normalized recurrence and the finite mask structure are available; numerical evidence is not a theorem. Do not assume the false unsigned dominance inequality.
* Integrate the canonical quadratic expansion with the nonlocal PC defect theorem and the full signed refinement lemma. The latter must then be connected to the BBFM-specific mixed term and central corrections.
* Run the repository's pinned Lean toolchain and Research check, then obtain peer review. The session environment had no Lean, lake or gh executable and no network access from its container. The issue claim and Git commits used the GitHub API; no protected files were edited. No kernel-verified claim is made here.
