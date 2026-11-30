# Paired-kernel slope budget without a lower block-lag estimate

## Status

Independent mathematical derivation and candidate Lean lemmas, not a
terminal proof or refutation. The branch is based on main
076a1cd75734ec8b7b2f9411fd373035d2ce6d27. The exact paired-kernel
identity and Euler equation are from #75; the upper growth mechanism
is from #85. Those two source formalizations are not assumed to be
kernel-certified here. This contribution replaces the lower growth
estimate in #85 by a convolution-stable all-index estimate and
derives a new explicit slope budget including every fixed edge
index eventually, without a minimum index of 512.

## 1. Lower envelope stable under arbitrary nonnegative convolution

For a nonnegative coefficient sequence K define L_d by

    (d-j) K_j <= (j+2) K_(j+1)    for every j >= 0.

If H has nonnegative coefficients, then K*H satisfies L_d.
Indeed for 0<=i<=j,

    (d-j) H_i K_(j-i)
      <= (d-j+i) H_i K_(j-i)
      <= (j-i+2) H_i K_(j-i+1)
      <= (j+2) H_i K_(j-i+1).

Sum and add the nonnegative missing i=j+1 term on the right.
L_d is also preserved by finite addition. There is no log-concavity
hypothesis, support restriction, or asymptotic approximation.

Use n=2m, P_m=numB(2m), Y=1+X^2, Z=(1+X)^2, and the exact
geometric and smoothing summands

    A = jump(m-1) P_(m-1)
    B = Z^m numB(m)(X^2).

As in the two-level expansion of #75, with h=floor(m/2),

    A = Y sum_(0<=r<=h, 2r<m) K_(2r,m-1-2r) D_r,
    D_r = sourceBlock(h,r)(X^2),
    K_(a,s) = Z^a sum_(v=0)^s Z^v Y^(s-v).

All D_r are nonnegative. Every K in this sum has d=n-2.
The identity 2XK=Z^(a+s+1)-Z^a Y^(s+1), differentiated, yields

    (j+2) K_(j+1) - (d+1-j)K_j =
        (s+1)(M_(j+1)-M_j),   M=Z^a Y^s.

Since K_j >= (s+1)M_j >= 0, each K satisfies L_d.
The new convolution lemma therefore proves, at the original
geometric source level, for every t>=1,

    (n-1-t) A_(t-1) <= (t+1) A_t.                (A-low)

In particular, this is unconditional and does not deteriorate
at t=1, unlike the previous lag-based lower estimate. It is a
mathematical source derivation using the exact identities of #75;
its Lean source-level assembly still depends on checking those
identities. The new module lower_mul, lower_add and lower_of_euler
formalizes the generic mechanism independently of #75.

## 2. Upper bounds under the existing doubled-PC induction

Use Growth(q,F): t F_t <= (q+t-1) F_(t-1), t>=1. The argument
in #85 gives PC(p) -> Growth(p+1), product additivity of the
growth parameter, and dyadic refinement transport
Growth(q,Q) -> Growth(s,(1+X)^r Q(X^2)) for s>=r and s+r>=2q.

Under the smaller-index doubled-PC induction, every positive-index
source block F_i (1<=i<=m) has Growth(n,F_i): its lower-scale core
is numB(i) times m-i uniform factors, of parameter m+i, followed
by mask exponent 2i. For the exceptional first pair, write
F_0+F_1=2(1+X+X^2)Q(X^2), with Q the product of m-1 ordinary
uniform factors. Growth(m-1,Q) implies the required bound at
even t=2u by comparing Q_u+Q_(u-1) with Q_(u-1);
at odd t=2u+1 the ratio is at most 1. Thus

    t A_t <= (n+2t) A_(t-1).                      (A-up)

The smoothing upper bound follows from Growth(n,B).
The smoothing lower bound follows by comparing the binomial
coefficients termwise (or differentiating B):

    (n+1-t) B_(t-1) <= t B_t <= (n+t-1) B_(t-1).  (B)

These upper bounds are conditional on the existing strong induction,
not new unconditional claims. The relevant smoothing PC(n-1)
theorem already exists on main. The growth source implementation
in #85 was not yet verified at the inspected head.

## 3. Quantitative slope-proximity region

Put alpha_t=A_t/A_(t-1), beta_t=B_t/B_(t-1) wherever the denominators
are positive. From (A-low), (A-up), (B),

    |t(t+1)(beta_t-alpha_t)| <= n+3t(t+1).

This follows by multiplying the lower and upper ratio bounds by
t or t+1 as appropriate. In particular, no singular term 1/(t-1)
appears. Set

    a=alpha_k, a'=alpha_(k+1), b=beta_k, b'=beta_(k+1),
    e=k(k+1)(b-a), f=(k+1)(k+2)(b'-a'),
    r=(k+1)a, c=k(k+1)(b-b').

The exact normalized target from the integrated doubled-PC
reduction is

    2(b-a)(b'-a') <= a(b-b'),

equivalently 2ef <= (k+2)rc for k>=1.

Assume

    n >= 128(k+2),     n^2 >= 1024(k+2)^3.

The lower envelope gives r>=9n/10. The smoothing PC(n-1)
inequality is b'(b+n-2)<=nb-1, so

    (b-1)^2 <= (b-b')(b+n-2).
    k(b-1) >= 19n/20,
    k(b+n-2) <= n(k+1).

The first bound and n>0 imply b>1 and b-b'>=0.
Multiplication and cancellation give c>=9n/10.
Finally

    2|ef|
      <= 2(n+3k(k+1))(n+3(k+1)(k+2))
       = 2n^2 + 12n(k+1)^2 + 18k(k+1)^2(k+2)
      <= (k+2)n^2 (2/3+12/128+18/1024)
       < (k+2)(9n/10)^2
      <= (k+2)rc.

The rational constant comparison is strict. This proves the
exact cross-product slope inequality

    2(A_(k-1) B_k - B_(k-1) A_k)
     (B_(k+1) A_k - A_(k+1) B_k)
      <= A_k^2 (B_k^2 - B_(k-1) B_(k+1)).

Thus the conditional result covers a growing O(n^(2/3))
edge region including all fixed positive k eventually.
It is not a finite verification or an assertion that the
middle region follows. The new Lean module contains both the
normalized theorem and the unnormalized slope_of_triples.

## 4. Exact integer diagnostic

Independent Python scan using the literal source recurrence:
all coefficient-ratio bounds over the full support for
even n=100,...,512; 451470 A-low checks, 451470 sets of
upper/B checks, and 66 slope checks in the specified region.
No failures. This is only a computational diagnostic, not the
proof of the universal lemmas. Reproducer:

```python
from sys import argv
N=int(argv[1]) if len(argv)>1 else 512
rows=[[1]]
lo=hi=sl=0
for m in range(1,N//2+1):
    n=2*m; L=2*(m&-m); prev,half=rows[-1],rows[m//2]
    mass=L*sum(prev)+(1<<n)*sum(half)
    w=(mass.bit_length()+7)//8
    def pack(a,step=1):
        return int.from_bytes(b''.join(z.to_bytes(w,'little')+
            b'\0'*(w*(step-1)) for z in a),'little')
    def unpack(z,d):
        b=z.to_bytes(d*w,'little')
        return [int.from_bytes(b[i:i+w],'little')
            for i in range(0,len(b),w)]
    a=pack(prev)
    for j in range(L.bit_length()-1): a+=a<<(16*w*(1<<j))
    b=pow(1+(1<<(8*w)),n)*pack(half,2)
    d=n+2*(len(half)-1)+1
    A,B=unpack(a,d),unpack(b,d)
    rows.append([x+y for x,y in zip(A,B)])
    if m<50: continue
    for t in range(1,d):
        assert (n-1-t)*A[t-1] <= (t+1)*A[t]
        lo+=1
        assert t*A[t] <= (n+2*t)*A[t-1]
        assert (n+1-t)*B[t-1] <= t*B[t] <= (n+t-1)*B[t-1]
        hi+=1
    for k in range(1,d//2):
        if n>=128*(k+2) and n*n>=1024*(k+2)**3:
            X=A[k-1]*B[k]-B[k-1]*A[k]
            Y=B[k+1]*A[k]-A[k+1]*B[k]
            rhs=A[k]**2*(B[k]**2-B[k-1]*B[k+1])
            assert 2*X*Y<=rhs
            sl+=1
print(N,lo,hi,sl)
```

Output: 512 451470 451470 66.

## 5. Remaining obligations and verification

* Integrate the exact paired-kernel source identity and the upper
  growth induction after their independent Lean verification.
* Extend the slope argument to the unbounded middle region; the
  absolute adjacent-ratio error estimate above is insufficient there.
* Discharge the separate corrected-residual power-concavity or reverse
  variation hypothesis in the main reduction.
* Audit the new Lean module using the repository CI. This execution
  environment has no lean, lake or gh and direct git DNS fails.
  The candidate is not locally compiled; no kernel-certified theorem,
  terminal proof, or refutation is claimed. Protected files are unchanged.
