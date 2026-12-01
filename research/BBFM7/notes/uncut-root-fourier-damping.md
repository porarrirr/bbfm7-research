# Uncut root Fourier damping by weighted-prefix induction

Refs #1, #143 (F3), #200, #206, #282, #295, #302.
Independent mathematical improvement and Lean candidate; not a certified
outer curvature theorem. Stacked on CI-successful #295 head
b8575b7f542003ede7fa0ede1f9fd3e5aff8f933 (Research verification success).

## Exact finite prefix inequality (no rare-path cutoff)

Let f_i be the actual positive real-tilted root term for j=lo+i, including
the full downstream completion and q deleted unit bits, q<=2 lo, lo=0 or 1.
Write W_k=sum_{i<k} f_i. By applying the exact conditional_lag_tail theorem
to *each* truncated root cap a=lo+k, h=1, and using real_cut_mass (the
same positive rootBase for every cap), W_k <= r W_(k+1) for k<=m-lo,
where r=(1+z^2)/(1+z)^2=1-2v and v=z/(1+z)^2. W_0=0.
No independence of lags, no preceding-row LC, no external certificate.

For 0<=b<=1 and C>=1 satisfying b+(C-b)r<=Cb, prove by induction

    sum_{i=0}^n b^i f_i <= C b^n W_(n+1).

At n=0 this is immediate; the induction step has upper bound

    b^n [b W_(n+2)+(C-b) W_(n+1)]
    <= b^n [b+(C-b)r] W_(n+2) <= C b^(n+1) W_(n+2).

This exact prefix recursion avoids division by b-r, reverse indexing,
infinite geometric sums, and good/bad path splitting.

For any z>=0, v<=1/4. Choose 0<=M<=3/2, b=1-v M, C=1+2M.
Then Cb-b-(C-b)r = v M (3-2M+2v)>=0. For t on |t|=z, impose
M z <= 2(z-Re t); the exact unit-factor square gives
|1+t|^2 <= b (1+z)^2. As 2j-q>=2i and sqrt(b)<=1, each literal
complex root term is <=b^i f_i in modulus. Every downstream factor is
handled by the already checked norm_eval_paths_le and term_norm_bound.

Thus for the actual source and root-deleted polynomial family F,

    |F(t)| <= (1+2M)(1-v M)^(m-lo) F(z).                  (U)

If m v>=36, then lo*v+2<=m v/16 because lo<=1 and v<=1/4.
Using 1+x<=exp(x) twice, (U) improves to

    |F(t)| <= exp(-(15/16)m v M) F(z).                    (E)

Both bounds allow arbitrary depth. The full source specializes using
family_source and paths_eq_numB (m<2^(d+1)); once-core/core use their
exact existing family identities. The estimates are unconditional for
these positive polynomials, not a signed surrogate.

## Application A: upper high arc

For m>=2048, 0<=lambda<=1/4 and 1/2<=theta<=pi,
z=exp(-lambda)>=3/4, z<=1, v>=6/25. The latter follows from
25z-6(1+z)^2=(3z-2)(3-2z)>=0.
The sine Taylor lower bound at 1/4 gives cos(theta)<=8/9.
Choose M=2/9. Since m v>=36, (E) gives

    |F(exp(-lambda+i theta))| <= exp(-m/20) F(z).

This improves the upper-arc bound 2 exp(-m/30) in #282, removing
the additive bad-root term. It does NOT replace #282's separate
middle-arc bound for 1/4<=theta<1/2. The previous middle-arc bound
remains usable. The old whole-high-arc result is not claimed to have
exponent 1/20 across the middle arc.

## Application B: large-tilt Gaussian damping

For 0<z<=3/8, N=m z>=72, v>=z/2 and m v>=36.
For 0<=theta<=pi, theta^2<10; sin(theta/2)>=theta/4 by the cubic
lower Taylor bound (theta*(3-theta^2/4)>=0).
Consequently 2(1-cos theta)>=theta^2/4>=(3/20)theta^2.
Choose M=(3/20)theta^2 (<=3/2). Equation (E) now implies

    |F(z exp(i theta))|/F(z) <= exp(-N theta^2/16),

because (15/16)*(1/2)*(3/20)=45/640>1/16.
The Lean candidate uses theta>=0, theta^2<=10 and the exact complex
real-part identity as explicit inputs; no numeric sin/cos oracle.
For the reference variance V<=5N in the large-tilt regime of #143/#236,
s=theta sqrt(V), the same inequality is <=exp(-s^2/80).
This removes the additive exp(-N/4) in #143 (F3) over the entire
lattice arc, by applying the estimate directly to the literal family.

This is a full-family high-frequency/whole-arc modulus bound. It does
not automatically bound the conditional bad-event restricted transform
in the good-path comparison in #143: that restricted law must still
be estimated separately or the proof reorganized (e.g. via #302).
Nor does modulus suppression alone imply positive signed curvature.
The shifted Gaussian comparison, integration and remaining outer
continuous parameter acceptance must still be connected.

## Exact diagnostic

Run this independent finite rational check with Python 3:

```python
from fractions import Fraction as Q
from functools import lru_cache
P=W=0
for z in map(Q,['1/64','1/8','1/3','3/4','1']):
 @lru_cache(None)
 def r(w):return (1+z**(2*w))/(1+z**w)**2
 @lru_cache(None)
 def mass(d,m,a,w):
  if not d:return Q(1)
  return sum(r(w)**(m-j)*mass(d-1,m//2,j//2,2*w) for j in range(a+1))
 v=z/(1+z)**2
 assert r(1)==1-2*v
 for m in range(1,25):
  d=m.bit_length()-1
  for lo in (0,1):
   f=[r(1)**(m-j)*mass(d,m//2,j//2,2) for j in range(lo,m+1)]
   n=len(f)-1;w=Q(0)
   for a in f:
    assert w<=r(1)*(w+a);w+=a;P+=1
   for M in map(Q,['0','1/10','2/9','1/2','1','3/2']):
    b=1-v*M;C=1+2*M
    assert b+(C-b)*r(1)<=C*b
    assert sum(b**i*x for i,x in enumerate(f))<=C*b**n*w
    W+=1
assert 36==16*(2+Q(1,4))
assert Q(15,16)*Q(6,25)*Q(2,9)==Q(1,20)
assert Q(15,16)*Q(1,2)*Q(3,20)>=Q(1,16)
assert Q(95,384)**2*2>=Q(1,9)
print('PASS exact actual-prefix inequalities:',P,'weighted comparisons:',W,'scalar checks: 4')
```

Executed: PASS exact actual-prefix inequalities: 3120 weighted
comparisons: 1440 scalar checks: 4. These finite diagnostics do not
substitute for the uniform proof or the Lean kernel.

## Verification boundary

Local lean/lake/gh unavailable, and git ls-remote failed DNS.
Connector-equivalent claim, branch and commits; mandatory local pinned
check unavailable. New Lean module BBFM7UncutRootDamping has candidate
theorems weighted_prefix, root_prefix_ratio, family_uncut,
family_uncut_exp, source_upper_arc, family_upper_frequency and
family_quadratic_decay. No protected or existing files modified relative
to #295; no new axioms, placeholders or native proof shortcuts.
Keep #200 and root #1 open until the actual obligations are discharged.
Request pinned Research verification on the draft and independent
review of the mathematics, then attach the bound to the outer Fourier
integral. No terminal result claimed.
