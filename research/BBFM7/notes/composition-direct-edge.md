# Composition-count and all-slice direct-source edge

Root #1; #288, #291, #293, #280/#286, #166/#294. Claim 7298121655.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. This is a new mathematical proof candidate with exact rational verification, NOT a verified source theorem. No dependency on the failing scope check of #291 or pending #293.

## 1. Replace the word bound by the composition bound

Let P_m=numB(2m), H_{s,l}=[X^l](tailHalf(m,s)*numB(s)), and w(s)=b(s).
The actual source decomposition and constant coefficient are as in #291:
P_m[r]=sum_{s=0..m, 0<=2l<=r} H_{s,l} choose(2s,r-2l),
H_{s,0}=w(s). Complete each partition polynomial of numB(s) to s columns
of ordinary uniforms by multiplying with the nonnegative complement
having constant coefficient one (the binary product identity in #291).
The tailHalf factor already consists of m-s ordinary uniform columns.
Each coefficient of each column is either zero or one; therefore the
coefficient of degree l is bounded by the number of weak compositions
of l into m parts, not the number m^l of words of length l. Summing the
partition terms proves the sharper literal majorant

    0 <= H_{s,l} <= w(s) C(m+l-1,l).

This is uniform in s and l. The new Lean candidates append_column and
columns_bound prove the generic polynomial product bound using
Nat.multichoose and the exact hockey-stick identity. The specialization
to the literal partition and tailHalf products is still to be formalized.

## 2. Exact slice weights, uniform in all larger rows

L_r=sum_s w(s) choose(2s,r). For r<=k+1<=2m, L_r>0.
As in #291 and #232, monotone w and translation give the gap D=m-s,
under leading degree r, E[D/m]<=1/(r+1) and E[(D/m)^2]<=2/((r+1)(r+2)).
For r=0 the first bound is trivial, the second also trivial; monotonicity
of w gives the stronger E[D/m]<=1/2 for the first forward ratio.
Consequently L_(r-1)/L_r <= rho_m(r), where

    rho_m(1)=1/m,
    rho_m(r)=r^2/((r-1)*(2m-r)) for r>=2.

Do not replace all these ratios by their maximum at k+1. Define

    S_m(r,0)=1
    S_m(r,l+1)=S_m(r,l)*(m+l)/(l+1)*rho_m(r-2l)*rho_m(r-2l-1).

Only evaluate this recurrence for 2l<=r. For each slice,
C(m+l-1,l)*L_(r-2l)/L_r <= S_m(r,l).
For every m>=m0 and r<=k+1<2m0, S_m(r,l)<=S_m0(r,l):
write rho_m(t)=c_t/(m*d_t(m)), where c_1=d_1=1 and
c_t=t^2/(t-1), d_t(m)=2-t/m for t>=2. Each recurrence multiplier equals

    c_t*c_(t-1)/(l+1) * (1+l/m)/(m*d_t(m)*d_(t-1)(m)).

All factors are positive; the numerator (1+l/m) decreases and each
denominator factor increases as m increases. Hence all multipliers are
nonincreasing and the claimed uniform comparison follows by induction.
This avoids taking a geometric infinite tail or charging the largest
degree ratio to every slice.

## 3. Improve the mean without assuming slice monotonicity

Use the actual joint probability at degree k-1, with h=k-2l>=1,
d=D/m, and U=(k/h)*(1-d-(h-1)/(2m)).
The coefficient recurrence gives P_m[k]>=P_m[k-1]*(2m/k)*E[U].
The second forward ratio is at most (2m/k)^2*k/(k+1)*U^2.
Terms outside binomial support are zero. At k+1 only the new slice
l=floor((k+1)/2) is possible; it costs at most
(2m/k)^2*P_m[k-1]*B, with B=S_m0(k+1,floor((k+1)/2)), because
L_(k+1)<=(2m/k)^2*L_(k-1).

For a=(k-1)/(2m0), pointwise

    U = 1 + 2l/h - (k/h)*d - k*(h-1)/(2m*h)
      >= 1 - a - (k/h)*d.

Indeed k*(h-1)/h <= k-1 since h<=k. Bound the last
deficit using the literal composition majorant and the leading
distribution's first moment at degree h-1. For each l,

    E[(k/h)*d ; slice l] <= S_m0(k-1,l)*k/h^2.

Here the denominator is P_m[k-1]>=L_(k-1); we bound the unnormalized
slice by C(m+l-1,l) times the leading mass, so we do NOT assume that the
actual H_{s,l} are monotone. This gives

    E[U] >= A = 1-a-sum_l S_m0(k-1,l)*k/h^2.

This replaces the earlier leading-slice-only lower bound by a charge
to every actual occupied slice. The candidate mean_of_deficits captures
the finite unnormalized sum inequality.

For the variance, use Var U<=E[(U-1)^2], drop the nonpositive cross term
between 2l/k and d+(h-1)/(2m), and dominate each slice's first/second
gap moments by the composition envelope. Then

    Var U <= W =
      sum_{l=0..floor((k-1)/2)}
      S_m0(k-1,l) *
      [2/(h(h+1))+2a/h+a^2+4l^2/k^2]/(1-2l/k)^2.

No independence, previous-row LC, numerical approximation, or
monotonicity of the higher slices is used. As in #291, combine the two
forward coefficient bounds and the new-slice payment to obtain

    1-P_m[k-1]*P_m[k+1]/P_m[k]^2
       >= [1-(kW+(k+1)B)/A^2]/(k+1).

For A>0 and kW+(k+1)B <= (31/32)A^2, the normalized margin is
at least 1/(32(k+1)).

## 4. Exact scalar checks and endpoint consequence

Independent Python Fraction checks (no float used for acceptance):

```python
from fractions import Fraction as Q
from math import comb
def rho(m,r):
    assert 1<=r<2*m
    return Q(1,m) if r==1 else Q(r*r,(r-1)*(2*m-r))
def weights(m,r):
    v=[Q(1)]
    for l in range(1,r//2+1):
        v.append(v[-1]*Q(m+l-1,l)*rho(m,r-2*l+2)*rho(m,r-2*l+1))
        # Independently identify the exact recurrence with the product.
        p=Q(comb(m+l-1,l))
        for j in range(r-2*l+1,r+1):
            p*=rho(m,j)
        assert p==v[-1]
    return v
for m,K in [(512,39),(1024,63),(2048,99)]:
    out=[]
    for k in range(4,K+1):
        a=Q(k-1,2*m);s=weights(m,k-1);B=weights(m,k+1)[-1]
        A=1-a-sum(s[l]*Q(k,(k-2*l)**2) for l in range(len(s)))
        W=sum(s[l]*(Q(2,(k-2*l)*(k-2*l+1))+2*a/(k-2*l)+a*a+
                     Q(4*l*l,k*k))/(1-Q(2*l,k))**2 for l in range(len(s)))
        assert A>0 and k*W+(k+1)*B<=Q(31,32)*A*A
        out.append((1-(k*W+(k+1)*B)/(A*A),k))
    print(m,K,len(out),float(min(out)[0]),min(out)[1])
```

The exact scalar budgets pass for m0=512, k=4..39 (36 checks, min
eta approximately 0.0772766); m0=1024, k=4..63 (60, min 0.0672047);
and m0=2048, k=4..99 (96, min 0.0582917). This expands the previous
m>=2048 edge through k=53. The numbers are bounds on a sufficient
scalar criterion, not observed coefficients.

For the shifted saddle endpoint, mu(z)-1<=2N/(1-N/m0)-1 at z=N/m
as in #291. The exact comparisons give <40 at (m0,N)=(512,19),
<64 at (1024,31), and <100 at (2048,49). Thus the proposed outer
saddle need only start at these N values IF its own curvature
certificate and coverage are established at the corresponding row
cutoff. The 512/1024 cuts do not yet have complete shoulder, central,
or finite replay coverage.

## Verification and next steps

- The mathematical source proof above has not been fully formalized.
- New module BBFM7CompositionEdge.lean contains the reusable composition
  product and mean inequalities, exact recursive rational budget, and
  closed kernel-decision candidates for 192 bounded scalar cases.
  Local Lean/Lake/gh are absent and git DNS failed. The required
  check_research.py could not run; pinned CI is necessary. No claim
  that the new module elaborates or that the scalar cases pass Lean CI.
- Complete the literal column completion specialization and the
  degree-specific slice/deficit transport, using the existing #232
  gap moment and #293 joint ratio formalization after verification.
  Test direct-source analytic curvature/overlaps at the lower row
  cutoffs. Do not merge or close #288/#1 on these partial results.
