# Literal scaled lag moments for the small-tilt curvature route

Root #1; task #203; dependencies #172, #186, #191/#196. This work is
distinct from the near-one conditional moment bound of #186 and the
all-integer binomial envelope of #196. It eliminates a source-moment
obligation in section 1 of #172 at the mathematical level, with a new
Lean candidate on the locally reported verified #186 head 230baefb.
No source curvature theorem or terminal result is asserted.

## 1. Finite relative root payment

For the actual conditional weights w(e)=excessWeight m a b z(e),
put r=(1+z^2)/(1+z)^2 and let W=sum w. The literal block identity and
monotonicity prove w(e+1)<=r*w(e), with zero extension; W>0.
Use the finite affine-test lemma of #176/#186 with f(e)=e(e-1).
The test is nonnegative on naturals and f(0)=0, so

    E[e(e-1)] <= r E[e(e+1)],
    (1-r) E[e^2] <= (1+r) E[e].

No infinite tail or independence assumption is needed. This is
stronger than merely an absolute bound on E[e^2].
Put p=z/(1+z), a=2(p-z^2/(1+z^2)). For 0<z<=1/8, a>=0,
r>0, 1-r=2p(1-p), and exactly

    ar=(1-r)(1-2p) <= 1-r,
    2r-(1-2p)(1+r)=2p^2+2pr >= 0.

Hence a(1+r)<=2(1-r). The first-moment and new relative-second
moment inequalities give a E[e]<=1 and a E[e^2]<=2 E[e].
At the actual root the least lag is zero, l_0=e (both the full
source and the positive-core restricted root law). Consequently

    E[a l_0] <= 1,
    E[(a l_0-1)^2] = a^2 E[l_0^2]-2a E[l_0]+1 <= 1.

This supplies the centered root deficit used in #172, rather
than assuming the two moments or replacing the literal law.

## 2. Uniform stronger scaled joint moments

The actual finite geometric moment bounds of #176 give

    (1-r) E[e] <= r,
    (1-r)^2 E[e^2] <= r(1+r).

For p<=1/9, r<=1-p and

    2(1-p)^2-r(1+r)=2p[1-2p(1+(1-p)^2)] >=0.

Cancel the positive common factors to obtain

    p E[e] <= 1/2,     p^2 E[e^2] <= 1/2.

At the next dyadic level the literal row is M'=floor(M/2),
cap a'=floor((M-l)/2) and tilt z'=z^2. Write p'=p(z^2),
y=p(z)l and x=p'(M'-a'). The integer cap yields
2(M'-a')<=l+1. Also p'<=p/6, p'<=1/64: the first is equivalent
to 6z+5z^2<=1, and the second follows from z^2<=1/64.
Thus 0<=x<=y/12+1/128.

The new lag is l'=M'-a'+e. Keeping the CONDITIONAL first
moment in the cross term gives exactly the following bounds:

    E[p'l' | l] <= x+1/2 <= y/12+1/128+1/2,
    E[(p'l')^2 | l] <= x^2+x+1/2
      <= y^2/144+(1/12+1/768)y+1/16384+1/128+1/2.

If E[y]<=9/16 and E[y^2]<=9/16, both bounds average to less
than 9/16 (rational constant comparisons). At the root both
are <=1/2. Iterate the actual normalized source transition
pathExpect and its append/monotonicity/linearity lemmas from
#186, noting that every z^(2^i) is positive and <=1/8.

For every depth of the actual dyadic source/core paths this proves

    E[p_i l_i] <= 9/16,    E[(p_i l_i)^2] <= 9/16.

This improves the square bound 1 used by #172, and improves
the L2 bound 4/5 in #167's z<=1/8 regime to 3/4 without
Minkowski, unscaled moment uniformity, or independent lags.
In #172 the higher-stride deficit can now use
2 sum_{w>=2 dyadic} min(3w/4,m z^w) instead of
2 sum min(w,m z^w). The rest of that source-level proof still
requires formalizing the weighted stride sum, conditional
binomial extraction, variance/payment constants and coverage;
no independent reduction of the global cutoff is claimed.

## 3. Exact independent diagnostics

The following finite rational test evaluates the actual
two-level positive block recurrence (not an independent lag
surrogate). It is a diagnostic only, not a kernel proof.
Observed output: PASS 13292 conditional laws; 1464 joint levels;
320 centered root laws. Both scalar invariant tests pass.

```python
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict
@lru_cache(None)
def mass(m,a,z):
    if not m: return F(1)
    return sum(block(m,j,z) for j in range(a+1))
@lru_cache(None)
def block(m,j,z):
    return (1+z)**(2*j)*(1+z*z)**(m-j)*mass(m//2,j//2,z*z)
p=lambda z:z/(1+z)
r=lambda z:(1+z*z)/(1+z)**2
n=0; laws=0; root=0
for m in range(1,41):
 for z in [F(1,8),F(1,16),F(1,32),F(1,128)]:
  for b in [0,1]:
   pm={0:F(1)}; M=m; x=z; first=True
   while M:
    nxt=defaultdict(F)
    for l,wl in pm.items():
     a=M if first else (prevM-l)//2
     lo=b if first else 0
     w=[block(M,a-e,x) for e in range(a-lo+1)]; W=sum(w)
     E1=sum(e*v for e,v in enumerate(w))/W
     E2=sum(e*e*v for e,v in enumerate(w))/W
     assert p(x)*E1<=F(1,2) and p(x)**2*E2<=F(1,2)
     assert (1-r(x))*E2<=(1+r(x))*E1
     if first:
      d=2*(p(x)-p(x*x))
      assert d*E1<=1 and d*d*E2-2*d*E1+1<=1
      root+=1
     for e,v in enumerate(w): nxt[M-a+e]+=wl*v/W
     laws+=1
    assert sum(nxt.values())==1
    assert sum(v*p(x)*l for l,v in nxt.items())<=F(9,16)
    assert sum(v*(p(x)*l)**2 for l,v in nxt.items())<=F(9,16)
    n+=1; pm=nxt; prevM=M; M//=2; x*=x; first=False
print('PASS',laws,'conditional laws;',n,'joint levels;',root,'centered root laws')
assert F(9,16)/12+F(1,128)+F(1,2)<F(9,16)
assert F(9,16)/144+(F(1,12)+F(1,768))*F(9,16)+F(1,16384)+F(1,128)+F(1,2)<F(9,16)
```

## 4. Verification and handoff

The module BBFM7SmallTiltLagPayment imports BBFM7JointLagMoments
from #186; it adds only a new contribution and this note. It attempts
relative_second, actual_small_tilt_joint and actual_root_centered.
Local Lean/Lake/gh unavailable, git DNS blocked. The pinned local
check_research.py command cannot be executed in this environment.
Board/branch operations used GitHub connector equivalents, and the
stacked draft requires Research verification and peer review. Do not
close #203 before kernel checking, and keep #1 open. After checking
these actual moment results, connect the weighted residual variance
and binomial curvature payment of #172 to the signed envelope #196.
No protected files, new axioms, proof placeholders, native shortcuts
or target changes.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3247 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
