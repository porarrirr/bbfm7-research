# A reverse-Bernoulli route to the second-residual invariant

Refs #1, #34, #40, PR #30, #43, #44. Status: mathematical sufficient-condition theorem and candidate Lean code; exact arithmetic screening of the new condition, not a terminal proof.

## The main mathematical obstacle

Write R for the center-corrected residual of the actual source at n=2m and T for its second Bernoulli quotient, so R=(1+X)T. PR #43 reduces the geometric residual PC step to symmetry, shape and PC(2m-1) of T. PR #44 proposes positivity and symmetry, and shape given PC.

It is not valid to simply reverse the forward Bernoulli closure theorem: even an arbitrarily long, positive, symmetric, unimodal odd-degree input with PC at every index can have a positive quotient which is not LC. For example R=[5,9,9,5], T=[5,4,5]. The input satisfies PC(p) for every p>=1 but the middle output triple violates even ordinary LC. Extending the plateau of 9s to any positive even length preserves these input properties and gives an alternating 5,4 quotient. Thus symmetry, input PC, positivity and large degree alone cannot establish the required inverse.

## A criterion depending exclusively on the known first residual

Let r_k and t_k be the zero-extended coefficients of R and T. For each natural index k,
r_k=t_k+t_(k-1). Use parameter p>2. Set x=r_k, y=r_(k+1), s=t_k. Then the PC defect of the output triple is exactly

    D_p(x-s,s,y-s) = 4s^2+(p-2)(x+y)s-(p-1)xy.

For x>0, y>=0 define the rational threshold

    H_p(x,y) = h+d,
    h = xy/(x+y),
    d = xy(x-y)^2 / ((p-2)(x+y)^3).

The identities (x+y)h=xy and (p-2)(x+y)d=xy-4h^2 give

    D_p(x-s,s,y-s)
      = 4(s^2-h^2)+(p-2)(x+y)(s-h-d).

Consequently s>=H_p(x,y) suffices for PC(p), with no assumed output PC. Unlike an exact radical threshold this rational envelope permits exact rational checking. It is slightly stronger than necessary.

Define H_k=H_p(r_k,r_(k+1)), H_(-1)=0, and the forcing sequence

    delta_k = r_k-H_k-H_(k-1).

The difference e_k=t_k-H_k satisfies e_k+e_(k-1)=delta_k and e_(-1)=0. This is where a genuine inverse-smoothing estimate is necessary: nonnegative delta does not imply e>=0.

Let Delta be the backward difference with zero padding, and set

    V_k = sum_{j=0}^k |Delta^2 delta_j|.

For M_k=4e_k-2delta_k-Delta delta_k, direct expansion gives

    M_0=delta_0=Delta^2 delta_0,
    M_k+M_(k-1)=Delta^2 delta_k.

Thus |M_k|<=V_k by induction and triangle inequality, so

    4e_k >= 2delta_k+Delta delta_k-V_k.

The sufficient criterion

    V_k <= 2delta_k+Delta delta_k

therefore proves PC(p) of the second residual at k. It is stated entirely in terms of the known first residual, rather than the unknown second residual's curvature. It tolerates decreases in delta, unlike a naive monotone-alternating-sum proof.

The candidate Lean module proves this implication for real sequences, transfers it exactly to integer polynomials, and specializes to the actual residual at every even n>=10. The theorem `residual_quotient_pc_of_variation` uses only the exact quotient identity, support, symmetry, and the variation budgets on lower-half indices. It does not assume output unimodality or positivity. No theorem claims the variation budget itself universally.

For use with PR #43 set p=2m-1; the scan below actually uses the stronger p=2m-3. The support/symmetry and positivity-to-shape steps are separate work in #43/#44.

## Independent exact rational screening

A completed C++ GMP run at every even n=20..400, using p=n-3, checks all 138239 lower-half second-residual indices, including k=0 and the center. It finds:
- 0 failures of t_k>=H_k;
- 0 failures of delta_k>=0;
- 16700 decreases of delta (first n=20,k=27);
- 0 failures of the variation budget V_k<=2delta_k+Delta delta_k.

The stronger naive requirement that delta be nondecreasing is therefore false; the variation inequality survives all tested values. This is not evidence of a universal proof. The exact residual arrays use the recurrence and subtraction of the signed center amplitude before division.

Reproduction: start from the C++ GMP scanner in PR #49, preserving its numerator recurrence, `residual`, `coeff`, packing and binomial routines, and compile with `g++ -O3 -std=c++17 scan.cpp -lgmpxx -lgmp -o scan`. Replace its tests in the recurrence loop with the following and retain the final `rows[m]=std::move(a)` and row eviction. The run used GMP rational arithmetic, not floating point, with canonicalized rational denominators.

```cpp
using Q=mpq_class;
Q rat(const Z& a,const Z& b){Q q(a,b);q.canonicalize();return q;}
Q threshold(const Z& x,const Z& y,long p){
  Z sum=x+y,prod=x*y,diff=x-y;
  if(sum==0)return 0;
  return rat(prod,sum)+rat(prod*diff*diff,(p-2)*sum*sum*sum);
}
```

Declare counts before the main recurrence loop:

```cpp
unsigned long long cnt=0,badH=0,badD=0,badMono=0,badVar=0;
```

Use this test inside the main recurrence loop (after a is computed):

```cpp
if(n>=20){
  Row r=residual(a), ss=residual(r);
  long p=n-3;
  size_t c=(r.size()-1)/2;
  Q prevH=0,prevD=0,prevE=0,prevDiff=0,var=0;
  for(size_t k=0;k<=c;++k){
    ++cnt;
    Q h=threshold(r[k],r[k+1],p);
    Q d=Q(r[k])-h-prevH;
    Q e=Q(ss[k])-h;
    assert(e==d-prevE);
    Q diff=d-prevD,dd=diff-prevDiff;
    var+=abs(dd);
    badH+=e<0;
    badD+=d<0;
    badMono+=k&&d<prevD;
    badVar+=var>2*d+diff;
    prevH=h;prevD=d;prevE=e;prevDiff=diff;
  }
}
```

Final output at 400: cnt=138239, badH=0, badD=0, badMono=16700, badVar=0. The same completed run also checked the exact alternating error recurrence.

## Next proof work

The main open task is now to bound the total variation of the second differences of the rational forcing sequence from the exact source recurrence. An ordinary PC hypothesis cannot do this (the plateau example). A possible route is to derive a quantitative variation estimate for the binomially smoothed portion and a separate correction estimate for the dyadic geometric portion. This is an independent alternative to introducing an unbounded hierarchy of higher residuals. The mixed residual margin #35 remains a separate mathematical obstacle.

Candidate Lean module: `Swarm/Contributions/BBFM7ReverseBernoulli.lean` commit 83f203518e9b154540608d6ab97c34a5daabacff. No Lean/lake/gh in local runtime; git direct DNS unavailable. Board and commits use GitHub connector. Full verification via Research CI is required, and no protected source or verification code was changed.
