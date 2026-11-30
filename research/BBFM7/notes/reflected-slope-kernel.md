# Reflected lower-slope kernel

Refs #55 and #1; complements PR #59. This is not a terminal result.

## Structural closure

For a symmetric unimodal polynomial of degree d, write g(k)=a(k)-a(k-1).
Then g(d+1-k)=-g(k). Put D=d+1 and f(k)=g(k) if 2k<D, zero otherwise.
Thus g(k)=f(k)-f(D-k).

Convolution with a uniform polynomial of length L gives a first difference
equal to the sum of g on [k-L+1,k]. On the strictly positive half of the
output, reflection cancels the overlap of the positive and negative
intervals. The surviving sum is exactly

    w(k) = sum_{j=0}^{min(L,max(0,D+L-1-2k))-1} f(k-L+1+j).

This formula also equals the zero-truncated output outside its lower half.
Its interval slides with constant length before the original center,
then shrinks from both ends by one point per step. There is no oscillatory
central sign term in this uniform-convolution formula.

Assume f is nonnegative and has the adjacent-ratio cross inequality
f(i) f(j+1) <= f(i+1) f(j) whenever i<=j. For strictly positive contiguous
support this follows from local LC by the protected TP2 theorem.

For sliding intervals A,B,C of length N starting at x,x+1,x+2, respectively,
let a=f(x), b=f(x+1), c=f(x+N), e=f(x+N+1).
A+c=a+B and B+e=b+C.
Sum the cross inequalities to get A e <= B c and a B <= b A. Then

    AC-B² = (A e-B c) + (a B-b A) <= 0.

For shrinking intervals of lengths N+4,N+2,N, put
a=f(x), b=f(x+N+3), c=f(x+1), e=f(x+N+2).
Then A=B+a+b, C=B-c-e, and summing the cross inequalities yields
a C <= c B, b C <= e B. Thus

    AC-B² = (a C-c B) + (b C-e B) <= 0.

At the transition, one outside interval is a shortened version of
the sliding or shrinking interval, so nonnegativity gives the requisite
comparison. If the right interval is empty its product is zero.
This establishes the all-integer-index folded LC inequality.

The candidate theorem `uniform_lowerSlope_lc` formalizes the preservation
statement. `geometric_slope_lc_below` applies it to the actual recurrence
summand jump(m)*numB(2m) for m>=49 below the signed correction: the required
input is Cross of the previous residual's truncated first differences.
No conditional assumption is introduced into the protected files.

## Quantitative shrinking budget

For p>=1, suppose f satisfies PC(p) at all integer indices, is nonnegative,
and satisfies the same adjacent-ratio cross condition. If a=f(x)>b=f(x+1),
the candidate `descending_budget` proves, for every finite N,

    (p+1)(a-b) sum_{i=1}^{N} f(x+i) <= p a b.

This is the finite reverse-prefix potential bound with no assumption that
the sum reaches the rightmost support. Proof: if b=0 the cross inequality
forces all later terms to vanish; otherwise c=f(x+2)<b. Induct using
the bound at b,c and the polynomial identity

    p a b (b-c) - p b c (a-b) - (p+1)b(a-b)(b-c)
      = b [p(b²-ac) - (b-a)(c-b)].

The right side is nonnegative by PC. Multiplying the induction inequality
by a-b and cancelling b-c gives the claim.

For the shrinking intervals above, a*b<=c*e, so at most one of a>c,
b>e can occur. If b<=e, the one-sided bound on a,c gives
(p+1)B(a-c)<=p a c (trivial if a<=c); then

    (p+1)B(c+e-a-b)+p(a+b)(c+e) >= 0,

which is exactly PC(p+1) for the shrinking triple. The other case follows
by reversal. Candidate Lean endpoint `shrinking_pc` in the second module.
This handles the full shrinking region with widths at least two.

The third module `BBFM7ReflectedSlopePC.lean` extends the candidate to
all translating and clipped windows. If a translating triple is not
ordinarily concave, its right endpoint increase exceeds its left endpoint
increase. Reflect if necessary to make the right endpoint strictly increase.
If the first interior input is zero, the preceding input is also zero by
Cross, and the reverse-prefix budget above applies. Otherwise Cross and
strict increase at the right force every input in the finite window to
increase strictly; the protected `increasing_window_powerConcave` theorem
then applies. The width-one boundary follows by expanding PC at the lone
middle input: the sum of its two neighbors times the middle input is at
most (p+1) times the square of that input. Shortening either outside
window weakens PC for nonnegative coefficients and p>=1. The candidate
endpoints are `folded_pc`, `uniform_lowerSlope_pc` and the actual source
`geometric_slope_pc_below`.

## Exact arithmetic diagnostics

Full source and residual first-difference summands were tested separately
on even n=20..384, on all positive lower-half interior slope triples.
252177 triples total, zero violations of nonnegativity, individual LC,
mixed LC, individual PC, mixed PC, or full-sum LC/PC on these ranges.

A larger truncated scan with even n=100..20000, k=1..39, tests 776178
triples across both source and residual. Mixed PC fails for the source
and residual first differences first at n=4916,k=14 in this rectangle
(171279 source failures, 171295 residual failures).
All the other listed inequalities, including mixed LC and full-sum PC,
passed. This rules out using independent nonnegative mixed PC at the
original parameters as the universal induction step. It is not a
counterexample to BBFM7.

Reproduction of both scans (Python arbitrary precision integers):

```python
from math import comb

def step(m, prev, half, K=None):
    n=2*m
    q=2*(m&-m)
    if K is None:
        A=[0]*(len(prev)+2*(q-1))
        B=[0]*(2*len(half)-1+n)
        assert len(A)==len(B)
        for i,x in enumerate(prev):
            for j in range(q): A[i+2*j]+=x
        mask=[comb(n,j) for j in range(n+1)]
        for i,x in enumerate(half):
            for j,y in enumerate(mask): B[2*i+j]+=x*y
    else:
        mask=[comb(n,j) for j in range(K+1)]
        A=[sum(prev[k-2*j] for j in range(min(q,k//2+1)))
           for k in range(K+1)]
        B=[sum(half[j]*mask[k-2*j] for j in range(k//2+1))
           for k in range(K+1)]
    return A,B,[a+b for a,b in zip(A,B)]

def residual_full(A):
    c=len(A)//2
    amp=sum((-1)**i*x for i,x in enumerate(A))
    A=A.copy()
    A[c]-=(-1)**c*amp
    out=[]; x=0
    for y in A[:-1]:
        x=y-x; out.append(x)
    assert A[-1]==x
    return out

def residual_truncated(A):
    out=[]; x=0
    for y in A:
        x=y-x; out.append(x)
    return out

def slopes(A, kind, K):
    if K is None:
        stop=len(A)//2+(kind=="source")
    else:
        stop=len(A)
    return [A[0]]+[A[i]-A[i-1] for i in range(1,stop)]

def scan(N, K=None):
    rows=[[1] if K is None else [1]+[0]*K]
    counts={}; witness={}; total=0
    for m in range(1,N//2+1):
        n=2*m
        A,B,C=step(m,rows[-1],rows[m//2],K)
        rows.append(C)
        if n<(20 if K is None else max(100,2*K)): continue
        for kind in ("source","residual"):
            if kind=="residual":
                R=residual_full if K is None else residual_truncated
                A,B=R(A),R(B)
            U,V=slopes(A,kind,K),slopes(B,kind,K)
            p=n-(2 if kind=="source" else 3)
            for k in range(1,len(U)-1):
                a,b,c=U[k-1:k+2]; x,y,z=V[k-1:k+2]
                tests={
                    "negative": min(a,b,c,x,y,z)<0,
                    "geoLC": a*c>b*b,
                    "smoothLC": x*z>y*y,
                    "mixedLC": a*z+c*x>2*b*y,
                    "geoPC": (b-a)*(c-b)>p*(b*b-a*c),
                    "smoothPC": (y-x)*(z-y)>p*(y*y-x*z),
                    "mixedPC": 2*(p+1)*b*y-b*(x+z)-y*(a+c)
                        -(p-1)*(a*z+c*x)<0,
                    "sumLC": (a+x)*(c+z)>(b+y)**2,
                    "sumPC": (b+y-a-x)*(c+z-b-y)
                        >p*((b+y)**2-(a+x)*(c+z))
                }
                for name, bad in tests.items():
                    if bad:
                        key=(kind,name)
                        counts[key]=counts.get(key,0)+1
                        witness.setdefault(key,(n,k))
                total+=1
    print(total,counts,witness)

scan(384)
scan(20000,40)
```

The full scan uses the exact recurrence from scripts/scan_bbfm7.py.
Truncated arithmetic is exact for all requested low coefficients because
both polynomial operations involve only nonnegative powers; for n>=100
the center correction is strictly above index 40. The lower residual
coefficients are therefore obtained by alternating prefix sums.

A separate exhaustive test of positive integer LC sequences of lengths
1..5 with entries 1..5, both choices D=2c-1,2c and L=1..12 checked
165840 triples and the exact signed/reflected window formula, all passed.
A PC test with entries 1..7, p in {1,2,3,5,10}, L=1..9 checked 1398699
triples at p+1, all passed; finite evidence only.

## Remaining

The translating and width-one PC steps have now been added as candidate Lean
code in the third module. The alternating central correction, dyadic binomial
refinement, and full-sum mixed deficit still need a source-specific
inductive argument.

A separate exact truncated scan (same recurrence, n=100..20000 and k=1..39,
both slope types) found no mixed-PC violations at p=2*n-2 or p=3*n.
The weaker original parameter had the failures reported above. This makes
the doubled-parameter slope route a concrete candidate, not an established
all-n inequality. In contrast, a generic subtraction/reflection closure for
PC sequences is false: f=[4,3,2], p=1, D=3, the truncated difference
f(k)-f(D-k) equals [4,1] and fails the p+1 first-ratio bound at its right end.
The actual signed binomial kernel must be used, not arbitrary PC subtraction. The mixed-PC counterexamples mean that merely proving
independent closure for the two summands cannot resolve this.

Repair update: the two compile errors in the candidate modules were repaired
(`descending_budget` base-case nonnegativity and the real coercion in
`sliding_pc_right`). In this environment Lean 4.34.0-rc2 built
`Swarm.Contributions.BBFM7ReflectedSlopePC` successfully, and
`python3 scripts/check_research.py --base origin/main` completed successfully
with 3245 jobs and audit result `BBFM7: open`. This remains partial machinery;
no terminal result is claimed.
