# Ordered Abel compensation for the geometric recurrence branch

Refs #1, #35, #55, #104, #105. This is a mathematical partial result,
not a proof or refutation of BBFM.RevisedConjecture7. The accompanying
Lean module is a candidate for pinned-toolchain verification.

## 1. A kernel closure that does not require TP2 of the staircase

Fix an integer L >= 1. Let
`J_L(X) = 1 + X^2 + ... + X^(2L-2)`. Zero-extend all sequences to
negative indices and define

    w_n = min(L, floor(n/2)+1),  n >= 0,
    H_n = sum_{j=0}^n w_j.

Thus w is the coefficient sequence of J_L/(1-X), and H of J_L/(1-X)^2.
The staircase w is not log-concave in general; in particular w=(1,1,2,...)
for L>=2. It is not valid to invoke ordinary LC convolution for w.

Nevertheless, for every pair of integer lags s<n,

    w_{n+1} H_s <= w_n H_{s+1}.                      (1)

Proof: if s<0, the left side vanishes. Otherwise n>=1.
If w_{n+1}=w_n the assertion follows from H_{s+1}=H_s+w_{s+1}.
The remaining case is n=2r+1 with r+1<L. Since 0<=s<=2r,
all relevant terms are unsaturated and

    H_s = (floor(s/2)+1)(floor((s+1)/2)+1)
        = (floor(s/2)+1) w_{s+1}.

Consequently the *exact* compensating difference is

    w_n H_{s+1} - w_{n+1} H_s
      = (r-floor(s/2)) w_{s+1} >= 0.

In the saturated/non-increasing-step case the same difference equals
w_n w_{s+1}. This is an all-length identity, not a finite check.
The piecewise closed form H_n = L(n-L+2) for n>=2L-2 and the
unsaturated expression above agree at the boundary.

## 2. All-length geometric LC closure by Abel summation

Let f_0,...,f_{k+1} be any positive nondecreasing log-concave sequence,
where k>=1. Put P_i=sum_{t=0}^i f_t and

    F_i = [X^i] J_L P = sum_{j=0}^i f_j w_{i-j}.

Then, for every L>=1,

    F_k^2 >= F_{k-1} F_{k+1}.                        (2)

Proof: set a=F_k>0, b=F_{k+1}, and
h_j=a f_j-b f_{j-1} (f_{-1}=0).
Log-concavity of positive f means its successive ratios
r_j=f_j/f_{j-1}, j>=1, are nonincreasing.
Thus h has an initial positive segment followed by a nonpositive
segment (zeros are allowed at their boundary).

Let u_j=max(h_j,0), q_j=max(-h_j,0), and
c_j=q_j-q_{j-1} with q_{-1}=0. On the nonpositive segment,
q_j=(b-a r_j) f_{j-1}. Both factors are nonnegative and
nondecreasing. Hence c_j>=0 everywhere. Every nonzero u_i
strictly precedes every nonzero c_j. The identity

    q_j = sum_{t<=j} c_t

gives by finite summation

    a F_l - b F_{l-1} = U_l - V_l,
    U_l = sum_{j=0}^{k+1} u_j w_{l-j},
    V_l = sum_{j=0}^{k+1} c_j H_{l-j}

for l=k,k+1. Since i<j for every nonzero pair u_i c_j,
apply (1) to s=k-j, n=k-i, multiply by u_i c_j, and sum:

    U_{k+1} V_k <= U_k V_{k+1}.                       (3)

The choice of a,b gives U_{k+1}=V_{k+1}.
If this common value is positive, divide (3) by it and obtain
V_k<=U_k. If it is zero, monotonicity of H gives V_k=0.
In both cases a F_k-b F_{k-1}=U_k-V_k>=0, which proves (2).

In fact positivity, monotonicity and LC of f are only one way of
producing the signed split. The same proof holds whenever h has ordered
positive atoms and a nondecreasing negative part up to k+1.
The Lean candidate `Swarm.BBFM7.AbelGeometric` formalizes the closed
cumulative kernel, ordered minor, finite-sum inequality (3), and the
balanced determinant step. The signed-split construction from a positive
nondecreasing LC prefix and the source connection are given above
mathematically, not claimed as formalized.

## 3. Source scope and the real limitation

Write P_m=numB(2m), A_m=jump(m-1) P_(m-1).
The verified source recurrence has
jump(m-1)=J_L, L=2*lowbit(m). Take f_j=P_(m-1)[j]-P_(m-1)[j-1].
Then (2) gives the genuine geometric summand's LC inequality at k
if the preceding first-difference prefix is positive, nondecreasing
and LC. No per-parity residual comparison is needed on that prefix.

This does NOT prove the full source conjecture: the positive-prefix
hypotheses on f are not known at all needed source indices, and the
generic conclusion is ordinary LC, not PC(4m-1). Indeed f constant 1
gives F=(1,2,4,6,9,...) for the unsaturated kernel, with zero ordinary
LC margin and positive slope product at odd k. No finite PC parameter
can give a universal strengthening of (2) under the same assumptions.

Nor can one replace the hypothesis on f by ordinary PC of P and mere
convexity of its lower prefix. For example

    P = (2,4,7,8,7,4,2),
    J_2 P = (2,4,9,12,14,12,9,4,2).

P is symmetric, unimodal and satisfies PC(p) everywhere for every p>=3.
Its first differences (2,2,3) are positive and nondecreasing but not LC.
J_2 P is symmetric and unimodal, yet at k=1 its LC defect is
4^2-2*9=-2. Thus even the combined ordinary PC and shape assumptions
of the preceding source and geometric branch do not by themselves imply
the desired geometric curvature. This is not a numB counterexample.

The exact sign split of Section 2 gives an actionable stronger source
invariant to investigate, but can itself fail in the middle.
Here are exact diagnostics at selected genuine even steps m.
The columns are the new center, number of k in 1..center-1 passing
both signed split conditions, and number failing. The two conditions
are: no positive h after a negative h, and q nondecreasing.

    m    center    pass    fail
    16       80      42      37
    31      129     123       5
    32      192     116      75
    48      272     206      65
    49      273     261      11
    50      276     259      16
    63      321     318       2
    64      448     295     152
    65      449     379      69
    80      528     426     101
    100     652     617      34
    127     769     768       0
    128    1024     717     306
    129    1025     885     139

All calculations here use exact integers. The sample does not verify
the signed split universally. In particular the m=128 failure interval
starts at k=718, so this condition does not close the whole interior
even with the new central band of #104. It is necessary to handle
decreasing q increments by an aggregate slack budget, or exploit
another source invariant. The mixed A/B determinant is also unresolved.

Reproduction of the displayed sample (Python 3, standard library).
Packing is exact: the chosen radix exceeds the total mass, so no
coefficient carry is possible.

```python
P = [[1]]
sample = {16,31,32,48,49,50,63,64,65,80,100,127,128,129}
for m in range(1,130):
    prev, half = P[-1], P[m//2]
    n, L = 2*m, 2*(m&-m)
    d = n+2*(len(half)-1)+1
    mass = L*sum(prev)+(1<<n)*sum(half)
    w = (mass.bit_length()+7)//8
    def pack(a, step=1):
        return int.from_bytes(b''.join(v.to_bytes(w,'little')+
            b'\0'*(w*(step-1)) for v in a),'little')
    def unpack(z):
        x=z.to_bytes(w*d,'little')
        return [int.from_bytes(x[i:i+w],'little') for i in range(0,len(x),w)]
    a=pack(prev)
    for j in range(L.bit_length()-1):
        a+=a<<(16*w*(1<<j))
    b=pow(1+(1<<(8*w)),n)*pack(half,2)
    A,B=unpack(a),unpack(b)
    p=[a+b for a,b in zip(A,B)]
    P.append(p)
    if m not in sample:
        continue
    f=[prev[0]]+[y-x for x,y in zip(prev,prev[1:])]+[-prev[-1]]
    def f_at(i):
        return f[i] if 0<=i<len(f) else 0
    c=len(p)//2
    good=0
    for k in range(1,c):
        qprev=0
        sawneg=False
        ok=True
        for j in range(k+2):
            h=A[k]*f_at(j)-A[k+1]*f_at(j-1)
            if h<0:
                sawneg=True
            if h>0 and sawneg:
                ok=False
            q=max(-h,0)
            if q<qprev:
                ok=False
            qprev=q
        good+=ok
    print(m,c,good,c-1-good)
```

## 4. Verification and next step

The working environment has no Lean, lake, elan or gh executable;
direct GitHub DNS fails. The board and commit operations used the
GitHub API equivalent, not the mandated CLI. No local Research run,
kernel audit or terminal theorem is claimed. Verify the new module with
`python3 scripts/check_research.py --base origin/main` on the pinned
toolchain. The exact middle reverse-variation and mixed-slope premises
of #105 remain open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
