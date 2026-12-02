# Capacity-row extension of the binary complement model

Root #1; task #89. This extends the two-variable enumeration in #88 by a
two-parameter invariant, two exact recurrence mechanisms, and an integer
scan of all complement degrees, not just the source diagonal.

## Definition and exact diagonal

Write (c_j(n)=\lfloor n/2^j\rfloor), (T_n=\sum_j2^jc_j(n)).
For a binary partition (\lambda\) of occupied weight (a), with
multiplicities (m_j(\lambda)), define

```text
C(n,a;X) = sum over lambda: weight(lambda)=a, m_j(lambda)<=c_j(n)
           product_j (1+X^(2^j))^(c_j(n)-m_j(lambda)).
F_n(D;X) = C(n,T_n-D;X),  0<=D<=T_n.
```

The complement multiplicities (t_j=c_j(n)-m_j) give the equivalent
positive finite enumeration

```text
F_n(D;X) = sum over 0<=t_j<=c_j(n), sum_j 2^j*t_j=D
           product_j (1+X^(2^j))^t_j.
```

In particular (C(n,n)=numB(n)) literally. The new Lean definition
`capacityRow` uses the original `Part a` and multiplicity counts, with
inadmissible terms assigned zero; it is not an unrelated model whose
diagonal has only been compared empirically.

## Entire upper-complement region: ordinary uniform convolution

If (a<=n), every binary partition of (a) fits all capacities:
(m_j<=\lfloor a/2^j\rfloor<=c_j(n)). The extra factor is independent
of the partition. Thus

```text
C(n,a) = numB(a) * prod_j (1+X^(2^j))^(c_j(n)-c_j(a)).
```

When capacity changes from (i-1) to (i), exactly the exponents with
(2^j\mid i) increase by one. Binary expansion gives the **ordinary**
(not even-spaced) uniform polynomial

```text
U_{L_i}(X) = prod_{j=0}^{v2(i)} (1+X^(2^j))
           = sum_{r=0}^{L_i-1} X^r,
L_i = 2^(v2(i)+1).
C(n,a) = numB(a) * prod_{i=a+1}^n U_{L_i}(X).
```

All ordinary uniform factors preserve ordinary log-concavity on a
positive interval, and the existing kernel-checked uniform-PC closure
increments the PC parameter by one per factor. Therefore if (a>=2)
and (numB(a)) satisfies PC(p), (p>=1), every (C(n,a)) for
(n>=a) satisfies PC(p+n-a), with positive symmetric unimodal support.
Likewise ordinary LC transfers without a quantitative assumption.

This is an actual propagation in an unbounded second parameter,
rather than another finite diagonal check. Under strong induction in
capacity it eliminates the region (6<=a<n) from any ordinary-LC
proof of the extended invariant. The exceptions (a<6) need their own
small-seed treatment, in particular (numB(4)) is not log-concave.
It does not prove the diagonal itself.

## Exact separated-capacity positive recurrence

Allow the unit capacity to be an independent variable (c), retaining
higher capacities (h/2^j) for the part (2^{j+1}). Denote the row
by (R(c,h,a)). Then

```text
C(n,a) = R(n,floor(n/2),a).
R(c+1,h,2a+1) = R(c,h,2a).
R(c+2,h,2a+2) = R(c,h,2a)
               +(1+X)^(c+2)*C(h,a+1;X^2).
```

The first equality splits off the exponent for ones and uses
(\lfloor n/2^{j+1}\rfloor=\lfloor\lfloor n/2\rfloor/2^j\rfloor).
The second is the bijection appending one 1 to an even-weight partition,
and appending one unit of capacity simultaneously. The last splits a
partition of (2a+2) into the branch with two removable ones, and the
branch with no ones in which all parts are doubled. These are the
existing partition bijections; they also respect the separated capacity
conditions. The resulting recurrence is entirely positive and holds
whether occupied weight is below or above capacity.

There is additionally an exact full-family parity identity
(C(2n+1,2a+1)=C(2n,2a)). The new Lean modules give candidate
formal proofs of these identities and the uniform propagation theorem.
They are not yet kernel-checked in this session.

For complementary degree, put (h=\lfloor n/2\rfloor), (Z=(1+X)^2),
(Q_r=F_h(r;X^2)) with zero extension off the degree range. The row
enumeration immediately gives

```text
F_n(D) = sum over 0<=t<=n, t<=D, t congruent D (mod 2)
         (1+X)^t F_h((D-t)/2;X^2).
E_r = F_n(2r) = sum_{j=0}^h Z^j Q_{r-j}.
E_r = Z*E_{r-1}+Q_r-Z^(h+1)*Q_{r-h-1}.
F_{2h+1}(2r+1) = (1+X)*E_r.
F_{2h}(2r+1)   = (1+X)*(E_r-Z^h*Q_{r-h}).
```

Here (T_n=n+2T_h), and (F_0(0)=1), other rows zero. For (D<=n)
no capacity constraint matters: each (t_j<=D/2^j<=n/2^j).
The rows stabilize to the unrestricted family (H_D), which obeys

```text
H_0=1
H_{2r+1}=(1+X)*H_{2r}
H_{2r}=(1+X)^2*H_{2r-2}+H_r(X^2)  (r>=1).
```

Thus the problem separates into a uniform-factor region (proved
conditionally above), an unrestricted boundary family, and the
genuinely truncated interior. The latter is where the hard mixture
problem remains.

## New quantified computational invariant

For every (1<=n<=128) and every (0<=D<=T_n), compute the full
coefficient row (F_n(D)) by the exact sliding window recurrence.
All rows were symmetric and strictly positive. Test all lower-half
interior positions (1<=k<=\lfloor D/2\rfloor) for

```text
b*b-a*c >= 0
max(1,4*D-1)*(b*b-a*c) >= (b-a)*(c-b)
```

with (a,b,c) three consecutive coefficients. The result:

* 6,954,240 positions tested.
* 248 LC failures and 248 PC failures, all at D=4 or D=8.
* No failure with D>=10, or at D=6. Examples: F_4(4)=(4,6,10,6,4),
  F_4(8)=(4,10,18,18,20,18,18,10,4).
* 488 full rows independently checked against direct enumeration
  of bounded occupied multiplicities, for 1<=n<=16.
* 2,144 full rows independently checked against the uniform
  factorization for 1<=n<=64 and 0<=a<=n.

This suggests a strictly broader invariant than the diagonal:
(F_n(D)) is LC for (D\notin\{4,8\}), and PC(max(1,4D-1))
on the same region. This is **a hypothesis, not a proof**.
The PC parameter increases with complement degree, not capacity.
The finite test does not cover all capacities or establish any
inductive preservation. The end positions follow for PC at the
suggested parameter from the simple first-coefficient inequality
(F_n(D)[1]<=D F_n(D)[0]), since each summand has at most (D) ones.

Reproduction (Python 3, exact integers, no floating point). A
polynomial with nonnegative integer coefficients is encoded at
(X=2^{8w}). The bound on total coefficient mass is
(\prod_j (2^{c_j+1}-1)<2^{2n+\operatorname{bitlength}(n)})
because (\sum c_j<2n). Thus unpacking at the chosen radix
cannot lose information via carries. The recurrence itself uses
integer operations; the subtraction is an exact algebraic identity.

```python
import sys
N = int(sys.argv[1]) if len(sys.argv)>1 else 128
rows={0:[[1]]}; count=0; bad=[]; bad_pc=[]
for n in range(1,N+1):
    h=n//2; half=rows[h]; T=n+2*(len(half)-1)
    w=(2*n+n.bit_length()+8)//8
    X=1<<(8*w); Z=(1+X)**2; ZH=Z**h
    def pack2(a):
        return int.from_bytes(b''.join(x.to_bytes(w,'little')+b'\x00'*w
                                      for x in a),'little')
    Q=[pack2(a) for a in half]
    def q(r):
        return Q[r] if 0<=r<len(Q) else 0
    def unpack(a,d):
        b=a.to_bytes(w*(d+1),'little')
        return [int.from_bytes(b[i:i+w],'little')
                for i in range(0,len(b),w)]
    F=[]; E=0
    for r in range(T//2+1):
        E=Z*E+q(r)-ZH*Z*q(r-h-1)
        F.append(unpack(E,2*r))
        if 2*r+1<=T:
            O=(1+X)*(E-(ZH*q(r-h) if n%2==0 else 0))
            F.append(unpack(O,2*r+1))
    rows[n]=F
    for d,A in enumerate(F):
        assert A==A[::-1] and min(A)>0
        p=max(1,4*d-1)
        for k in range(1,d//2+1):
            a,b,c=A[k-1:k+2]
            delta=b*b-a*c; count+=1
            if delta<0: bad.append((n,d,k))
            if p*delta<(b-a)*(c-b): bad_pc.append((n,d,k))
    if n%2 and h>0:
        rows.pop(h,None)
print(N,count,len(bad),len(bad_pc),
      sorted(set(d for n,d,k in bad)),
      sorted(set(d for n,d,k in bad_pc)))
# 128 6954240 248 248 [4, 8] [4, 8]
```

## Lean status and remaining goal

New modules:
- `Swarm.Contributions.BBFM7ComplementRows`: exact diagonal,
  uniform capacity factorization, PC and LC propagation, odd/odd parity.
- `Swarm.Contributions.BBFM7ComplementSplit`: exact separated-capacity
  recurrence and identification with the full row.

No terminal proof or refutation is claimed. Local Lean, Lake, elan and gh
are unavailable; direct GitHub DNS resolution is blocked in the execution
environment. The research board/commits were made through the GitHub API.
Run `python3 scripts/check_research.py --base origin/main` on the
PR head and repair any elaboration failures before merging. Then the
remaining mathematical work is to prove LC/PC for the unrestricted
(H_D) and the truly truncated interior (in particular the diagonal),
or exhibit a failure of the extended invariant and revise it.


## Capacity transition and the saturated-level correction

There is a third exact positive recurrence, now in the other direction of
the two-parameter array. For fixed occupied weight a, let N=n+1 and
L=2^(v2(N)+1). Every partition admissible at capacity n remains
admissible at N, and its complement summand gains exactly U_L. Hence

    C(N,a) = U_L C(N-1,a) + New(N,a),

where New is the sum over partitions admissible at N but not at N-1.
Every newly admissible partition saturates at least one level j with
2^j dividing N: its multiplicity of 2^j is N/2^j. Indeed only carry
levels can increase their caps, and each cap increases by exactly one.
This accounts for occupied weight N at that single level.

If a<2N, two different saturated levels are impossible: they would
contribute occupied weight at least 2N. Thus the new correction in the
whole strip N<=a<2N has a disjoint decomposition indexed by the carry
level. At a=N the leftover occupied weight is zero, so the correction
is particularly explicit:

    numB(N) = U_L C(N-1,N) + P_N
    P_N = sum_{j=0}^{v2(N)} product_{i != j}
               (1+X^(2^i))^floor(N/2^i).

For the converse, each pure partition consisting of N/2^j copies of
2^j is admissible at N, but not at N-1. Thus there is exactly one
new partition for each carry level, with no multiplicity factor.

The module Swarm.Contributions.BBFM7ComplementSaturation provides
candidate Lean proofs of the general capacity transition, saturation
of every new partition, uniqueness in the strip a<2N, and purity
on the diagonal. The explicit sum above follows mathematically
from purity and its converse; the sum reindexing is not yet
formalized.

This replaces the difficult even-spaced geometric perturbation
in the usual source recurrence with an ordinary uniform convolution
and a completely explicit, low-count correction. It does not
imply LC by separate closure: P_N can itself fail LC, and even when
P_N is LC the mixed term can be negative.

An independent exact computation for all even 6<=N<=64 confirmed
the explicit pure correction formula. Put A=U_L C(N-1,N) and B=P_N.
For N=6,k=5 the triples are A=(80,88,80), B=(20,12,20), with LC
defects 1344 and -256 and mixed defect -1088; the sum has defect zero.
For N=42,k=21 the mixed defect is
-6088930997299708244365824, while the full defect is
24879479408667277155260413502592. Thus separate LC and cross-LC
would be an insufficient strategy even for this new decomposition.
The next actionable estimate is a joint perturbation bound on
the total defect using the small number of saturated-level corrections.

## Stronger capacity-scaled numerical invariant

The parameter 4D-1 above is much weaker than needed on the
genuinely capped region. Repeating the exact scan with p=2n-1
and D>n gives 6,777,440 positions, only two failures, both at
(n,D,k)=(4,8,3) and (5,8,3). Thus all 6,777,365 such positions
with 6<=n<=128 pass PC(2n-1). Using p=n-1 instead gives 1,585
failures on n<=64 (including small exceptions); this rules out
the most obvious stronger invariant without qualification.
The larger parameter p=2n-1 is precisely the project's existing
double-PC parameter, and on the diagonal D=T_n-n>n for n>=6.
In the strip 6<=a<n, propagation from double-PC on the earlier
diagonal gives parameter n+a-1<=2n-1. Therefore the unbounded
capacity-scaled induction can focus on the truncated strip
a>=n, D>n, together with the finite small-a seeds and the
unrestricted family H_D. The stronger finite result is still
computational evidence only, not kernel-checked or a proof.
