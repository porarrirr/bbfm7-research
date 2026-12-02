# BBFM7: grouped antidiagonal curvature

Status: partial, not a proof or refutation of the registered proposition.
Base: 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Related: #1, #75, #99, #105, #107.

## 1. A grouping of the actual Turan defect

Put P_m = numB(2m), J_(m-1) = jump(m-1), and F_i = sourceBlock m i
for 0 <= i <= m. Coefficients with negative indices are zero.
The existing theorem BinaryResearch.numB_unrolled gives P_m = sum_i F_i.
Write

    D_s(k) = sum_(i+j=s; 0<=i,j<=m)
               (F_i[k] F_j[k] - F_i[k-1] F_j[k+1]).

Then sum_(s=0..2m) D_s(k) is exactly P_m[k]^2-P_m[k-1]P_m[k+1].
This is not the assertion that each mixed defect is nonnegative.
For m>=4 the following grouping appears much more useful:

    G_0 = D_0 + D_m + D_(2m)
    G_a = D_a + D_(a+m), 1<=a<m.

The sum over all m groups is the original defect, with no change to the
source or coefficients. The computation below tests the actual F_i,
not independent masks and not a surrogate polynomial.

All 4,421,352 cyclic groups, 4,421,352 individual high groups (s>m),
and 8,892,934 upper tails passed in an exact integer scan over
4<=m<=128, 1<=k<=deg(P_m)/2. Also tested an alternative grouping
D_a+D_(a+m+1) for 0<=a<m-1 and D_(m-1)+D_m+D_(2m), with the
same 4,421,352 successes. The full Turan sum was checked at 50,230
positions. This is computational evidence for an unbounded
grouping strategy, not a finite-range Lean certificate.

The starting index matters: m=3,k=5 gives
D=(-16,-32,-240,-480,140,376,252), so G_0=-244 although the full
defect is zero. This is not a counterexample to BBFM7.

## 2. Exact bivariate telescoping

Let Z(x)=(1+x)^2, Y(x)=1+x^2, and
T_i^m(x)=Z(x)^i Y(x)^(m-i). Put U=Z(x)Y(y), V=Y(x)Z(y).
The identity

    U - V = 2(x-y)(1-xy)

is the useful factor, not a one-variable ratio estimate. For
L<=i<=H, j=s-i, with both indices in [0,m],

    2(x-y)(1-xy) sum_(i=L..H) T_i^m(x) T_(s-i)^m(y)
      = T_(H+1)^(m+1)(x) T_(s-H)^(m+1)(y)
        - T_L^(m+1)(x) T_(s-L+1)^(m+1)(y).

Indeed U times the i-th term equals V times the (i+1)-st term
as interior contributions to the telescoping difference. Equivalently,
(U-V) h_l(U,V) = U^(l+1)-V^(l+1). The new Lean candidate
high_mask_telescoping is the case s=m+r, L=r, H=m.
It proves an identity in any commutative ring without dividing.

## 3. Unconditional pure-mask high-group theorem (mathematical proof)

Here ONLY use T_i^m as the blocks; do not identify these with F_i.
For s=m+r, 1<=r<=m, set M=m+1, q=M-r,
B=Z^M, A=Z^r Y^q, C=Z^r Y^(q-1).

Direct differentiation gives

    2M A - (1+x) A' = 2q(1-x) C.

Thus, with C[-1]=0,

    (2M-k) A[k] - (k+1) A[k+1] = 2q(C[k]-C[k-1]).

C is symmetric unimodal: write it as the binomial smoothing
(1+x)^(2r) ((1+x)^(q-1))(x^2), and apply
BinaryShape.binomial_comp_square_shape with positive mask length.
Consequently C[k]-C[k-1]>=0 for 0<=k<=M-1.
The full binomial B satisfies the same Euler relation with RHS zero,
and B[k]>=0. Multiplying and subtracting gives

    (k+1)(B[k+1] A[k]-A[k+1] B[k])
       = 2q B[k](C[k]-C[k-1]) >= 0.

The new Lean candidate mask_wronskian_nonneg formalizes this
unconditional comparison.

For a symmetric bivariate polynomial S_s(x,y)=sum_(i+j=s)
T_i^m(x)T_j^m(y), coefficient [x^(k+1)y^k] of
2(x-y)(1-xy)S_s equals

    2(D_s^pure(k)-D_s^pure(k-1)),

with D_s^pure(-1)=0. The telescoping RHS gives the preceding Wronskian
at k. Summing from 0 to k proves D_s^pure(k)>=0 on the lower half;
reflection proves the upper half. This treats a whole antidiagonal
even when separate pairs have negative defects.

### Pure-mask cyclic compensation

The lower group s=a (1<=a<m) has upper endpoint Z C, lower endpoint
Y^M, where M=m+1, q=M-a>=2 and C=Z^a Y^(q-1).
The high group s=a+m has endpoint Wronskian
2q B[t](C[t]-C[t-1])/(t+1) with B=Z^M.
Let t=2j, t+1<=m. The lower Wronskians at t,t+1 sum to

    -(Z C)[t+1] (choose(M,j+1)-choose(M,j)).

Each unpaired even lower Wronskian is nonnegative.
The high Wronskian is nonnegative at every lower-half position.
It suffices to pay the displayed negative pair using the two high
Wronskians. The following argument is linear in C.

Expand

    C = sum_(r=0..a-1) choose(a-1,r) 2^r x^r Z Y^(M-2-r).

For one layer let N=M-2-r, b_v=choose(N,v), zero outside [0,N].
If r is even and r<=t, v=(t-r)/2. Both consecutive differences
of the layer are b_v-b_(v-1), and (Z times the layer)[t+1]
is 4(b_v+b_(v-1)). Substitute the binomial ratios. The required
pair inequality reduces to

    q B[t](M+1) >= 2(N+1)(t+1) choose(M,j).

It holds since q>=2, N+1<=M-1, and Vandermonde gives
B[t]>=choose(M,j)^2 >=(t+1)choose(M,j).
Here t<=M-2 and choose(M,j)>=t+1 (including j=0).
For r>t with r even all three layer terms are zero.

If r is odd and r<=t-1, v=(t-r-1)/2. Write
d0=b_v-b_(v-1), d1=b_(v+1)-b_v; both are nonnegative.
The layer at the low endpoint is at most 8b_v+d1.
Also (M-t-1)b_v <= M d0, by
d0=b_v(M-t)/(N-v+1). Hence the low cost is at most

    choose(M,j)/(j+1) * (8M d0 + M d1).

For M>=9 and j>=2, Vandermonde gives
B[t]/choose(M,j)>=choose(M,j)>=M(M-1)/2>=4M.
Likewise B[t+1]>=choose(M,j)choose(M,j+1)>=M choose(M,j).
These two estimates, q>=2 and t=2j show that the coefficients
2q B[t]/(t+1) and 2q B[t+1]/(t+2) of the high payment dominate
the respective displayed costs. For r=t+1, d0=0,d1=1 and the
low endpoint coefficient is 1, paid by the second estimate.
For r>t+1 all terms vanish.
For j=0 the only nonzero odd layer is r=t+1.
For j=1 and r<=t-1 the only odd layer is r=1:
d0=1, d1=M-4 and the cost is (M+3)M(M-3)/2.
The second high term alone is at least
B[3](M-4)>=M^2(M-4)>=(M+3)M(M-3)/2 when M>=9.

Thus G_a^pure>=0 for M>=9 and 1<=a<m. The smaller M are tiny
finite cases checked by direct binomial expansion.

For a=0, D_0^pure and D_(2m)^pure are the defects of Y^m and Z^m.
The middle group uses B=Z^(m+1), A=Y^(m+1).
At even k the middle cumulative Wronskian is nonnegative:
each completed even/odd pair costs
B[2i+1](choose(m+1,i+1)-choose(m+1,i)), and the last
even term pays their sum since the binomial coefficients B[2i+1]
are increasing up to the center. The endpoint defects are then
also nonnegative.

At odd k=2j+1<=m, the negative middle defect has magnitude at most
B[k](choose(m+1,j+1)-1)/2, by the same telescoping bound.
Put b=choose(2m,k). Vandermonde gives
choose(m,j)choose(m,j+1)<=b/2<=B[k]/2, paying the magnitude of
D_0^pure if the full binomial defect dominates
B[k] choose(m+1,j+1)/2. In fact

    D_(2m)^pure(k)/B[k] = b(2m+2-k)/((2m+2)(k+1)).

Using b>=2 choose(m,j)choose(m,j+1), the required bound follows from

    choose(m,j+1)(2m-2j+1) >= (m+1)^2.

For m>=4 this follows for j=0 from m(2m+1)>=(m+1)^2,
and otherwise from choose(m,j+1)>=m(m-1)/2 and
2m-2j+1>=m+2. The small cases can again be directly checked.
This proves the cyclic compensation for pure masks at all larger m.
The full pure-mask compensation argument is mathematical only;
the new Lean file does not formalize all of section 3.

## 4. Actual source telescoping and the precise remaining obstacle

Let h=floor(m/2), D_r=sourceBlock h r,
Q_a=sum_(r<=a) D_r. The exact two-level decomposition
(from the binary jump carry identity, also used by #75) is

    F_i(x)=T_i^m(x) Q_floor(i/2)(x^2).

Expanding both Q factors in C_s(x,y)=sum_(i+j=s)F_i(x)F_j(y),
the permitted upper indices are
L=max(0,s-m,2r), H=min(m,s-2t). The same telescoping as section 2
applies when L<=H. Summing the endpoint terms and using symmetry,
for s>m obtain

    2(x-y)(1-xy) C_s(x,y) = E_s(x,y)-E_s(y,x),
    E_s(x,y) =
      sum_(t: 0<=t<=h, H>=s-m)
        T_(H+1)^(m+1)(x) Q_floor(H/2)(x^2)
        T_(s-H)^(m+1)(y) D_t(y^2),
    H=min(m,s-2t).

Thus the exact source defect is

    2 D_s(k) = sum_(u=0..k) sum_t (f_t[u+1]g_t[u]-g_t[u+1]f_t[u]),

where f_t and g_t are the respective x and y polynomials in E_s.
This equality was independently checked at every lower-half index
for 4<=m<=40 and m<s<=2m.

It does not suffice to prove each endpoint cumulative Wronskian.
For m=4,s=5,t=1,k=4 the cumulative value is -24; the first six
coefficients are f=(2,16,60,144,258,384) and g=(1,4,11,24,42,64).
The actual sum over t is nonnegative. This identifies a genuine
lower-level coupling obstruction in extending section 3 to the
registered proposition. The pure-mask proof cannot be applied to
the F_i by ignoring Q_floor(i/2).

Next mathematical action: control the aggregate endpoint
Wronskians using the second-level source increments D_r,
rather than imposing separate sign conditions or stronger
unproved pointwise PC on every block. In particular one needs
compensation for the negative t endpoint above. Also the cyclic
residue-zero group needs its full-source rather than pure-mask
compensation. Neither has been proved.

## 5. Reproduction (Python, integer arithmetic)

The following script tests the actual recurrence, all cyclic groups,
high antidiagonals, tails, and the alternative grouping. It uses
carry-free integer packing; the byte width at each level bounds
all coefficients by the exact total coefficient mass. For the
second packing, max(P)^2 bounds each convolution coefficient of
the block-index arrays because the entries are nonnegative and
their sum is the corresponding coefficient of P. Hence no floating
point or modular-wrap inference is involved.

Run with arguments 128 0 for the reported full lower-half scan.
A nonzero second argument K truncates each polynomial at degree K+1
and restricts testing to indices <=K.

~~~python
import sys
M=int(sys.argv[1]) if len(sys.argv)>1 else 128
K=int(sys.argv[2]) if len(sys.argv)>2 else 0
P=[[1]]; deg=[0];cnt=[0]*5;fail=[0]*5;first=[None]*5
for m in range(1,M+1):
 prev=P[-1];half=P[m//2];L=2*(m&-m);d=deg[-1]+2*(L-1);deg.append(d)
 mass=L*sum(prev)+(1<<(2*m))*sum(half);w=(mass.bit_length()+7)//8
 x=1<<(8*w)
 def pack(A,s=1):return int.from_bytes(b''.join(z.to_bytes(w,'little')+b'\0'*((s-1)*w) for z in A),'little')
 def unpack(p,l):
  b=p.to_bytes(l*w,'little');return [int.from_bytes(b[i:i+w],'little') for i in range(0,len(b),w)]
 l=min(d+1,K+2) if K else d+1;mod=x**l
 G=pack(prev)
 for j in range(L.bit_length()-1):G+=G<<(16*w*(1<<j))
 S=(pow(1+x,2*m,mod)*pack(half,2))%mod
 p=unpack((G+S)%mod,l);P.append(p)
 B=[];tail=1
 for i in range(m,-1,-1):
  block=(tail*pow(1+x,2*i,mod)*pack(P[i//2],2))%mod
  B.append(unpack(block,l))
  if i:
   for j in range((2*(i&-i)).bit_length()-1):tail=(tail+(tail<<(16*w*(1<<j))))%mod
 B=B[::-1]
 assert [sum(z) for z in zip(*B)]==p
 if m<4:continue
 w2=(2*max(p).bit_length()+7)//8+1
 def pack2(A):return int.from_bytes(b''.join(z.to_bytes(w2,'little') for z in A),'little')
 def unpack2(v):
  b=v.to_bytes((2*m+1)*w2,'little');return [int.from_bytes(b[i:i+w2],'little') for i in range(0,len(b),w2)]
 V=[pack2(z) for z in zip(*B)]
 for k in range(1,min(l-1,d//2+1)):
  A=unpack2(V[k]*V[k]);C=unpack2(V[k-1]*V[k+1]);D=[a-b for a,b in zip(A,C)]
  assert sum(D)==p[k]**2-p[k-1]*p[k+1]
  S=0;rev=[]
  for z in reversed(D):S+=z;rev.append(S)
  tests=[[D[0]+D[m]+D[2*m]]+[D[s]+D[s+m] for s in range(1,m)],D[m+1:],rev[::-1],[D[s]+D[s+m+1] for s in range(m-1)]+[D[m-1]+D[m]+D[2*m]],[sum(D)]]
  for i,T in enumerate(tests):
   cnt[i]+=len(T)
   for j,t in enumerate(T):
    if t<0:
     fail[i]+=1
     if first[i] is None:first[i]=(m,k,j);print('FIRST',i,first[i],flush=True)
 if m%8==0:print(m,cnt,fail,first,flush=True)
print('RESULT',M,K,cnt,fail,first,flush=True)
~~~

Observed output:

    RESULT 128 0 [4421352, 4421352, 8892934, 4421352, 50230] [0, 0, 0, 0, 0] [None, None, None, None, None]

Small pure-mask cases (including M<=8) can be checked independently:

~~~python
from math import comb
for m in range(1,8):
 F=[[sum(comb(2*i,k-2*j)*comb(m-i,j)
         for j in range(m-i+1) if 0<=k-2*j<=2*i)
       for k in range(2*m+1)] for i in range(m+1)]
 for k in range(1,m+1):
  D=[sum(F[i][k]*F[s-i][k]-F[i][k-1]*F[s-i][k+1]
         for i in range(max(0,s-m),min(s,m)+1))
     for s in range(2*m+1)]
  assert D[0]+D[m]+D[2*m]>=0
  assert all(D[a]+D[a+m]>=0 for a in range(1,m))
~~~

## Verification limitations

No Lean, Lake or gh executable is installed in the local environment.
Direct GitHub clone/DNS is unavailable. Board operations and branch
updates used the GitHub API equivalent. The new Lean file is a
candidate until the actual Research CI, including the kernel and
axiom audit, passes. Existing main and protected files were not
edited. No terminal proof/refutation file is claimed.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
