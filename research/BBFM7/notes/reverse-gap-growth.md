# Corrected-source variation: quantitative edge inversion and integer certificates

Root #1; task #76. This is a partial research result, not a terminal proof.
The new Lean files are candidates awaiting elaboration and the repository audit.
They depend on PR #82 (the cubic moment envelope); the branch is stacked on
its head de2b34ab04e8acba4678ae221b7bf1db4740369f.

## Mathematical argument for an unbounded edge range

Let n=2m, K=k+2, k>=1, and assume n>=1024 K^3. Write f_i for the
coefficient of numB(2m). Put Q=(1+X) residual(2m). Since k+1<m<=center(2m),
Q and numB(2m) agree through k+1. At the required parameter p=2n+2, let

    E(x,y) = xy/(x+y) + xy(x-y)^2/((p-2)(x+y)^3),
    d_i = f_i - E(f_i,f_(i+1)) - E(f_(i-1),f_i),

with the missing previous envelope at i=0 taken as zero. This is the
actual reverse-Bernoulli gap, not a substitute for the source. We show
d_i>=2d_(i-1) for every 1<=i<=k.

For the triple at i (temporarily K=i+2), write a=f_(i-1), b=f_i,
c=f_(i+1), u=a/b, v=c/b. Use the scaled binomial moments
M_r=2^r sum_{j=0}^m choose(j,r)b(j) of PR #82. Its cubic envelope gives

    q f_r <= M_r <= f_r,   q=1-3 K^2/m >= 1-1/(32K) >= 64/65.

Its moment margin gives K M_(i-1) M_(i+1) <= (K-1) M_i^2.
The normalized moment increase gives the lower ratio inequality

    (n-2(i-1)) M_(i-1) <= (i+1) M_i.

The elementary binomial identity (r+1) choose(j,r+1) =
(j-r) choose(j,r), with zero cases handled separately, gives the upper
ratio inequality (r+1) M_(r+1) <= n M_r. Nonnegative weights are essential.

Consequently:

* (n/2) a <= (K-1)b, using q>=3/4 and n-2(i-1)>=3n/4.
  In particular u<=2K/n<=1/64.
* (64/65)(K-1)c<=nb, so v<=(65/64)n/(K-1).
  Since n>=64(K-1), 1+v<=(33/32)n/(K-1).
* K q^2 ac <= (K-1)b^2. Since
  (K-15/16)q^2 >= (K-15/16)(1-1/(16K))
  = K-1+15/(256K), we get 1-uv>=15/(16K).

The exact normalized gap identity is

    d_i/b = (1-uv)/((1+u)(1+v)) - T(u) - T(v),
    T(t) = t(1-t)^2/(2n(1+t)^3).

For t>=0, T(t)<=t/(2n) and T(t)<=1/(2n). The denominator
(1+u)(1+v) is at most (17/16)n/(K-1), and K>=3 gives
15/(16K)>=5/(8(K-1)). Thus

    d_i/b >= 10/(17n) - 1/(128n) - 1/(2n) >= 1/(16n).

On the other hand, the previous gap is at most a^2/b, by dropping the
nonnegative previous envelope and the nonnegative penalty from E(a,b).
Since n>=128K^2,

    2d_(i-1) <= 2a^2/b <= 8K^2 b/n^2 <= b/(16n) <= d_i.

At zero, the exact marked-one balance gives f_1<=n f_0. Therefore
d_0/f_0 >= 1/(1+n)-1/(2n)>=0. Zero padding, nonnegativity, and
doubling imply every second difference of d through k is nonnegative.
Its absolute variation telescopes to its first difference. This proves
the desired variation budget, and the existing polynomial_quotient_pc_at
gives the required local PC of residual(2m).

Proposed Lean endpoints:

- Swarm.BBFM7.ReverseGapGrowth.localGap_doubles
- Swarm.BBFM7.ReverseGapGrowth.variation_le_of_doubling
- Swarm.BBFM7.ReverseGapGrowth.corrected_variation_budget_cubic
- Swarm.BBFM7.ReverseGapGrowth.residual_pc_cubic

The latter two have m>=512(k+2)^3. This is a genuine unbounded family
of the first terminal obstruction, not another proof of source LC.
The constant is deliberately conservative, and this edge estimate
does not cover the middle or the central correction.

## Exact finite evidence for the entire lower half

For any gap sequence d with zero padding, let
V_k=sum_{j<=k} max(0,-Delta^2 d_j). Then absolute variation equals
Delta d_k+2V_k, so the budget is equivalent to V_k<=d_k.
This permits a small-denominator rigorous interval computation, instead
of accumulating a rational denominator of enormous size.

Use S=2^32 and integer floor H(x,y)=floor(S E(x,y)).
The integer gap D_j=S Q_j-H(Q_j,Q_(j+1))-H(Q_(j-1),Q_j)
satisfies D_j-2<=S d_j<=D_j. Thus S Delta^2 d_j>=
D_j-2D_(j-1)+D_(j-2)-4. Summing the nonnegative upper bounds
max(0,4-Delta^2 D_j) gives an integer U_k. The comparison
U_k<=D_k-2 certifies the exact budget, not a floating approximation.
No floating values enter any assertion.

The recurrence used is P_m=jump(m-1)P_(m-1)+(1+X)^(2m)P_floor(m/2)(X^2),
P_0=1. The jump has 2 lowbit(m) even-spaced unit coefficients.
Correct the central coefficient by subtracting
(-1)^center 2^(2m-popcount(m)). Carry-free packing performs exact
polynomial multiplication. Reproduction (Python 3.10+, run as a script):

```python
from math import comb

def conv(a,b):
    w=(max(a).bit_length()+max(b).bit_length()
       +min(len(a),len(b)).bit_length()+7)//8
    A=int.from_bytes(b''.join(x.to_bytes(w,'little') for x in a),'little')
    B=int.from_bytes(b''.join(x.to_bytes(w,'little') for x in b),'little')
    c=(A*B).to_bytes(w*(len(a)+len(b)-1),'little')
    return [int.from_bytes(c[i:i+w],'little') for i in range(0,len(c),w)]

def lift(a):
    r=[0]*(2*len(a)-1)
    r[::2]=a
    return r

rows=[[1]]
count=0
maxrat=(0,1,0,0)
for m in range(1,289):
    A=conv(rows[-1],lift([1]*(2*(m&-m))))
    B=conv(lift(rows[m//2]),[comb(2*m,k) for k in range(2*m+1)])
    assert len(A)==len(B)
    P=[a+b for a,b in zip(A,B)]
    rows.append(P)
    if m<49:
        continue
    c=len(P)//2
    r=P[:c+1]
    r[-1]-=(-1)**c*(1<<(2*m-m.bit_count()))
    p=4*m+2
    S=1<<32
    def H(x,y):
        return S*x*y*((p-2)*(x+y)**2+(x-y)**2)//((p-2)*(x+y)**3)
    prevE=d1=d2=U=0
    for k in range(c):
        nextE=H(r[k],r[k+1])
        D=S*r[k]-prevE-nextE
        T=D-2*d1+d2
        U+=max(0,4-T)
        assert U<=D-2,(m,k)
        if U*maxrat[1]>maxrat[0]*(D-2):
            maxrat=(U,D-2,m,k)
        count+=1
        prevE=nextE
        d2,d1=d1,D
assert count==301992
assert 1000*maxrat[0]<94*maxrat[1]
print(count,maxrat[0]/maxrat[1],maxrat[2:])
```

Actual run completed m=49..288, all 301,992 lower-half inequalities;
largest certified upper ratio U/(D-2) approximately 0.09396364379692751,
at (m,k)=(64,447). This means the exact V_k/d_k is below 0.094 throughout
the tested range. It is evidence for a substantial uniform slack, not
an all-parameter theorem or a Lean certificate.

## Remaining work and verification status

The middle region cannot be handled merely by doubling: the forcing
sequence does decrease near the center. Prove the negative-variation
bound V_k<=d_k using the source structure, or a different core argument,
for all indices outside the growing edge, including the signed central
correction. The second terminal obstruction (mixed slopes) is independent.

No local Lean, lake, or gh executable was available; direct repository
network access failed. The GitHub connector was used to read the repo,
record the claim, and commit the candidate modules. No successful
Lean elaboration, kernel verification, or repository audit is claimed.
Run `python3 scripts/check_research.py --base origin/main` after
checking out the stacked branch; repair any elaboration failures, then
rebase on main once PR #82 lands. Keep #76 and #1 open.
