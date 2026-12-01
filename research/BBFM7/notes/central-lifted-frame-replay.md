# Frame-lifted central certificate replay

Refs #1, #178, #345, #362, #367, #373, #375, #376, #386. Claim
7306591800. Base is the exact #373 head
3cc37fa8c4ce1af566a9c9a755c5a94ecbf3ef90 (successful Research run
46598327868). Earlier sparse-frame claim 7304902246 overlaps the
mathematical direction; this is not a separate domain-coverage claim.
No witness or protected source is changed.

## Mathematical elimination of the row-dependent convolution

Use the verified #373 reference-scaled actual numerator F_m(z;X).
Write A for a polynomial frame, w for the current stride, and

    G(A,w,m,z) = A^m F_m(z;X^w)
    H = ((1+z X^w)/(1+z))
    U = A H^2.

The exact #373 recurrence is

    F_m = alpha Jhat_m F_(m-1)
          + beta_m H_1^(2m) F_floor(m/2)(z^2;X^2).

After composition at stride w, multiply by A^m. The first summand
is alpha * A * Jhat_m(X^w) * G(A,w,m-1,z). For the second summand,
write m = 2h+r, r in {0,1}. Then A^m H^(2m) = U^m = U^r (U^2)^h.
Consequently the actual polynomial satisfies the all-depth identity

    G(A,w,m,z) =
      alpha * A * Jhat_m(X^w) * G(A,w,m-1,z)
      + beta_m * U^r * G(U^2,2w,h,z^2).

This is not an approximation. In particular the even-row contribution
is the cached child itself, not a product with a newly generated
binomial polynomial. The odd row uses a single fixed factor beta*U.
The first term uses one of a short list of fixed factors depending only
on the jump length. The root frame is A=1, w=1. All frames are computed
once at each depth. The source recurrence and the odd-row normalization
are unchanged. If the initial frame has mass 1, so do U and U^2; hence
G has exactly the same mass as the #373 scaled row. This removes the
need to calculate a new upper-mass recurrence.

The Lean module contains candidate proofs of frameRow_step,
frameRec_eq, frameRec_actual, frameNext_mass, frameRow_mass, and the
following all-row mass cap. Let C_0=1 and C_(d+1)=2^(d+1) C_d. Since
alpha,beta<=1, by induction on the local row m<2^(d+1) the exact
reference-scaled mass is at most (m+1) C_d: the child row m/2 is less
than 2^d, and the previous row contributes at most m C_d. Thus
C_9=2^45 bounds every framed source row for all 0<=m<=511 and all
z>=0. No externally supplied source mass or probability law enters
this estimate.

## Directed integer semantics and remaining Lean boundary

Use S=2^96 and b=2^256, as in #373. All factors have nonnegative
coefficients. The integer lower digits of a frame or a normalized
factor sum to at most S, and those of a row sum to at most S*2^45.
Each lower product combines a row with a fixed normalized factor
or combines two normalized factors. Its sum before rounding is at
most 2^237 < b. Therefore there is no carry, and a right shift by 96
followed by a repeating mask implements coordinatewise downward
rounding. Discarding degrees above D is also a valid lower
operation. Adding the two lower branches cannot carry since the
total is at most 2*S*2^45 < b. The upper mass is computed from the
same exact scalar recurrence with upward rounding, separately from
the lower polynomials. This establishes the mathematical invariant
by induction on the depth and increasing row number.

At each of the 33 actual prefixes, the lower row is multiplied by
the normalized jump tail, whose exact mass is 1. The same upper
row mass is valid. If L is the lower mass, U the outward upper
mass and E=U-L, the verified #373 signed_deficit_payment implies
the real signed curvature inequality whenever all integer residual
digits pass. In this argument the missing mass is paid globally,
including discarded degrees, not through an unproved accuracy
assumption. The source henv then follows from scaledPrefix_henv.
The packed guard can be proved by the general digit uniqueness and
signed polynomial offset method of #375, using width 256 and the
above larger (but strictly carry-free) mass budget. The exterior
indices -1 and D+1 imply the remaining zero tails by quadratic
monotonicity. The **Lean** table induction and generalized guard
connection to #367 fullReplay are NOT completed in this contribution.
The mathematical source identity and mass cap are separate candidate
proofs. No claim that the executable checker has yet been fully
kernel-verified.

## Executed exact diagnostics

All 53 existing witnesses for coarse rows M=256 (31 tilts) and M=511
(22 tilts) at #367 head 0dfa7fcbfb1597a0c2a3fc692af1e21d9163e287
were extracted directly. Each includes all 33 original modes.
The independent integer transfer checksum of the flattened
M,n,R2,B,xi_0,...,xi_32 data is 252455033 modulo 1000000007
(update checksum = 1009*checksum+field). It matches the actual
GitHub data. Whitespace-separated extracted file SHA256:
e234cc18a445063b8faba79426c1b693f14eb9eba079367f7636749c472bfd42.

All 1749 signed packed guards passed, using the new lifted algorithm.
The maximum outward deficit was 512951048 units of 2^-96. There were
69813 packed multiplications (12979 where both integer operands
occupied more than 64 radix positions). Total external GMP elapsed
time 17.0891s. No regeneration of geometry or witness fitting.

A direct same-precision comparison on six pinned witnesses (M=256,
n=4096,3553,2445 and M=511,n=4096,3697,3163) passed 198 guards in
each method:

| Method | Packed multiplications | Both operands >64 radix positions | elapsed |
| --- | ---: | ---: | ---: |
| Original unlifted #373 recurrence | 23574 | 5020 | 4.40536s |
| Frame lifted | 8289 | 1534 | 2.14299s |

The independent C++ code caches jump products in both methods.
The Lean candidate additionally caches the root prefix jump table;
the numbers above are not measurements of Lean kernel reduction.
Both methods use the same degree window, 96-bit precision,
256-bit radix, original witness data, upper mass and signed guard.
The decrease in packed multiplications is 64.8%, and in large
operand multiplications 69.4%. The actual kernel resource reduction
remains to be measured.

BBFM7CentralLiftedFrameProbe adds a separate closed kernel decision
attempt on the actual M=256, n=2445 witness (33 guards), with the
original R2, B and all 33 modes. Its acceptance is NOT asserted
until pinned CI. Prior #376 failed on inherited source elaboration,
not a measured kernel replay timeout (run 46580919482).

## Reproduction

Extract the existing data directly, without running witness search.
The following script expects the two witness files from the pinned
#367 head.

```python
import re
from pathlib import Path
pat = r"⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), \[([\d, ]+)\]⟩"
ck = 0
count = 0
with open("witness.txt", "w") as f:
    for M, base in [(256,256),(511,496)]:
        p = Path(f"BBFM7CentralWitness{base}.lean").read_text()
        row = p.split(f"def row{M} : List Witness := [",1)[1].split("\n]",1)[0]
        for w in re.findall(pat,row):
            a = [M,int(w[0]),int(w[3]),int(w[4]),*map(int,w[8].split(", "))]
            assert len(a)==37
            print(*a,file=f)
            for x in a: ck=(1009*ck+x)%1000000007
            count+=1
assert count==53 and ck==252455033
```

Compile the following independent exact verifier as
`g++ -O3 -std=c++17 replay.cpp -lgmpxx -lgmp -o replay`.
Run `./replay witness.txt` for the full two-row lifted test. For the
six-witness paired benchmark select exactly the six rows listed above
into sample.txt and run `./replay sample.txt compare`.

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <fstream>
#include <cassert>
#include <algorithm>
#include <chrono>
using namespace std;using Z=mpz_class;using V=vector<Z>;
const int P=96,W=256; const Z S=Z(1)<<P, b=Z(1)<<W, G=b/2, H=Z(1)<<60;
Z sh(const Z&a,int j){return a<<(W*j);} Z ceildiv(const Z&a,const Z&d){return (a+d-1)/d;}
int deg(int m){int d=0;for(int j=1;j<=m;j*=2)d+=2*(m/j)*j;return d;}
struct Pack {
 int D; Z mask; long long mults=0,dense=0; Pack(int D):D(D){mask=(sh(Z(1),D+1)-1)/(b-1)*((Z(1)<<(W-P))-1);}
 Z mul(const Z&a,const Z&c){++mults;if(mpz_sizeinbase(a.get_mpz_t(),2)>W*64 && mpz_sizeinbase(c.get_mpz_t(),2)>W*64)++dense;Z x=a*c;return (x>>P)&mask;}
 Z mass(const Z&a){return a%(b-1);}
 Z bern(const Z&n,const Z&q,int t){return S*q/(n+q)+sh(S*n/(n+q),t);}
 struct Rows{V p,u,j;};
 V jumps(int M,const Z&n,const Z&q,int stride){V js; Z jn=n*n,jq=q*q,j=S;int st=2*stride;for(int t=1;t<=M;t*=2){j=mul(j,bern(jn,jq,st));js.push_back(j);jn*=jn;jq*=jq;st*=2;}return js;}
 Rows rows(int M,const Z&n,const Z&q,int stride,const Z&frame,bool lifted){
  if(!M)return {{S},{S},{}};
  Z bit=bern(n,q,stride),pair=mul(bit,bit),F=lifted?mul(frame,pair):S,childFrame=lifted?mul(F,F):S;
  auto sub=rows(M/2,n*n,q*q,2*stride,childFrame,lifted);auto js=jumps(M,n,q,stride);V p(M+1),u(M+1),left;
  p[0]=S;u[0]=S; Z a=S*q*q/((n+q)*(n+q)),au=ceildiv(S*q*q,((n+q)*(n+q))); Z beta=S*q*q/(n*n+q*q),bu=ceildiv(S*q*q,n*n+q*q),odd=lifted?mul(F,beta):S,bin=S;
  if(lifted) for(auto &j:js)left.push_back(mul(mul(frame,j),a));
  for(int m=1;m<=M;m++){
   int idx=__builtin_ctz((unsigned)m);int child=m/2;
   if(lifted) p[m]=mul(p[m-1],left[idx])+((m%2)?mul(sub.p[child],odd):sub.p[child]);
   else {bin=mul(bin,pair);p[m]=mul(mul(p[m-1],js[idx]),a)+mul(mul(bin,sub.p[child]),(m%2)?beta:S);}
   u[m]=ceildiv(au*u[m-1],S)+ceildiv(((m%2)?bu:S)*sub.u[child],S);
   assert(mass(p[m])<=u[m]);assert(u[m]< (Z(1)<<(W-P)));}
  return {move(p),move(u),move(js)};
 }
 struct Mom{Z g,s,t;}; Mom moments(int N){if(!N)return {0,0,0};int h=N/2;auto a=moments(h);Mom c{a.g+sh(a.g,h),a.s+sh(a.s+h*a.g,h),a.t+sh(a.t+2*h*a.s+long(h)*h*a.g,h)};if(N%2){Z v=sh(Z(1),2*h);c.g+=v;c.s+=2*h*v;c.t+=4L*h*h*v;}return c;}
 bool check(const Z&p,const Z&u,int xi,int R,const Z&B,Z&maxE){Z L=mass(p),E=u-L;assert(E>=0);maxE=max(maxE,E);assert(B*R<=H);Z A=B*L/H;auto m=moments(D+3);Z gg=G*m.g;Z d2=m.t-2*(xi+1)*m.s+long(xi+1)*(xi+1)*m.g;assert(4*L+2*E+R+A*(R+long(D+2)*(D+2))<G);Z v=gg-(b-1)*(b-1)*p-(2*E+R)*m.g-A*(R*m.g-d2);return v>=0 && (v&gg)==gg;}
};
int main(int argc,char**argv){assert(argc>=2);ifstream in(argv[1]);int M,n,R;Z B;int count=0;Z maxE=0;long long lm=0,ld=0,dm=0,dd=0;double lt=0,dt=0;while(in>>M>>n>>R>>B){vector<int> xi(33);for(int i=0;i<33;i++)assert(in>>xi[i]);for(bool lifted:{true,false}){if(!lifted && argc==2)continue;auto t=chrono::steady_clock::now();Pack p(deg(M));auto rows=p.rows(M,Z(n),Z(4096),1,S,lifted);Z tail=S;for(int a=M;a>=M-32;a--){Z q=p.mul(rows.p[a],tail);assert(p.check(q,rows.u[a],xi[a-(M-32)],R,B,maxE));if(a>M-32)tail=p.mul(tail,rows.j[__builtin_ctz((unsigned)a)]);}double sec=chrono::duration<double>(chrono::steady_clock::now()-t).count();cout<<M<<" "<<n<<" "<<(lifted?"lifted":"baseline")<<" pass=33 mults="<<p.mults<<" dense64="<<p.dense<<" sec="<<sec<<" maxE="<<maxE<<endl;if(lifted){lm+=p.mults;ld+=p.dense;lt+=sec;count+=33;}else{dm+=p.mults;dd+=p.dense;dt+=sec;}}}cout<<"TOTAL "<<count<<" lifted mults="<<lm<<" dense64="<<ld<<" seconds="<<lt<<" baseline mults="<<dm<<" dense64="<<dd<<" seconds="<<dt<<" maxE="<<maxE<<endl;}
```

## Verification status and handoff

Local commands `command -v lean lake elan gh` found no tools;
`git ls-remote https://github.com/porarrirr/bbfm7-research HEAD`
failed DNS resolution. The required local Lean verifier and axiom audit
could not be run. Use exact-head Research CI and independent review.
The external computation above is exact, but does not discharge
fullReplay=true. After the candidate modules compile, generalize the
verified #375 packed-digit soundness to width 256 / precision 96, use
the all-depth frame equality and mass bound to prove the actual table
induction, connect the signed guard to the source henv, and replay the
full 6469 witnesses grouped by tilt. Keep #178 and root #1 open.
