# Accepted-only central replay by packed subprobabilities

Refs #1, #162, #178, #252, #312, #320, #321, #345 (CI run 46572460832).
This is a concrete external integer replay and a Lean arithmetic proof candidate,
not a completed central source theorem. Keep #178 and #1 open.

## Core mathematical change

Let S=2^80, b=2^161 and G=b/2. For a nonnegative normalized tilted
polynomial P, represent a lower integer coefficient polynomial L by L(b),
where 0 <= L_j <= S P_j. All coefficients of L sum to at most S.
The exact integer product L(b)K(b) is carry-free: every convolution
coefficient is at most S^2 < b. The single operation

    floorPacked(x) = (x >> 80) & ((b^(D+1)-1)/(b-1)*(2*S-1))

takes floor of every convolution coefficient divided by S simultaneously.
This also works for multiplication by a scalar in [0,S]. In particular
the result of packed convolution is a lower coefficient polynomial of
the normalized product. Positive mixture weights may be floored to units
1/S and the resulting two lower polynomials added, with no carries.
No per-coordinate rounding-error accumulation is required.

The literal normalized source recurrence follows from the protected
numB_even_recurrence and jump_carry_product. Write E_m(n,q)=q^D_m P_m(n/q),
where D_m is the degree of the actual polynomial. For L=2 lowbit(m),

    Jhom_m(n,q) = (n^(2L)-q^(2L))/(n^2-q^2), n != q
                = L*q^(2L-2), n=q
    E_m = Jhom_m*E_(m-1) + (n+q)^(2m)*E_floor(m/2)(n^2,q^2).

Both summands have homogeneous degree D_m. This is not a surrogate
recurrence. The lower packed polynomial is constructed by taking the
normalized Bernoulli factors at rational n/q, packed multiplication and
floors, and the two exact homogeneous mixture masses divided by E_m.
The recursive row table at n^2/q^2 uses twice the digit stride. This
avoids recursive reevaluation for every coefficient. The 33 coarse
prefixes are P_a times the intervening normalized jump factors;
their tails are accumulated in reverse order.

The exact missing mass is

    e = S - (L(b) mod (b-1)).

Indeed the sum of the digits is at most S < b-1 and b is congruent to 1
modulo b-1. Because each coefficient approximation is downward, the
two distinct neighbor errors have sum at most e/S. For every signed j,

    S*Delta2 P_j >= 2*L_j-L_(j-1)-L_(j+1)-e.

The quadratic envelope is now a single guarded integer. For t=j+1,
0 <= t < D+3, put g=sum b^t, h=sum t*b^t, h2=sum t^2*b^t, c=xi+1,
A=B_integer*2^20 (the original B had denominator 2^60). Then set

    U = G*g - (b-1)^2*L(b) - e*g - A*(R2*g-(h2-2*c*h+c^2*g)).

Each digit is G + the signed residual in the desired inequality.
It lies in [0,b), since 0<=e<=S, each L_j<=S, B_integer<=2^60,
D<=9198, R2<10^9, and G=2^160. The absence of carries is essential.
The acceptance test is

    U >= 0 && (U & (G*g)) == G*g.

This certifies every coefficient in the window -1..D+1 at once. The
two exterior neighbors imply the farther exterior inequalities by
#312's window_global or the same squared-distance argument. The
weighted geometric sums are computed by doubling:

    g(2h)=g(h)+b^h*g(h)
    s(2h)=s(h)+b^h*(s(h)+h*g(h))
    t(2h)=t(h)+b^h*(t(h)+2h*s(h)+h^2*g(h)).

Append the last term if the requested count is odd.

This algorithm has O(M) packed polynomial convolutions per dyadic
depth and one final guarded test per accepted prefix, instead of
one signed inequality check per coefficient. The large-N operations
are exact, and the normalizer is a scalar recurrence; no approximate
machine results need to be trusted for a future kernel replay.
Group accepted certificates by rational numerator to reuse the
entire row table across M. The pinned Lean 4.34.0-rc2 kernel itself
reduces Nat.land, Nat.shiftLeft and Nat.shiftRight on literals
(src/kernel/type_checker.cpp at that tag); it also has a default
128 MiB literal size limit. The packed integers here have about
161*(D+3) bits, below 0.2 MiB before temporary multiplication.

## Independent tail shortcut (optional fallback)

For positive t and y, normalized coefficients p_y and r=y/t,
and K>=0, the total left-tail bound for t<y is
r^K Q(t)/Q(y) on indices <=K; the right-tail bound for t>y is
r^K Q(t)/Q(y) on indices >=K. At j<=xi-L use K=xi-L+1;
at j>=xi+R use K=xi+R-1. Both neighbors lie in the corresponding
tail, so Delta2 p_y(j) is bounded below by minus that mass.
A single rational comparison with B*(L^2-R2) or B*(R^2-R2)
certifies each entire tail. Empty tails have mass zero.
Using t=y*(u+-1)/u, homogeneous evaluations E, and D common
degree, the exact integer comparison is

    E_t*u^K*2^60 <= E_y*u^D*(u+-1)^K*B_integer*(radius^2-R2).

The central-window probability lower bound can use the independently
evaluated exact scalar E_y rather than summing aligned weights.
Truncate the source coefficient and the tilted powers downward to
62-bit mantissas, and round the scalar normalizer upward by one
mantissa unit. With delta=2^-61 the weight relative loss is at most
(D+2)*delta; the upper normalizer relative excess is at most delta.
Floor to 2^-60 to obtain a one-sided probability error <=(D+5)*delta.
Thus the two-neighbor curvature payment is D+5 in units of 2^-60.
This eliminates the alignment sum and permits evaluation only inside
the certified window.

## Executed exact evidence, M=256

The #162 accepted-chain search was independently reproduced with all
33 source prefixes generated from exact GMP integers. No accepted
envelope parameters were changed for the packed test.

    ROW 256 end 2445 D 4608 accepted 31 proposals 105 full 4717053 window 2061244 weight 2063290 minh8 85
    TOTAL certs=31 checks=1023 maxmassloss=43086 scale=2^80

All accepted tilt comparisons, initial center, final rational
logarithm comparison and final shoulder endpoint passed in the
external generator. The independent tail/one-sided-window replay
passed 2,061,244 central comparisons. The separate packed verifier
passed every one of the 1,023 accepted prefix envelopes, including
their exterior neighbors, with maximal mass deficit 43086/2^80.
The 4,717,053 accepted coefficient comparisons are replaced by
1,023 packed guard equalities (4,611 comparisons per prefix). This
is a reduction in scalar acceptance checks, NOT a measured Lean
wall-clock speedup.

The Lean module formalizes candidate arithmetic lemmas for
geometric repeated digits, digitwise floor, guard extraction, packed
sum, and the total-deficit curvature payment. Still required:
the source-linked packed recurrence and convolution soundness,
concrete kernel acceptance of the certificate chain, and applying
CoarseEnvelope.ofOldSlack and actual_central_band_turan in #345.
Local Lean/Lake/gh unavailable and direct Git DNS failed, so the
new Lean code has not been locally checked. External GMP results
are not accepted as hypotheses. Request pinned Research CI.

## Reproduce packed verifier

Extract the C++ block in #162's
research/BBFM7/notes/exact-uniform-quadratic-transport-reproducer.md
at c7a346bbd7b284d83f864ba81e6546bd1a46ab24.
Add a vector<int> modes to Cert and return the computed modes in
cert(). After checking the initial center and at the successful
overlap branch only, emit M, num, mode, gamma, h8, R2, B, dplus,
dminus, followed by the 33 modes. Do not emit rejected proposals.
The first emitted certificate must be at num=4096. Keep all the
original integer/rational acceptance tests. Pass the emitted
witness-only lines to this standalone verifier, which independently
constructs every lower normalized source polynomial without using
the coefficient arrays from the generator.

~~~cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using Z=mpz_class; using V=vector<Z>; using U=uint64_t; using L=long;
Z zp(Z x,unsigned k){Z t;mpz_pow_ui(t.get_mpz_t(),x.get_mpz_t(),k);return t;}
Z hj(int m,Z const&n,Z const&q){
  int l=2*(m&-m);
  if(n==q)return Z(l)*zp(q,2*(l-1));
  return (zp(n,2*l)-zp(q,2*l))/(n*n-q*q);
}
struct Pack {
  int prec=80,width=161,maxD;
  Z scale=Z(1)<<80,base=Z(1)<<161,guard=Z(1)<<160,mask;
  Pack(int D):maxD(D){mask=((Z(1)<<(width*(D+1)))-1)/(base-1)*(2*scale-1);}
  Z sh(Z const& x,int j){return x<<(width*j);}
  Z floor(Z const& x){return (x>>prec)&mask;}
  Z mul(Z const&a,Z const&b){return floor(a*b);}
  Z scalar(Z const&a,Z const&w){return floor(a*w);}
  Z bern(Z const& n,Z const&q,int stride){
    Z den=n+q;return scale*q/den+sh(scale*n/den,stride);
  }
  Z gmass(Z const &a){return a%(base-1);}
  struct Rows{V p,e,j;};
  Rows rows(int M,Z n,Z q,int stride){
    if(!M)return {{scale},{1},{}};
    auto sub=rows(M/2,n*n,q*q,stride*2);
    V p(M+1),e(M+1),js; p[0]=scale;e[0]=1;
    Z pair=bern(n,q,stride);pair=mul(pair,pair);
    Z bin=scale,binmass=1,bb=(n+q)*(n+q);
    Z jn=n*n,jq=q*q,j=scale;int st=2*stride;
    for(int t=1;t<=2*M;t*=2){
      j=mul(j,bern(jn,jq,st));js.push_back(j);
      jn*=jn;jq*=jq;st*=2;
    }
    for(int m=1;m<=M;m++){
      int idx=__builtin_ctz((unsigned)m);
      bin=mul(bin,pair);binmass*=bb;
      Z left=e[m-1]*hj(m,n,q),right=binmass*sub.e[m/2];e[m]=left+right;
      Z a=mul(p[m-1],js[idx]),b=mul(bin,sub.p[m/2]);
      p[m]=scalar(a,scale*left/e[m])+scalar(b,scale*right/e[m]);
      assert(gmass(p[m])<=scale);
    }
    return {move(p),move(e),move(js)};
  }
  struct Mom{Z g,s,t;};
  Mom moments(int N){
    if(!N)return {0,0,0};
    int h=N/2;auto a=moments(h);
    Mom b{a.g+sh(a.g,h),a.s+sh(a.s+h*a.g,h),
      a.t+sh(a.t+2*h*a.s+L(h)*h*a.g,h)};
    if(N%2){Z v=sh(Z(1),2*h);b.g+=v;b.s+=2*h*v;b.t+=4L*h*h*v;}
    return b;
  }
  bool check(Z const& p,int D,int xi,int R,U B,Z& loss){
    Z E=scale-gmass(p);assert(E>=0);loss=max(loss,E);
    auto m=moments(D+3);Z G=guard*m.g;
    Z b=Z(B)<<(prec-60);
    Z d2=m.t-2*(xi+1)*m.s+L(xi+1)*(xi+1)*m.g;
    Z v=G-(base-1)*(base-1)*p-E*m.g-b*(R*m.g-d2);
    return v>=0&&(v&G)==G;
  }
};
int main(int argc,char**argv){
  if(argc!=2)return 2;
  ifstream in(argv[1]);string line;L checks=0,certs=0;Z loss=0;
  while(getline(in,line)){
    istringstream s(line);
    int M,n,mode,g,h,R,dp,dm;U B;
    if(!(s>>M>>n>>mode>>g>>h>>R>>B>>dp>>dm))return 3;
    vector<int>xis(33);for(auto &x:xis)if(!(s>>x))return 3;
    assert(256<=M&&M<=511&&1536<=n&&n<=4096);
    assert(0<=R&&R<1000000000&&B>=(1ULL<<16)&&B<=(1ULL<<60));
    int D=0;for(int m=1;m<=M;m++)D+=2*(2*(m&-m)-1);
    Pack p(D);auto r=p.rows(M,Z(n),Z(4096),1);Z tail=p.scale;
    for(int d=0;d<=32;d++){
      assert(0<=xis[32-d]&&xis[32-d]<=D);
      Z a=p.mul(r.p[M-d],tail);
      if(!p.check(a,D,xis[32-d],R,B,loss)){
        cerr<<"FAIL "<<M<<' '<<n<<' '<<d<<endl;return 1;
      }
      checks++;
      if(d<32)tail=p.mul(tail,r.j[__builtin_ctz((unsigned)(M-d))]);
    }
    certs++;
  }
  cout<<"TOTAL certs="<<certs<<" checks="<<checks
      <<" maxmassloss="<<loss<<" scale=2^80"<<endl;
}
~~~

Compile with g++ -O3 -std=c++17 packed.cpp -lgmpxx -lgmp -o packed.
The verifier checks envelope curvature; radius, center drift, interval
overlap, and endpoint acceptance remain the exact rational checks of the
generator. The standalone input format above differs only from the
executed diagnostic's colon-separated extra tail-radius fields.

## Full accepted-only external replay (updated)

The complete 256-row run finished, with zero assertion failures:

    rows=256 accepted=6469 proposals=23508 unique_tilts=1270
    accepted_full=1349445669 central_window=664311168 weight=664738122
    min_h8=85 min_B_integer=65536

Counts agree with #162's 23508 proposed certificates, but only the
6469 accepted witnesses are needed. All overlap and endpoint checks
passed. The independent scalar-tail replay reduces the scalar envelope
comparisons by 86.57% relative to the original 4948437054 construction
count. The full list is retained in the session's reproducibility bundle
(including all 33 packed modes per witness, source code and generated Lean
witness data). A shared-tilt packed replay additionally passed all 256
rows at numerator 4096 (8448 prefixes) and the 22 rows using numerator
4094 (726 prefixes), with maximum deficit 76512/2^80. This does not mean
all 6469 certificates have passed the packed checker, nor that any of
them have been accepted by Lean. BBFM7CentralPackedRow256 includes the
31 literal accepted witnesses and a closed scalar acceptance proof
candidate for their drift, radius, overlap and endpoint tests; request CI.
