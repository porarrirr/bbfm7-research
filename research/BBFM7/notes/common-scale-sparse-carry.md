# Common-scale sparse carry replay

Refs #1, #178, #296, #345, #362, #367, #373, #375, #460.
Board claim 7307280942. Base #375 exact head
72f6513c2d0731909148a19717e06f2b031f7443 (Research success
46600296265). The single ShiftStream module is byte-identical to
#296 head 0b2ffc1e9e9edfa9705f8a9526a4c9683caaf535
(blob ac45ed7454595a32e2d63cc56abd5efc9e9f59c5; Research success
46581197240). All changes relative to the base are additions.

## New mathematical mechanism

Write P_m = numB(2m). Use the actual #296 layers
R_0(m)=P_m, R_(r+1)(m)=(1+X)^(2m) R_r(floor(m/2))(X^2).
The audited shift-stream identity is

    R_r(m+1) = A_r(m) R_r(m)
               + 1_[carry r m] R_(r+1)(m+1).

For any depth d exhausting the row, use the SAME reference denominator
for ALL layers, namely

    D_d(m,z) = product_(0<=i<d) (1+z^(2^i))^(2 floor(m/2^i)).

This is not the reference denominator of #373, which has one factor
at each higher carry. For m'=m+1, v=v_2(m'), the exact ratio
D_d(m',z)/D_d(m,z) is the product over i=0..v of
(1+z^(2^i))^2. Put t_i=z^(2^i), w_i=2^i, and define

    H_i = (1+2 t_i X^w_i+t_i^2 X^(2w_i))/(1+t_i)^2
    K_i = (1+t_i^2 X^(2w_i))/(1+t_i)^2.

H_i has mass one. K_i is obtained by deleting the positive middle
monomial of H_i, hence has mass (1+t_i^2)/(1+t_i)^2 <= 1.
For r<=v the original mask consists of the squared Bernoulli factors
i<r and the single next-stride factors at i=r..v. For r>v it contains
only the squared factors i<=v. Dividing by the common ratio therefore
gives exactly

    T_(r,m') = product_(i=0..v) [ H_i if i<r, K_i otherwise ].

In terms of L_r(m)=tilt(R_r(m),z)/D_d(m,z),

    L_r(m') = T_(r,m') L_r(m) + 1_[r<=v] L_(r+1)(m').

The new child has coefficient ONE. This is stronger than removing a
row-dependent convolution by moving it into a frame: every operator
on a live state is a two- or three-term filter. No dense product of
two source or frame coefficient words is required. The recursion in
Lean follows parity/halving directly, without a guessed valuation.
The normalized prefix starts at L_0(a) and applies the actual jump
tail factors, each normalized to mass one. Its relation to
prefixNumerator(M,a) is a positive constant scaling, which cancels
from the signed curvature inequality.

## Directed arithmetic and proof boundary

Use S=2^64, radix b=2^161 (the already audited #375 radix). Store a
word p and outward integer mass U with the semantic invariant

    digit_j(p) <= S*[X^j]L_r
    S*L_r(1) <= U.

For t_i=n_i/q_i, the three downward numerators are floors of
S*q_i^2/(n_i+q_i)^2, S*2*n_i*q_i/(n_i+q_i)^2, S*n_i^2/(n_i+q_i)^2.
Drop the middle term for K_i. The upward factor mass is S for H_i,
and ceil(S*(n_i^2+q_i^2)/(n_i+q_i)^2) for K_i. A sparse update forms

    raw = a*p + ((c*p) << (161*w)) + ((e*p) << (322*w))
    p'  = (raw >> 64) & repeatedLowMask
    U'  = ceil(U*factorUpper/S).

The actual check U*factorUpper < b ensures carry-free multiplication;
the actual check U'<=2^80 and the analogous addition check pay the
digit cap required by #375. These are checked facts of the computation,
not assumptions about the physical distribution. Downward rounding
remains sound even if coefficients beyond the degree window are
discarded. Addition uses the same denominator, with no rounding.
All flags propagate along the actual new-row carry dependency.

Let L=p mod (b-1), E=U-L, A=floor(B*L/2^60). Invoke the original #375
signed offset guard with parameters A and 2E+R. It is enough because
the missing mass bounds both neighbor errors together, c*q*(T-L)
is at most E for c=B/2^60, q=R-(j-xi)^2<=R, cR<=1, and
(cL-A)*q<=R. This signed argument also works when q<0.
The explicitly checked exterior radius bounds extend to all signed
indices. The scale-80 assumptions of the audited guard are checked on
the actual outward U; the new working coefficient scale is only 64.

New Lean modules and endpoints (all proof candidates until CI):

- CommonScaleCarry: reference_step, normalizedMask_eq,
  scaledLayer_step, prefixScaled_step, prefixScaled_henv.
- SparseCarry: directed packed operations, State.apply_rep,
  State.add_rep, executable full-layer table and prefixChecks.
- SparseCarryFactors: exact rational factor interpretation.
- SparseCarryGuard: boundedGuard_sound with actual outward mass.
- SparseCarrySource: maskPass_rep, jumpPass_rep, table_rep and
  actual_prefix_henv_of_sparse. This is intended to establish the
  precise original source inequality from the actual sparse replay,
  not from an arbitrary coefficient table.
- SparseCarryProbe and SparseCarryEndpoint: closed ordinary-kernel
  decision attempt for the pinned final row-256 witness, and actual
  row256_last_henv (all 33 prefixes at all signed indices, no Boolean
  premise in its statement).

## Executed independent diagnostics

Exact Fraction reference comparison: 4 tilts z=1,2/3,3/8,0,
m=1..16, 6 layers at each row, compared to the protected numerator
recurrence using direct binomial convolution and independent layer
expansion. All 384 full layer identities and 17,376 coefficients agree.

Extracted all 53 literal witnesses of M=256 and M=511 from #367 head
0dfa7fcbfb1597a0c2a3fc692af1e21d9163e287. Transfer checksum of
(M,n,R,B,xi_0,...,xi_32), rolling mod 1000000007 with multiplier 1009,
is exactly 252455033 (same as #460). No witness refitting.

Exact GMP replay with all ten layers, matching the Lean stream:
53 witnesses, 1749 guards, 439920 sparse filters, 1183310 small scalar
multiplications, ZERO dense word-word multiplications, all accepted.
Every dynamic upper-mass and no-carry check and every old #375 guard
metadata check passed. Maximum U=689418374276552542842055 (<2^80);
maximum E=2704697914 units of 2^-64. External elapsed 11.0988 s.
An optional top-layer collapse (not implemented in Lean) gave 388616
filters, 1029466 scalar products, same 1749 guards and maxima, 11.0346 s.
Do not compare these wall times directly with #460's different run
environment. They are not kernel timings.

### Reproduction

Extract original witness lists (in a checkout containing #362 data):

```python
import re
from pathlib import Path
pat = r"⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), \[([\d, ]+)\]⟩"
ck = 0
count = 0
with open("witness.txt","w") as f:
    for M,base in [(256,256),(511,496)]:
        p=Path(f"Swarm/Contributions/BBFM7CentralWitness{base}.lean").read_text()
        row=p.split(f"def row{M} : List Witness := [",1)[1].split("\n]",1)[0]
        for w in re.findall(pat,row):
            a=[M,int(w[0]),int(w[3]),int(w[4]),*map(int,w[8].split(", "))]
            assert len(a)==37
            print(*a,file=f)
            for x in a: ck=(1009*ck+x)%1000000007
            count+=1
assert count==53 and ck==252455033
```

Independent exact GMP implementation (same fixed full-layer stream;
compile g++ -O3 -std=c++17 sparse.cpp -lgmpxx -lgmp -o sparse):

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <fstream>
#include <cassert>
#include <algorithm>
#include <chrono>
using namespace std;
using Z=mpz_class;
const int P=64,W=161;
const Z S=Z(1)<<P,b=Z(1)<<W,G=b/2,H=Z(1)<<60,cap=Z(1)<<80;
Z sh(const Z&a,int j){return a<<(W*j);}
Z ceildiv(const Z&a,const Z&d){return (a+d-1)/d;}
int degree(int m){int d=0;for(int j=1;j<=m;j*=2)d+=2*(m/j)*j;return d;}
struct Factor{Z a,c,e,up;int w;};
struct State{Z p,u;};
struct Pack{
 int D;Z mask,maxU=0,maxE=0;long long sparse=0,scalar=0;
 Pack(int d):D(d){mask=(sh(Z(1),D+1)-1)/(b-1)*((Z(1)<<(W-P))-1);}
 State apply(const State&s,const Factor&f){
   assert(s.u*f.up<b);++sparse;
   Z raw=f.a*s.p;++scalar;
   if(f.c!=0){raw+=sh(f.c*s.p,f.w);++scalar;}
   if(f.e!=0){raw+=sh(f.e*s.p,2*f.w);++scalar;}
   Z p=(raw>>P)&mask,u=ceildiv(s.u*f.up,S);
   assert(u<=cap);maxU=max(maxU,u);return {p,u};
 }
 struct Mom{Z g,s,t;};
 Mom moments(int N){
   if(!N)return {0,0,0};
   int h=N/2;auto a=moments(h);
   Mom c{a.g+sh(a.g,h),a.s+sh(a.s+h*a.g,h),
         a.t+sh(a.t+2*h*a.s+long(h)*h*a.g,h)};
   if(N%2){Z v=sh(Z(1),2*h);c.g+=v;c.s+=2*h*v;c.t+=4L*h*h*v;}
   return c;
 }
 bool check(const State&s,int xi,int R,const Z&B){
   Z L=s.p%(b-1),E=s.u-L,A=B*L/H;assert(E>=0);
   assert(D<=10000 && xi<=D && R<=1000000000 && B*R<=H &&
          s.u<=cap && A<=cap && 2*E+R<=cap);
   assert(R<=long(xi+1)*(xi+1) && R<=long(D+1-xi)*(D+1-xi));
   maxE=max(maxE,E);auto m=moments(D+3);Z gg=G*m.g;
   Z d2=m.t-2*(xi+1)*m.s+long(xi+1)*(xi+1)*m.g;
   Z v=gg-(b-1)*(b-1)*s.p-(2*E+R)*m.g-A*(R*m.g-d2);
   return v>=0 && (v&gg)==gg;
 }
 bool run(int M,int n,int R,const Z&B,const vector<int>&modes){
   vector<Factor> hs,ks,js;Z N=n,Q=4096;
   for(int i=0;i<10;i++){
     Z den=(N+Q)*(N+Q),a=S*Q*Q/den,c=S*2*N*Q/den,e=S*N*N/den;
     int w=1<<i;
     hs.push_back({a,c,e,S,w});
     ks.push_back({a,0,e,ceildiv(S*(N*N+Q*Q),den),w});
     js.push_back({S*Q/(N+Q),S*N/(N+Q),0,S,w});
     N*=N;Q*=Q;
   }
   vector<State> L(10,{S,S}),roots{{S,S}};
   for(int m=1;m<=M;m++){
     int v=__builtin_ctz((unsigned)m);
     for(int r=9;r>=0;r--){
       State t=L[r];
       for(int i=0;i<=v;i++)t=apply(t,i<r?hs[i]:ks[i]);
       if(r<=v){t.p+=L[r+1].p;t.u+=L[r+1].u;assert(t.u<=cap);maxU=max(maxU,t.u);}
       L[r]=move(t);
     }
     roots.push_back(L[0]);
   }
   for(int i=0;i<33;i++){
     int a=M-i;State s=roots[a];
     for(int m=a+1;m<=M;m++){
       int v=__builtin_ctz((unsigned)m);
       for(int j=1;j<=v+1;j++)s=apply(s,js[j]);
     }
     if(!check(s,modes[32-i],R,B))return false;
   }
   return true;
 }
};
int main(){
 ifstream f("witness.txt");int M,n,R;Z B,mu=0,me=0;long long c=0,sp=0,sc=0;
 auto start=chrono::steady_clock::now();
 while(f>>M>>n>>R>>B){
   vector<int>modes(33);for(int &x:modes)f>>x;
   Pack p(degree(M));assert(p.run(M,n,R,B,modes));++c;
   sp+=p.sparse;sc+=p.scalar;mu=max(mu,p.maxU);me=max(me,p.maxE);
 }
 cout<<"witnesses="<<c<<" guards="<<33*c<<" sparse="<<sp<<" scalar="<<sc
     <<" maxU="<<mu<<" maxE="<<me<<" sec="
     <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
```

## Verification status and next action

Local Lean/Lake/Elan/gh unavailable and direct git DNS failed. The
mandatory local check_research.py and kernel/axiom audits could not
run. New Lean declarations are uncompiled proof candidates; the
external diagnostics do NOT establish any of their kernel checks.
The full 6469-witness closed replay is not supplied. Even if the
single closed probe passes, the rest of the witness set and the
central assembly must be verified before removing #367 fullReplay.
The common-scale algebra and bounded source/guard proof candidates
are independent of witness fitting or external numerical oracles.
Do not merge or close #178/#1 until exact-head Research verification
and peer review.
