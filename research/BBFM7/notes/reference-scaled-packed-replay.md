# Reference-denominator scaled packed replay

Refs #1, #178, #345, #362, #363, #367. Claim 7301348090; distinct
from the homogeneous mass claim 7301342514 and digit soundness
claim 7301309556. Base is pinned CI-successful #345 da05c19
(Research 46572460832). No existing base file modified.

## Mathematical change

Put P_m=numB(2m), J_m=jump(m-1), T_m=tailFactor(m,0), and
R_m(z)=(1+z)^(2m) T_m(z). The latter is the full reference
denominator, NOT the numerator mass or the degree-D_m homogeneous
evaluation. The protected tailFactor_top_step and literal
SourcePathKernel.tail_split give

    R_m = (1+z)^2 J_m(z) R_(m-1)
    R_m = (1+z)^(2m) (1+z^2)^(m mod 2) R_floor(m/2)(z^2).

The odd-row factor is essential. With F_m(X)=P_m(zX)/R_m(z),
Jhat_m(X)=J_m(zX)/J_m(z), and H(X)=(1+zX)/(1+z), exactly

    F_m = alpha Jhat_m F_(m-1) +
          beta_m H^(2m) F_floor(m/2)(X^2),
    alpha = 1/(1+z)^2,
    beta_m = 1/(1+z^2)^(m mod 2).

No exact homogeneous numerator masses or mixture ratios are
required at ANY depth. Both coefficients lie in [0,1] for z>=0.
The total mass obeys the same scalar recurrence with Jhat and H
removed. Its starting value is 1. The source partition count
C_0=1, C_m=C_(m-1)+C_floor(m/2) bounds it above by induction.
C_511=2290267226<2^32. For the actual prefix Q_{M,a}, use
Q_{M,a}(zX)/(R_a(z) tailFactor(M,a)(z)). This is the normalized
tail times F_a and has exactly the same total mass as F_a.
Thus the lower packed prefix and an upper scalar mass can be
computed independently, without normalizing any prefix.

## Signed deficit checker

Use S=2^96, b=2^256, G=b/2. Lower integer digits l_i satisfy
0<=l_i<=S f_i, where f_i are coefficients of a reference-scaled
source or prefix. Let U be an upper integer bound for the
true mass T=S sum f_i, L=sum l_i, E=U-L. Since the two neighbors
are distinct, their missing masses sum to at most E. Therefore

    S Delta2 f_j >= 2 l_j-l_(j-1)-l_(j+1)-E.

The required actual witness has c=B/2^60, Q=R2-(j-xi)^2.
Set A=floor(c L). When c R2<=1, even if Q is negative,

    c Q T = c Q L + c Q (T-L) <= A Q + R2 + E.

Hence a sufficient signed integer comparison is

    A Q + R2 + 2 E <= 2 l_j-l_(j-1)-l_(j+1).

No lower bound for the reference-scaled mass is needed, and no
division by it is performed. The additional loss is a single
global term. The positive reference scaling cancels on both
sides to give precisely #345 CoarseEnvelope.henv, not a different
envelope or a probability approximation assumption.

Let g=sum b^t, s=sum t b^t, v=sum t^2 b^t for 0<=t<D+3.
With p the lower packed polynomial and x=xi+1, check the guard

    V=G*g-(b-1)^2*p-(2*E+R2)*g
        -A*(R2*g-(v-2*x*s+x^2*g)).

The bound 4L+2E+R2+A(R2+(D+2)^2)<G and xi<=D implies all
offset residual digits are in [0,b), so V>=0 and V&(G*g)=G*g
prove the window -1..D+1 simultaneously. The two exterior
neighbors yield the farther exterior inequalities by #312.
Packed multiplication by a normalized factor is carry-free
because the sum bound is S^2*C_511<2^224<b. Addition also
has no carry. Missing mass is exactly obtained from the
remainder modulo b-1. Rounding scalar coefficients downward
and upper masses upward preserves the respective inequalities.
The Lean proof of the packed digit/array invariant is still
needed; this is NOT a claim of kernel acceptance.

## Executed independent integer evidence

Parsed all sixteen #362 modules BBFM7CentralWitness256 through
BBFM7CentralWitness496 at 312d5ac0de473e29e0a004e8f0a65203c4387c68.
All 256 rows and all 6469 witnesses satisfy B*R2<=2^60 and
all 213477 modes lie in [0,D_M]; maximum B*R2=22375443322725.
No changes to accepted witness parameters.

For the largest coarse row M=511, independently ran the new GMP
reference-scaled algorithm, not #363's homogeneous mass algorithm.
22/22 accepted tilts, all 726 packed prefix comparisons pass.
First 11 tilts: 363 passes in 18.217 s. Last 11: 363 passes
in 8.0712 s on the local container. Maximum outward integer
mass deficit 1835909873 in units of 2^-96.
All carry-width and signed-guard checks passed. These timings
are external GMP, not Lean kernel measurements. The full
6469-tilt coefficient replay has NOT run.

## Lean contribution and verification boundary

BBFM7CentralReferenceReplay contains the candidate reference
mass identities, exact literal scaledRow_step / scaledMass_step,
scaledPrefix_eq / scaledPrefix_mass, scaledPrefix_henv,
signed_deficit_payment, and an executable packedRows-equivalent
table, logarithmic geometric moments and prefixChecks.
It does not assert that prefixChecks returns true or that
fullReplay=true. It uses #345's verified source definitions.
Local Lean/Lake/gh are absent; direct Git DNS failed. Request
pinned Research CI and independent review. After the companion
packed digit theorem, prove the array invariant and replay
accepted witnesses grouped by tilt; replace #367's expensive
referenceCheck with the exact semantic envelope output. Keep
#178 and root #1 open.

## Reproduce the external run

Save the sixteen #362 witness modules at the pinned commit.
Extract lines with Python (the 33 mode values are packed into
base-2^14 digits, then serialized in base 36):

~~~python
import re, pathlib
alphabet='0123456789abcdefghijklmnopqrstuvwxyz'
def base36(x):
    s=''
    while x:
        x,r=divmod(x,36)
        s=alphabet[r]+s
    return s or '0'
for p in sorted(pathlib.Path('.').glob('BBFM7CentralWitness[0-9]*.lean')):
    for m,block in re.findall(r'def row(\d+) : List Witness := \[([\s\S]*?)\n\]',p.read_text()):
        if int(m)!=511: continue
        for w in re.findall(r'⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), \[([\d, ]+)\]⟩',block):
            modes=list(map(int,w[8].split(', ')))
            assert len(modes)==33
            print(m,w[0],w[3],w[4],base36(sum(x<<(14*i) for i,x in enumerate(modes))))
~~~

Compile the following independent verifier with
g++ -O3 replay.cpp -lgmpxx -lgmp -o replay
and run ./replay witness.txt.

~~~cpp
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
struct Pack{
 int D;Z mask;Pack(int D):D(D){mask=(sh(Z(1),D+1)-1)/(b-1)*((Z(1)<<(W-P))-1);}
 Z floor(const Z& x){return (x>>P)&mask;} Z mul(const Z&a,const Z&c){return floor(a*c);} Z mass(const Z&a){return a%(b-1);}
 Z bern(const Z&n,const Z&q,int t){return S*q/(n+q)+sh(S*n/(n+q),t);}
 struct Rows{V p,u,j;};
 Rows rows(int M,const Z&n,const Z&q,int stride){
  if(!M)return {{S},{S},{}};
  auto sub=rows(M/2,n*n,q*q,2*stride);V p(M+1),u(M+1),js;
  p[0]=S;u[0]=S;Z pair=bern(n,q,stride);pair=mul(pair,pair);Z bin=S;
  Z jn=n*n,jq=q*q,j=S;int st=2*stride;
  for(int t=1;t<=M;t*=2){j=mul(j,bern(jn,jq,st));js.push_back(j);jn*=jn;jq*=jq;st*=2;}
  Z a=S*q*q/((n+q)*(n+q)),au=ceildiv(S*q*q,(n+q)*(n+q));
  Z beta=S*q*q/(n*n+q*q),bu=ceildiv(S*q*q,n*n+q*q);
  for(int m=1;m<=M;m++){
   bin=mul(bin,pair);int idx=__builtin_ctz((unsigned)m);
   p[m]=mul(mul(p[m-1],js[idx]),a)+mul(mul(bin,sub.p[m/2]),(m%2)?beta:S);
   u[m]=ceildiv(au*u[m-1],S)+ceildiv(((m%2)?bu:S)*sub.u[m/2],S);
   assert(mass(p[m])<=u[m]);assert(u[m]<(Z(1)<<(W-2*P)) * S);
  }return {move(p),move(u),move(js)};
 }
 struct Mom{Z g,s,t;}; Mom moments(int N){if(!N)return {0,0,0};int h=N/2;auto a=moments(h);Mom c{a.g+sh(a.g,h),a.s+sh(a.s+h*a.g,h),a.t+sh(a.t+2*h*a.s+long(h)*h*a.g,h)};if(N%2){Z v=sh(Z(1),2*h);c.g+=v;c.s+=2*h*v;c.t+=4L*h*h*v;}return c;}
 bool check(const Z&p,const Z&u,int xi,int R,const Z&B,Z&maxE){
  Z L=mass(p),E=u-L;assert(E>=0);maxE=max(maxE,E);assert(B*R<=H);Z A=B*L/H;
  auto m=moments(D+3);Z gg=G*m.g;Z d2=m.t-2*(xi+1)*m.s+long(xi+1)*(xi+1)*m.g;
  assert(4*L+2*E+R+A*(R+long(D+2)*(D+2))<G);
  Z v=gg-(b-1)*(b-1)*p-(2*E+R)*m.g-A*(R*m.g-d2);
  return v>=0 && (v&gg)==gg;
 }
};
int main(int argc,char**argv){assert(argc==2);ifstream in(argv[1]);int M,n,R;Z B;string modes;int count=0,bad=0;Z maxE=0,maxMass=0;auto start=chrono::steady_clock::now();while(in>>M>>n>>R>>B>>modes){Pack p(deg(M));auto rows=p.rows(M,Z(n),Z(4096),1);Z x(modes,36);vector<int> xi;for(int i=0;i<33;i++){Z a=x%16384;xi.push_back(a.get_ui());x/=16384;}assert(x==0);Z tail=S;int failed=0;for(int a=M;a>=M-32;a--){Z q=p.mul(rows.p[a],tail);if(!p.check(q,rows.u[a],xi[a-(M-32)],R,B,maxE)){failed++;bad++;}maxMass=max(maxMass,rows.u[a]);count++;if(a>M-32)tail=p.mul(tail,rows.j[__builtin_ctz((unsigned)a)]);}cout<<M<<" "<<n<<" "<<failed<<" count="<<count<<" maxE="<<maxE<<" maxMass="<<maxMass<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}cout<<"total="<<count<<" failed="<<bad<<endl;return bad?1:0;}
~~~
