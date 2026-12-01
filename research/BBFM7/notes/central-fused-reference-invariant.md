# Full even-reference scaling and bounded packed curvature

Status: mathematical reduction, Lean proof candidates (not kernel-verified locally), and external exact integer diagnostics. Not a proof of fullReplay.

References: #178, #345, #362, #367, #370, #372, #373, #375. Base: #375 at b0d15c281b73090132c18e4b7a2a93202c8111b1. Witness source: #362 at 312d5ac0de473e29e0a004e8f0a65203c4387c68. No witness search or changes to protected sources.

## Derivation

Write P_m(X)=numB(2m). Choose depth d with m<2^d. The full even reference is F_0(z)=1 and F_m(z)=(1+z)^(2m) F_floor(m/2)(z^2). This is a reference mass, not the actual numerator mass. Let Q_m(X;z)=P_m(zX)/F_m(z).

The source recurrence and the carry identity give

    Q_m(X;z) = Jsharp_m(X;z) Q_(m-1)(X;z)
             + H_z(X)^(2m) Q_floor(m/2)(X^2;z^2),

where H_z=(1+zX)/(1+z) and

    Jsharp_m = product_(i=0..v2(m))
      (1+z^(2^(i+1)) X^(2^(i+1))) / (1+z^(2^i))^2.

The reason is F_m/F_(m-1) is the product of (1+z^(2^i))^2 over those same carry indices; it cancels the left summand reference mass exactly. The right summand cancels by the definition of F_m. Thus there is no separately rounded alpha or beta and no row-dependent numerator-mass division. Each fused factor has mass (1+t^2)/(1+t)^2 <=1 for t>=0. The half-row coefficient is exactly one. Prefixes multiply Q_a by the remaining unit-mass tilted jump factors. Their mass is Q_a(1), and multiplying by a positive scalar does not change the homogeneous curvature inequality.

The representation permits masses above one. For radix b=2^w, scale S=2^p, a packed polynomial L and integer U satisfy the invariant

    0 <= L_j <= S P_j,  S P(1) <= U.

Multiplication checks U1*U2<b before digitwise flooring, and the new upper mass is ceil(U1*U2/S). Addition checks U1+U2<b. A rational monomial uses floor and ceil of its scaled coefficient. The check is on scalar upper masses; it does not trust an externally calculated coefficient array. The coefficient sum l=L(1) is the packed value modulo b-1 when U<b-1. Let e=U-l. All residual coefficients S P_j-L_j are nonnegative, and their total mass is at most e. Consequently the two negative neighbor terms of the centered second difference cost at most e:

    S (2P_j-P_(j-1)-P_(j+1)) >= 2L_j-L_(j-1)-L_(j+1)-e.

For a witness (B,R,xi) with curvature B/K and K=2^60, a sufficient integer check is

    B*(l*(R-(j-xi)^2)+e*R)
      <= K*(2L_j-L_(j-1)-L_(j+1)-e).

This holds for the signed quadratic even when R-(j-xi)^2 is negative, since the true mass is between l/S and U/S. It yields exactly the homogeneous envelope used by #345 after cancelling the positive reference scaling.

Use j=t-1, t=0..D+2, and pack the residuals with offset G=b/2. With g=sum b^t, s=sum t*b^t, h=sum t^2*b^t, and c=xi+1, the whole offset integer is

    V=G*g-K*(b-1)^2*pack(L)-(K*e+B*e*R)*g
      -B*l*(R*g-(h-2*c*s+c*c*g)).

A scalar strict budget K*(2U+e)+B*(l*(R+(D+1)^2)+e*R)<G implies every offset digit lies strictly between zero and b. The bitmask equality V & (G*g) = G*g, together with V>=0, certifies every point at once. The signed tail follows from true support and R<=(xi+1)^2 and R<=(D+1-xi)^2. Audited these two endpoint tests and xi<=D for all 6469 accepted witnesses (213477 prefixes): zero failures; minimum endpoint slack 130501, maximum D=8194.

## New Lean modules

* BBFM7CentralFusedReference: source recurrence and homogeneous scaling cancellation.
* BBFM7CentralBoundedPacked: generic checked lower-coefficient/upper-mass arithmetic; valid_envelope proves the deficit estimate.
* BBFM7CentralBoundedGuard: integer packed guard semantics for arbitrary signed indices.
* BBFM7CentralFusedSound: actualRowStep_sound and actualPrefixGuard_henv connect the local operations to the literal source.

These are proof candidates: neither Lean nor Lake nor gh was installed in the execution environment, and Git network access failed. The connector was used to record commits. No successful kernel replay or axiom audit is claimed. In particular the full cached/dilated row induction, prefix table invariant and all concrete grouped decisions remain to be supplied and verified. The #375 base itself was still under CI at the time of branching.

## External GMP diagnostics (actual execution)

S=2^88=309485009821345068724781056, w=224. Existing accepted witnesses, not regenerated:
* Every one of the 256 initial tilts n=4096: 8448 prefixes passed, max deficit 5091039, max U=25936620421409914548826316146, elapsed 20.8693s.
* All remaining 30 witnesses of M=256, and M=511 at n=4082 and 3163: 1056 prefixes passed, max deficit 3165366029, max U=11566520979606565738033040767397, elapsed 8.86858s.
* Total 288 witnesses, 9504 prefix checks, zero failures. This is not all 213477 checks and the timings are GMP, not Lean.

Input format (one row per witness): M n R B xi_0 ... xi_32 separated by single ASCII spaces, with xi in increasing cutoff order M-32..M. n is the integer numerator of the tilt n/4096. Read the literal #362 data at the pinned revision, select n=4096 for all M, all witnesses of M=256, and the specified M=511 pair; de-duplicate. Sorting all lines lexicographically and ending with LF gives FNV-1a64 a9e3c0625c048c52, independently checked against the pinned data. Original local input SHA256 e0f0d033732ab0780a98d3ea22c02b5ff591f8f680273e2b4b679e268226e591.

The C++ diagnostic below uses the same scaled recurrence but is not a substitute for the Lean checked arithmetic. It bounds row masses by S*2^32; its product floors use the corresponding carry-free width. The full checked Option evaluator and its invariant have yet to be connected to the cached tables. Build with g++ -O3 -std=c++17 replay.cpp -lgmpxx -lgmp -o replay and execute ./replay witnesses.tsv. For the separate timing groups, split at n=4096. Original local C++ SHA256 ecc80e01d2d023539b1e6bf51880790d851fd0167514b9d08d99535f11ae6d41.

```cpp
#include <gmpxx.h>
#include <vector>
#include <map>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <cassert>
#include <chrono>
using Z=mpz_class; using V=std::vector<Z>; using namespace std;
struct Witness {int M,n,R; unsigned long B; vector<int> xi;};
struct Pack {
  int prec=88,w=224,D; Z S=Z(1)<<prec,b=Z(1)<<w,G=Z(1)<<(w-1),K=Z(1)<<60,mask; Z maxError=0,maxMass=0;
  Pack(int degree):D(degree){mask=((Z(1)<<(w*(D+1)))-1)/(b-1)*((Z(1)<<(w-prec))-1);}
  Z sh(Z const& x,int j){return x<<(w*j);}
  Z fl(Z const& x){return (x>>prec)&mask;}
  Z mul(Z const& x,Z const& y){return fl(x*y);}
  Z ceildiv(Z const& a,Z const& d){return (a+d-1)/d;}
  Z sum(Z const& x){return x%(b-1);}
  struct Rows {V p,u,jn;};
  Rows rows(int M,Z n,Z q,int stride){
    if(!M)return {{S},{S},{}};
    auto sub=rows(M/2,n*n,q*q,stride*2);
    V p(M+1),u(M+1),js,ju,jn; p[0]=S;u[0]=S;
    Z den=n+q,bern=S*q/den+sh(S*n/den,stride),pair=mul(bern,bern),bin=S;
    Z j=S,t=S,a=S;int st=2*stride;
    for(int i=1;i<=M;i*=2){
      den=(n+q)*(n+q);Z nn=n*n,qq=q*q;
      Z factor=S*qq/den+sh(S*nn/den,st);
      j=mul(j,factor); a=ceildiv(a*ceildiv(S*(nn+qq),den),S);
      t=mul(t,S*qq/(nn+qq)+sh(S*nn/(nn+qq),st));
      js.push_back(j);ju.push_back(a);jn.push_back(t);
      n=nn;q=qq;st*=2;
    }
    for(int m=1;m<=M;m++){
      int idx=__builtin_ctz((unsigned)m);bin=mul(bin,pair);
      p[m]=mul(p[m-1],js[idx])+mul(bin,sub.p[m/2]);
      u[m]=ceildiv(u[m-1]*ju[idx],S)+sub.u[m/2];
      assert(u[m] < (S<<32));
      assert(sum(p[m])<=u[m]);
    }
    return {move(p),move(u),move(jn)};
  }
  struct Mom{Z g,s,t;};
  Mom moments(int N){
    if(!N)return {0,0,0};int h=N/2;auto a=moments(h);
    Mom c{a.g+sh(a.g,h),a.s+sh(a.s+h*a.g,h),a.t+sh(a.t+2*h*a.s+long(h)*h*a.g,h)};
    if(N%2){Z x=sh(Z(1),2*h);c.g+=x;c.s+=2*h*x;c.t+=4L*h*h*x;}return c;
  }
  bool check(Z const& p,Z const& u,int degree,int xi,int R,unsigned long B){
    Z l=sum(p), e=u-l; assert(e>=0);maxError=max(maxError,e);maxMass=max(maxMass,u);
    assert(0<=xi&&xi<=degree&&R>=0&&R<1000000000&&B<=(1UL<<60));
    assert(p < (Z(1)<<(w*(degree+1))));
    Z vbound=K*(2*u+e)+Z(B)*(l*(R+long(degree+1)*(degree+1))+e*R);
    assert(vbound<G);
    auto m=moments(degree+3); Z guard=G*m.g;
    Z sq=m.t-2*(xi+1)*m.s+long(xi+1)*(xi+1)*m.g;
    Z v=guard-K*(b-1)*(b-1)*p-(K*e+Z(B)*e*R)*m.g-Z(B)*l*(R*m.g-sq);
    return v>=0&&(v&guard)==guard;
  }
};
int deg(int M){int d=0; for(int i=1;i<=M;i*=2)d+=2*(M/i)*i;return d;}
int main(int argc,char** argv){if(argc<2)return 2;ifstream f(argv[1]);map<int,vector<Witness>> groups;Witness w;int x;while(f>>w.M>>w.n>>w.R>>w.B){w.xi.clear();for(int i=0;i<33;i++){if(!(f>>x))return 3;w.xi.push_back(x);}groups[w.n].push_back(w);}long certs=0,checks=0;Z maxerr=0,maxmass=0;auto start=chrono::steady_clock::now();
for(auto const& [n,ws]:groups){int M=0;for(auto const& v:ws)M=max(M,v.M);Pack p(deg(M));auto t=p.rows(M,Z(n),Z(4096),1);for(auto const& v:ws){Z tail=p.S;for(int d=0;d<=32;d++){int a=v.M-d;Z L=p.mul(t.p[a],tail);if(!p.check(L,t.u[a],deg(v.M),v.xi[32-d],v.R,v.B)){cerr<<"FAIL "<<v.M<<" "<<n<<" "<<d<<"\n";return 1;}checks++;if(d<32)tail=p.mul(tail,t.jn[__builtin_ctz((unsigned)a)]);}certs++;}maxerr=max(maxerr,p.maxError);maxmass=max(maxmass,p.maxMass);cerr<<"tilt="<<n<<" rows="<<ws.size()<<" total="<<checks<<"\n";}
cout<<"certs="<<certs<<" checks="<<checks<<" unique_tilts="<<groups.size()<<" max_error="<<maxerr<<" max_scaled_mass="<<maxmass<<" S="<<(Z(1)<<88)<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";}
```

Next: establish the literal cached/dilated table invariant and prefix construction with checked operations, discharge the complete grouped replay in the kernel, and apply #345/#367. Do not treat GMP acceptance as a Lean hypothesis or mark #178 complete on this basis.
