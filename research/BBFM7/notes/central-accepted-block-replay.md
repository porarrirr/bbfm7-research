# Accepted-only central witnesses and block compression

Refs #1, #162, #177, #178, #252, #257, #312, #313, #320, #321, #345. Claim 7300935489. Stacked on #345 at da05c19cfd3a4e05ee7a177dda3ea3abb7798372 (Research run 46572460832 succeeded).

## Executed external result

GMP exact integer source row generation, 62-bit downward mantissa products, exact aligned sums and 60-bit probability floors (same rounding budget as #162/#320). New #345 slack uses 4*S = 2*(M+1)+4+4*(Dminus+gamma)^2+(5+max(0,2*Dplus+1-2*gamma))^2 and R2-9; B >= 2^-44 throughout. Floating point selects trial tilts and square-root guesses only; exact integer comparisons decide acceptance.

Every M=256..511 passed, 33 actual prefixes each, 25013 proposed witnesses, 6399 accepted witnesses (22..31 per row). Minimum h8=85, B_integer>=65536. Accepted-only total 1334456673 full coefficient positions, 353693056 actual mantissa-product evaluations with block skipping, 315301721 nontrivial second-difference tests plus nearest zero-triple tests. Original #162 reported 4948437054 constructions including rejected trials. The reduction in full positions before block skipping is 73.03%; within the accepted replay the precise curvature-test reduction is 76.37%. Counts include both exterior neighbors.

The independent verifier does not use block skipping, mode search, radius search or trial selection. It checks every coefficient position of every accepted witness against the original conservative error 4*(4D+16), plus all scalar bounds, overlap and the exact rational endpoints. Result: 0 failures, 6399 witnesses, 1334456673 checks, minimum integer slack 0. The stronger endpoint power test n*M^32 <= 4096*(M-4)^32 also passed all 256 rows. This is external evidence only, not Lean kernel acceptance.

For a block starting at l, use E=max of the nonzero coefficient exponents in that block. The downward power exponents decrease because 0<y<=1. Normalizing a product of two 62-bit mantissas raises the sum of exponents by at most 62. Thus its exponent is <= E+e_power(l)+62. If this bound is <= current maximum exponent minus 62, every aligned mantissa in the block is exactly zero (and remains zero if the maximum increases). A zero triple has padded lower bound -4*(4D+16). Checking the closest zero triple to xi pays for all farther zero triples since B>0. Both claims are exact and do not assume coefficient unimodality. The new Lean core contains the corresponding elementary reuse lemmas; the full executable fixed-point loop still needs formal implementation.

The data modules store actual accepted rational witnesses (including all 33 mode coordinates) and attempt closed scalar checks per row with decide +kernel. Their endpoint check uses the power criterion of #321 and the literal nine dyadic rational terms. The coefficient envelope replay and conversion to CoarseEnvelope still require proof. No terminal theorem is claimed. Local Lean/Lake/gh are unavailable and git DNS failed; do not merge until current-head Research verification and review. No protected files modified.

Original accepted CSV columns M,n,B,R2,gamma,h8,Dminus,Dplus,33 modes; SHA256 e9a68ff146e6bceadb07ae9e409a4512befdd1af64cb48c206508fa6ef889994. The Lean data add the exact upward square-root integer u8. Source data contain no asserted mathematical facts.

## Reproduction

# Accepted central chain external reproducer

The two blocks are separate C++ files; save as replay.cpp and verify.cpp.

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cmath>
#include <algorithm>
#include <cstdint>
#include <climits>
#include <cassert>
#include <fstream>
#include <string>
#include <omp.h>
using namespace std;
using Z=mpz_class;using V=vector<Z>;using U=uint64_t;using W=__uint128_t;
constexpr int Q=4096,K=32;constexpr U S=U(1)<<60,BMIN=U(1)<<16;
V jump(V const&p,int m){int L=2*(m&-m);V q(p.size()+2*(L-1));for(int k=0;k<(int)q.size();k++){if(k>=2)q[k]=q[k-2];if(k<(int)p.size())q[k]+=p[k];if(k>=2*L&&k-2*L<(int)p.size())q[k]-=p[k-2*L];}return q;}
V conv(V const&p,V const&q){Z a=0,b=0,A=0,B=0;for(auto&x:p)A+=x;for(auto&x:q)B+=x;A*=B;int bits=mpz_sizeinbase(A.get_mpz_t(),2)+1;int limbs=(bits+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;vector<mp_limb_t>pa(p.size()*limbs),pb(q.size()*limbs),pc((p.size()+q.size()-1)*limbs);size_t count;for(size_t i=0;i<p.size();i++)mpz_export(pa.data()+i*limbs,&count,-1,sizeof(mp_limb_t),0,0,p[i].get_mpz_t());for(size_t i=0;i<q.size();i++)mpz_export(pb.data()+i*limbs,&count,-1,sizeof(mp_limb_t),0,0,q[i].get_mpz_t());mpz_import(a.get_mpz_t(),pa.size(),-1,sizeof(mp_limb_t),0,0,pa.data());mpz_import(b.get_mpz_t(),pb.size(),-1,sizeof(mp_limb_t),0,0,pb.data());a*=b;mpz_export(pc.data(),&count,-1,sizeof(mp_limb_t),0,0,a.get_mpz_t());V r(p.size()+q.size()-1);for(size_t i=0;i<r.size();i++)mpz_import(r[i].get_mpz_t(),limbs,-1,sizeof(mp_limb_t),0,0,pc.data()+i*limbs);return r;}
vector<V> rows(int n){vector<V>P(1,V(1,1));for(int m=1;m<=n;m++){auto A=jump(P.back(),m);V B(2*P[m/2].size()-1);for(size_t j=0;j<P[m/2].size();j++)B[2*j]=P[m/2][j];V C(2*m+1);C[0]=1;for(int k=1;k<=2*m;k++){C[k]=C[k-1]*(2*m-k+1);C[k]/=k;}B=conv(B,C);assert(A.size()==B.size());for(size_t k=0;k<A.size();k++)A[k]+=B[k];P.push_back(move(A));}return P;}
struct F{U m;int e;};int bits(W a){U h=(U)(a>>64);if(h)return 128-__builtin_clzll(h);U l=(U)a;return l?64-__builtin_clzll(l):0;}
F normal(W a,int e){if(!a)return{0,0};int k=bits(a)-62;return{(U)(k>=0?a>>k:a<<(-k)),e+k};}
F exact(Z const&a){if(a==0)return{0,0};int k=mpz_sizeinbase(a.get_mpz_t(),2)-62;Z b;if(k>0)mpz_fdiv_q_2exp(b.get_mpz_t(),a.get_mpz_t(),k);else mpz_mul_2exp(b.get_mpz_t(),a.get_mpz_t(),-k);return{b.get_ui(),k};}
F mul(F a,F b){return normal(W(a.m)*b.m,a.e+b.e);}
vector<F> powers(int D,int n){vector<F>r(D+1);r[0]={U(1)<<61,-61};for(int j=1;j<=D;j++){r[j]=normal(W(r[j-1].m)*n,r[j-1].e-12);assert(r[j].e<=r[j-1].e);}return r;}
struct Prefix{vector<F>c;vector<int>em;};
vector<Prefix> pref(vector<V>const&P,int m){vector<Prefix>out;for(int a=m-32;a<=m;a++){V q=P[a];for(int l=a+1;l<=m;l++)q=jump(q,l);Prefix r;for(auto&v:q)r.c.push_back(exact(v));for(int i=0;i<(int)q.size();i+=K){int e=-100000;for(int j=i;j<min(i+K,(int)q.size());j++)if(r.c[j].m)e=max(e,r.c[j].e);r.em.push_back(e);}out.push_back(move(r));}return out;}
bool bigger(F v,F w){return v.m&&(v.e>w.e||(v.e==w.e&&v.m>w.m));}
int isqrt(int64_t a){int v=(int)sqrt((long double)a);while((int64_t)(v+1)*(v+1)<=a)v++;while((int64_t)v*v>a)v--;return v;}
struct Cert{int n=0,gamma=0,h8=0,R2=0,dp=0,dm=0;U B=0;vector<int>modes;long long exact=0,block=0,curv=0,full=0;};
Cert cert(vector<Prefix>const&ps,int M,int n,vector<int>const&guess){int D=ps.back().c.size()-1;auto pow=powers(D,n);Cert c;c.n=n;vector<int64_t>minD(D+2,INT64_MAX);vector<F>w(D+1);vector<U>r(D+3);vector<int>idx;
for(int a=0;a<33;a++){auto&q=ps[a];int imax=guess.empty()?D/2:guess[a];F mx=mul(q.c[imax],pow[imax]);if(!mx.m)mx={0,-100000};fill(r.begin(),r.end(),0);idx.clear();for(int i=0,b=0;i<=D;i+=K,b++){c.block++;if(q.em[b]+pow[i].e+62<=mx.e-62)continue;for(int j=i;j<=D&&j<i+K;j++){F v=mul(q.c[j],pow[j]);w[j]=v;idx.push_back(j);c.exact++;if(bigger(v,mx)||(v.m&&v.e==mx.e&&v.m==mx.m&&j<imax)){mx=v;imax=j;}}}c.modes.push_back(imax);W sum=0;for(int j:idx){int sh=mx.e-w[j].e;assert(!w[j].m||sh>=0);r[j+1]=w[j].m&&sh<62?w[j].m>>sh:0;sum+=r[j+1];}assert(sum>0);for(int j:idx)if(r[j+1])r[j+1]=(U)((W(r[j+1])<<60)/sum);
int64_t err=4LL*(4LL*D+16);int zmin=D+2;for(int j=-1;j<=D+1;j++){U l=j>=0?r[j]:0,v=r[j+1],rr=j<=D?r[j+2]:0;int x=abs(j-imax);if(!(l|v|rr)){zmin=min(zmin,x);continue;}int64_t d=2*(int64_t)v-(int64_t)l-(int64_t)rr-err;minD[x]=min(minD[x],d);c.curv++;}if(zmin<=D+1){minD[zmin]=min(minD[zmin],-err);c.curv++;}c.full+=D+3;}
for(int a=0;a<33;a++){int loss=c.modes[32]-c.modes[a];c.dp=max(c.dp,loss-(32-a));c.dm=max(c.dm,-loss);}int s4=INT_MAX;for(int g=0;g<=c.dp+3;g++){int t=max(0,2*c.dp+1-2*g)+5;int s=2*(M+1)+4+4*(c.dm+g)*(c.dm+g)+t*t;if(s<s4){s4=s;c.gamma=g;}}int su8=isqrt(16LL*s4);if(1LL*su8*su8<16LL*s4)su8++;
vector<pair<int,int64_t>>compressed;for(int x=0;x<(int)minD.size();x++)if(minD[x]!=INT64_MAX)compressed.emplace_back(x,minD[x]);auto test=[&](int R)->U{U lb=BMIN,ub=S;for(auto [x,d]:compressed){int64_t v=R-1LL*x*x;if(v>0){if(d<0)return 0;ub=min(ub,(U)(d/v));}else if(v==0){if(d<0)return 0;}else if(d<0)lb=max(lb,(U)((-d-v-1)/(-v)));if(lb>ub)return 0;}return ub;};int lo=0,hi=1;while(hi<D*D&&test(hi))hi*=2;while(hi-lo>1){int mid=(hi+lo)/2;if(test(mid))lo=mid;else hi=mid;}c.B=test(lo);c.R2=lo;c.h8=lo>=9?isqrt(64LL*(lo-9))-su8-4:-100000;return c;}
bool overlap(Cert const&a,Cert const&b,int M){int diff=abs(a.modes.back()-a.gamma-b.modes.back()+b.gamma);return 8LL*diff*b.n+4LL*(M+1)*(a.n-b.n)<=1LL*(a.h8+b.h8)*b.n;}
bool good(Cert const&c){return c.B>=BMIN&&c.h8>=4&&c.R2<1000000000;}
void emit(ostream&o,Cert const&c){o<<c.n<<','<<c.B<<','<<c.R2<<','<<c.gamma<<','<<c.h8<<','<<c.dm<<','<<c.dp;for(int x:c.modes)o<<','<<x;o<<'\n';}
int main(int argc,char**argv){int lo=atoi(argv[1]),hi=atoi(argv[2]);string dir=argv[3];auto P=rows(hi);cerr<<"rows generated\n";int failures=0;
#pragma omp parallel for schedule(dynamic) reduction(+:failures)
for(int M=lo;M<=hi;M++){auto ps=pref(P,M);int D=P[M].size()-1;int end=max(3*Q/8,(int)floor(Q*exp(-132.0/M)));auto a=cert(ps,M,Q,{});long long work=0,curv=0,full=0,blocks=0,aw=0,ac=0,af=0;int trials=0,accepted=0,minh=INT_MAX;U minB=S;bool ok=good(a)&&8LL*(abs(D/2-a.modes.back()+a.gamma)+1)<=a.h8;vector<Cert>chain;auto record=[&](Cert const&c){trials++;work+=c.exact;curv+=c.curv;full+=c.full;blocks+=c.block;};auto accept=[&](Cert const&c){accepted++;aw+=c.exact;ac+=c.curv;af+=c.full;minh=min(minh,c.h8);minB=min(minB,c.B);chain.push_back(c);};record(a);if(ok)accept(a);while(a.n>end&&ok){int step=min(a.n-end,max(1,(int)(1.65*max(a.h8,4)/8.0*a.n/(2.0*M))));while(true){auto b=cert(ps,M,a.n-step,a.modes);record(b);if(good(b)&&overlap(a,b,M)){a=move(b);accept(a);break;}if(step<=1){ok=false;break;}step=max(1,step/2);}}
if(ok){mpq_class x(Q-a.n,Q),t=0,p=1;x.canonicalize();for(int j=1;j<=12;j++){p*=x;t+=p/j;}mpq_class mu=0,zz(a.n,Q);zz.canonicalize();for(int w=1;w<=M;w*=2){mu+=2*(M/w)*w*zz/(1+zz);zz*=zz;}ok=t>=mpq_class(128,M)&&mpq_class(8*(a.modes.back()-a.gamma)-a.h8,8)<=mu-mpq_class(5*(M+1),128);}if(ok){ofstream o(dir+"/"+to_string(M)+".csv");for(auto const&c:chain)emit(o,c);}else failures++;
#pragma omp critical
cout<<M<<" ok="<<ok<<" trials="<<trials<<" accepted="<<accepted<<" exact="<<work<<" curvature="<<curv<<" full="<<full<<" blocks="<<blocks<<" accepted_exact="<<aw<<" accepted_curv="<<ac<<" accepted_full="<<af<<" minh8="<<minh<<" minB="<<minB<<" last="<<a.n<<endl;}return failures?1:0;}
```

```cpp
#define main generator_main
#include "replay.cpp"
#undef main
#include <sstream>
using I=__int128_t;
int main(int argc,char**argv){int lo=atoi(argv[1]),hi=atoi(argv[2]);string dir=argv[3];auto P=rows(hi);long long total=0,certs=0;int failed=0;long long minslack=LLONG_MAX;
#pragma omp parallel for schedule(dynamic) reduction(+:failed,total,certs) reduction(min:minslack)
for(int M=lo;M<=hi;M++){auto ps=pref(P,M);int D=P[M].size()-1;ifstream f(dir+"/"+to_string(M)+".csv");string line;Cert last;int count=0;long long checked=0;bool ok=true;while(getline(f,line)){replace(line.begin(),line.end(),',',' ');istringstream in(line);Cert c;in>>c.n>>c.B>>c.R2>>c.gamma>>c.h8>>c.dm>>c.dp;int v;while(in>>v)c.modes.push_back(v);if(c.modes.size()!=33||!good(c)||c.n<1536||c.n>4096||c.gamma<0||c.dm<0||c.dp<0){ok=false;break;}if(count==0)ok&=c.n==Q&&8LL*(abs(D/2-c.modes.back()+c.gamma)+1)<=c.h8;else ok&=last.n>c.n&&overlap(last,c,M);int t=max(0,2*c.dp+1-2*c.gamma)+5;int64_t s4=2*(M+1)+4+4LL*(c.dm+c.gamma)*(c.dm+c.gamma)+1LL*t*t;int64_t u=isqrt(16*s4);if(u*u<16*s4)u++;ok&=(u+c.h8+4)*(u+c.h8+4)<=64LL*(c.R2-9);
auto pw=powers(D,c.n);vector<F>w(D+1);vector<U>r(D+3);for(int a=0;a<33&&ok;a++){int xi=c.modes[a],loss=c.modes.back()-xi;ok&=0<=xi&&xi<=D&&-c.dm<=loss&&loss<=32-a+c.dp;if(!ok)break;F mx{0,-100000};for(int j=0;j<=D;j++){w[j]=mul(ps[a].c[j],pw[j]);if(bigger(w[j],mx))mx=w[j];}W mass=0;for(int j=0;j<=D;j++){int sh=mx.e-w[j].e;r[j+1]=w[j].m&&sh<62?w[j].m>>sh:0;mass+=r[j+1];}assert(mass>0);for(int j=0;j<=D;j++)r[j+1]=(U)((W(r[j+1])<<60)/mass);for(int j=-1;j<=D+1;j++){int64_t d=2*(int64_t)r[j+1]-(j>=0?(int64_t)r[j]:0)-(j<=D?(int64_t)r[j+2]:0)-4LL*(4LL*D+16);int64_t x=j-xi;I slack=I(d)-I(c.B)*(c.R2-x*x);if(slack<0){ok=false;break;}if(slack<minslack)minslack=(long long)slack;checked++;}}
last=c;count++;if(!ok)break;}
if(count==0)ok=false;if(ok){mpq_class x(Q-last.n,Q),t=0,p=1;x.canonicalize();for(int j=1;j<=12;j++){p*=x;t+=p/j;}mpq_class mu=0,zz(last.n,Q);zz.canonicalize();for(int w=1;w<=M;w*=2){mu+=2*(M/w)*w*zz/(1+zz);zz*=zz;}ok=t>=mpq_class(128,M)&&mpq_class(8*(last.modes.back()-last.gamma)-last.h8,8)<=mu-mpq_class(5*(M+1),128);}
if(!ok)failed++;total+=checked;certs+=count;
#pragma omp critical
cout<<M<<" verified="<<ok<<" certs="<<count<<" checks="<<checked<<endl;
}cout<<"TOTAL failures="<<failed<<" certs="<<certs<<" checks="<<total<<" minslack="<<minslack<<endl;return failed?1:0;}
```

Run with GMP and OpenMP:

```sh
mkdir chains
g++ -O3 -march=native -fopenmp -std=c++17 replay.cpp -lgmpxx -lgmp -o replay
g++ -O3 -march=native -fopenmp -std=c++17 verify.cpp -lgmpxx -lgmp -o verify
OMP_NUM_THREADS=4 ./replay 256 511 chains
OMP_NUM_THREADS=4 ./verify 256 511 chains
```

External verification result: TOTAL failures=0 certs=6399 checks=1334456673 minslack=0