# Concrete accepted-only central envelope chains with #345's direct slack

Refs #1, #162, #177, #178, #252, #257, #312, #313, #315, #320, #321, #345. Claim 7300940148.
Stacked on #345 head da05c19cfd3a4e05ee7a177dda3ea3abb7798372 (Research 46572460832 success). No pre-existing files edited.

## Executed result and verification boundary

Rebuilt the actual polynomial rows using the protected recurrence and carry-free GMP multiplication, generated all 33 literal prefixes for each coarse row, and ran a new adaptive chain search over all 256 rows M=256..511. Use the sharper #345 S_new radius directly and a single B_min=2^-44 for every tilt. The search output retains every accepted witness, not rejected trials.

* 256/256 rows pass, zero failed intervals, starts, ends or gaps.
* 24,763 proposed tilts; 6,382 accepted witnesses; 210,606 accepted prefix/tilt pairs.
* 1,331,086,614 full signed-index comparisons on accepted witnesses.
* 340,086,178 active signed comparisons in the compressed accepted checker, including boundary charges. This is 6.8726% of the original 4,948,437,054 proposal-based lower-bound constructions, NOT a claim of 14.55x end-to-end time or kernel reduction.
* Minimum h8=85.
* A second replay, with no envelope optimization, no adaptive search and NO omitted indices, re-generated all source arrays and directly checked every accepted signed inequality using 128-bit integer products. The program independently checked radius, xi offsets, both exterior conditions, initial and final endpoints, and adjacent overlap. It completed with `TOTAL accepted=6382 prefixes=210606 full_signed_comparisons=1331086614`.
* Concatenating the row files in ascending order produced 6,382 lines, 1,232,511 bytes, SHA256 `a3014251192adedafdc4f6fd0de6235ff711cbcf90b7ccaa4335f0cc97117c7f`.

The executed result is exact external integer/rational certificate evidence, not a Lean theorem. The generator and verifier share the source recurrence and mantissa primitives of #162; the second pass is independent of witness selection and interval/tail compression, not an independent implementation of GMP or fixed-point arithmetic. Floating point is used solely to propose tilts and approximate square roots corrected by exact integer comparisons. The hash records the actual executed run; a platform-dependent proposal path could generate a different valid chain. No externally generated witness is accepted as a Lean assumption.

## Mathematical compression

For rounded nonnegative probabilities r_j in units 2^60, let L,H be the smallest and largest indices with nonzero aligned weights. Then r_j=0 outside [L,H], including any additional zeros from probability flooring. For j<L-1 or j>H+1, delta r_j=0. Preserve the FULL error padding E=4(4D+16), rather than replacing the exact curvature by zero. If xi lies in [L,H], the right side B(R2-(j-xi)^2) is nonincreasing outward on each tail for B>=0. Checking the two nearest zero-difference indices L-2 and H+2 therefore certifies every further index, with the same -E charge. If those indices are outside [-1,D+1], the signed support endpoint conditions cover the exterior. No unimodality assumption, exact coefficient zero assumption or previous-row log-concavity enters. The new Lean module proposes `padded_tail` and `radius_from_upper`, plus concrete row-256 data for all 31 accepted tilts with ordinary kernel `decide` metadata tests (not claimed verified here).

The direct #345 radius is S_new=(M+1)/2+1+(Dminus+gamma)^2+(5/2+max(0,Dplus+1/2-gamma))^2. Its fourfold numerator s4 is integral. Put u8=ceil(sqrt(16*s4)); the exact two tests 16*s4<=u8^2 and (u8+h8+4)^2<=64*(R2-9) imply the required radius with h=h8/8. Use B_integer>=65536, so B_integer/2^60>=2^-44.

## Reproduce

A 64-bit, nail-free GMP build and g++ with 128-bit integers are required. Extract the two C++ blocks into replay.cpp and verify.cpp. Do not compile with NDEBUG (assertions must remain enabled).

```sh
mkdir -p chains
g++ -O3 -march=native -std=c++17 -pthread replay.cpp -lgmpxx -lgmp -o replay
./replay 256 511 5 chains
g++ -O3 -march=native -std=c++17 -pthread verify.cpp -lgmpxx -lgmp -o verify
./verify chains
cat chains/row-*.tsv > accepted.tsv
sha256sum accepted.tsv
```

The TSV schema is M,D,y_num,B_num,R2,gamma,h8,Dminus,Dplus, followed by xi_(M-32),...,xi_M. y=y_num/4096, B=B_num/2^60. The files contain only accepted witnesses. For Lean replay, use this accepted data, generate rounded source arrays once per prefix (sharing powers and total mass), validate the directed rounding with #320 and source identity #257/#252, and check each compressed window with its two charged boundary points. The remaining gap is the concrete kernel acceptance of those arrays for every witness, and construction of every #345 CoarseEnvelope followed by actual_central_band_turan. Local Lean/Lake/gh absent and Git DNS failed. Required local check_research.py and kernel replay unavailable. Keep #178 and #1 open; do not merge or claim final central proof on the basis of this external run.

## Generator (executed)

```cpp
#include <gmpxx.h>
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <thread>
#include <vector>
using Z=mpz_class;using V=std::vector<Z>;using U=uint64_t;using W=__uint128_t;
constexpr int Q=4096;constexpr U SCALE=U(1)<<60,BMIN=U(1)<<16;
V jump(const V&p,int m){int L=2*(m&-m);V q(p.size()+2*(L-1));for(int k=0;k<(int)q.size();k++){if(k>=2)q[k]=q[k-2];if(k<(int)p.size())q[k]+=p[k];if(k>=2*L&&k-2*L<(int)p.size())q[k]-=p[k-2*L];}return q;}
V conv(const V&p,const V&q){Z a=0,b=0,A=0,B=0;for(auto&x:p)A+=x;for(auto&x:q)B+=x;A*=B;size_t l=(mpz_sizeinbase(A.get_mpz_t(),2)+1+63)/64;std::vector<mp_limb_t>pa(p.size()*l),pb(q.size()*l),pc((p.size()+q.size()-1)*l);size_t count;for(size_t i=0;i<p.size();i++)mpz_export(pa.data()+i*l,&count,-1,8,0,0,p[i].get_mpz_t());for(size_t i=0;i<q.size();i++)mpz_export(pb.data()+i*l,&count,-1,8,0,0,q[i].get_mpz_t());mpz_import(a.get_mpz_t(),pa.size(),-1,8,0,0,pa.data());mpz_import(b.get_mpz_t(),pb.size(),-1,8,0,0,pb.data());a*=b;mpz_export(pc.data(),&count,-1,8,0,0,a.get_mpz_t());V r(p.size()+q.size()-1);for(size_t i=0;i<r.size();i++)mpz_import(r[i].get_mpz_t(),l,-1,8,0,0,pc.data()+i*l);return r;}
std::vector<V> rows(int n){std::vector<V>P(1,V(1,1));for(int m=1;m<=n;m++){auto A=jump(P.back(),m);V B(2*P[m/2].size()-1);for(size_t j=0;j<P[m/2].size();j++)B[2*j]=P[m/2][j];V C(2*m+1);C[0]=1;for(int k=1;k<=2*m;k++){C[k]=C[k-1]*(2*m-k+1);C[k]/=k;}B=conv(B,C);assert(A.size()==B.size());for(size_t k=0;k<A.size();k++)A[k]+=B[k];P.push_back(std::move(A));}return P;}
struct F{U m;int e;};int bits(W a){U h=U(a>>64);if(h)return 128-__builtin_clzll(h);U l=U(a);return l?64-__builtin_clzll(l):0;}
F normal(W a,int e){if(!a)return{0,0};int k=bits(a)-62;return{U(k>=0?a>>k:a<<(-k)),e+k};}
F exact(const Z&a){if(a==0)return{0,0};int k=int(mpz_sizeinbase(a.get_mpz_t(),2))-62;Z b;if(k>0)mpz_fdiv_q_2exp(b.get_mpz_t(),a.get_mpz_t(),k);else mpz_mul_2exp(b.get_mpz_t(),a.get_mpz_t(),-k);return{b.get_ui(),k};}
F mul(F a,F b){return normal(W(a.m)*b.m,a.e+b.e);}
std::vector<F> powers(int D,int num){std::vector<F>r(D+1);r[0]={U(1)<<61,-61};for(int j=1;j<=D;j++)r[j]=normal(W(r[j-1].m)*num,r[j-1].e-12);return r;}
using Prefix=std::vector<F>;
std::vector<Prefix> pref(const std::vector<V>&P,int m){std::vector<Prefix>out;for(int a=m-32;a<=m;a++){V q=P[a];for(int l=a+1;l<=m;l++)q=jump(q,l);Prefix r;for(auto&v:q)r.push_back(exact(v));out.push_back(std::move(r));}return out;}
int mode(const Prefix&q,const std::vector<F>&p){F mx{0,-100000};int mode=0;for(int j=0;j<(int)p.size();j++){auto v=mul(q[j],p[j]);if(v.m&&(v.e>mx.e||(v.e==mx.e&&v.m>mx.m))){mx=v;mode=j;}}return mode;}
int isqrt(int64_t a){assert(a>=0);int v=int(std::sqrt((long double)a));while(int64_t(v+1)*(v+1)<=a)v++;while(int64_t(v)*v>a)v--;return v;}
struct Cert{int y,mode,gamma,h8,R2;U B;int dp,dm;std::vector<int>modes;long long checks,active;};
Cert cert(const std::vector<Prefix>&ps,int m,int num){int D=ps.back().size()-1;auto pow=powers(D,num);std::vector<int>modes;std::vector<int64_t>minD(D+2,INT64_MAX);std::vector<F>w(D+1);std::vector<U>r(D+3);long long checks=0,active=0;
for(auto&q:ps){int imax=0;F mx{0,-100000};for(int j=0;j<=D;j++){w[j]=mul(q[j],pow[j]);auto v=w[j];if(v.m&&(v.e>mx.e||(v.e==mx.e&&v.m>mx.m))){mx=v;imax=j;}}modes.push_back(imax);W sum=0;int lo=D+1,hi=-1;for(int j=0;j<=D;j++){int sh=mx.e-w[j].e;r[j+1]=w[j].m&&sh<64?w[j].m>>sh:0;if(r[j+1]){lo=std::min(lo,j);hi=j;}sum+=r[j+1];}r[0]=r[D+2]=0;assert(sum>0);for(int j=lo;j<=hi;j++)r[j+1]=U((W(r[j+1])<<60)/sum);
int64_t err=4LL*(4LL*D+16);auto add=[&](int j){int64_t d=2*int64_t(r[j+1])-(j>=0?int64_t(r[j]):0)-(j<=D?int64_t(r[j+2]):0)-err;int x=std::abs(j-imax);minD[x]=std::min(minD[x],d);active++;};assert(lo<=imax&&imax<=hi);for(int j=std::max(-1,lo-1);j<=std::min(D+1,hi+1);j++)add(j);if(lo>=1)add(lo-2);if(hi<D)add(hi+2);checks+=D+3;}
int dp=0,dm=0;for(int a=0;a<=32;a++){int loss=modes.back()-modes[a];dp=std::max(dp,loss-(32-a));dm=std::max(dm,-loss);}int s4=INT32_MAX,gamma=0;for(int g=0;g<=dp+3;g++){int n=std::max(0,2*dp+1-2*g)+5;int s=2*(m+1)+4+4*(dm+g)*(dm+g)+n*n;if(s<s4){s4=s;gamma=g;}}int su8=isqrt(16LL*s4);if(1LL*su8*su8<16LL*s4)su8++;
auto test=[&](int R2)->U{U lb=BMIN,ub=SCALE;for(int x=0;x<(int)minD.size();x++){if(minD[x]==INT64_MAX)continue;int64_t d=minD[x],q=R2-1LL*x*x;if(q>0){if(d<0)return 0;ub=std::min(ub,U(d/q));}else if(q==0){if(d<0)return 0;}else if(d<0)lb=std::max(lb,U((-d-q-1)/(-q)));if(lb>ub)return 0;}return ub;};int lo=0,hi=1;while(hi<D*D&&test(hi))hi*=2;while(hi-lo>1){int mid=(hi+lo)/2;if(test(mid))lo=mid;else hi=mid;}U b=test(lo);int h8=lo>=9?isqrt(64LL*(lo-9))-su8-4:-100000;return{num,modes.back(),gamma,h8,lo,b,dp,dm,std::move(modes),checks,active};}
bool overlap(const Cert&a,const Cert&b,int m){int yy=std::min(a.y,b.y),step=std::abs(a.y-b.y);return 8LL*std::abs(a.mode-a.gamma-b.mode+b.gamma)*yy+4LL*(m+1)*step<=1LL*(a.h8+b.h8)*yy;}
bool valid(const Cert&c){return c.B>=BMIN&&c.h8>=4&&c.R2>=9&&c.R2<1000000000;}
bool final_ok(int m,const Cert&c){mpq_class x(Q-c.y,Q),t=0,p=1;x.canonicalize();for(int j=1;j<=12;j++){p*=x;t+=p/j;}mpq_class mu=0,zz(c.y,Q);zz.canonicalize();for(int w=1;w<=m;w*=2){mu+=2*(m/w)*w*zz/(1+zz);zz*=zz;}return t>=mpq_class(128,m)&&mpq_class(8*(c.mode-c.gamma)-c.h8,8)<=mu-mpq_class(5*(m+1),128);}
std::atomic<int> nextrow;std::atomic<int> failed{0};
void runrow(const std::vector<V>&P,int m,const std::string&out){auto ps=pref(P,m);int D=P[m].size()-1;int end=std::max(3*Q/8,int(std::floor(Q*std::exp(-132.0/m))));auto c=cert(ps,m,Q);long long checks=c.checks,active=c.active,accepted=0,ac_active=0,proposals=1;int mh=c.h8;bool ok=valid(c)&&8LL*(std::abs(D/2-c.mode+c.gamma)+1)<=c.h8;std::vector<Cert>chain;chain.push_back(c);while(c.y>end&&ok){int step=std::min(c.y-end,std::max(1,int((1.6*std::max(c.h8,4)/8.0)*c.y/(2.0*m))));auto rough=[&](int s){int yy=c.y-s;int mm=mode(ps.back(),powers(D,yy));return std::abs(c.mode-mm)+(m+1)*double(s)/(2*yy);};while(step<c.y-end&&rough(std::min(c.y-end,step*2))<1.65*c.h8/8.0)step=std::min(c.y-end,step*2);while(true){auto n=cert(ps,m,c.y-step);checks+=n.checks;active+=n.active;proposals++;if(valid(n)&&overlap(c,n,m)){c=std::move(n);chain.push_back(c);mh=std::min(mh,c.h8);break;}if(step<=1){ok=false;break;}step=std::max(1,step/2);}}
ok=ok&&final_ok(m,c);for(auto&v:chain){accepted+=v.checks;ac_active+=v.active;}if(!ok)failed++;
std::ofstream f(out+"/row-"+std::to_string(m)+".tsv");if(ok)for(auto&v:chain){f<<m<<'\t'<<D<<'\t'<<v.y<<'\t'<<v.B<<'\t'<<v.R2<<'\t'<<v.gamma<<'\t'<<v.h8<<'\t'<<v.dm<<'\t'<<v.dp;for(int x:v.modes)f<<'\t'<<x;f<<'\n';}
std::ofstream stat(out+"/stat-"+std::to_string(m)+".txt");stat<<m<<' '<<ok<<' '<<proposals<<' '<<chain.size()<<' '<<checks<<' '<<active<<' '<<accepted<<' '<<ac_active<<' '<<mh<<' '<<c.y<<'\n';std::cerr<<"ROW "<<m<<" ok="<<ok<<" accepted="<<chain.size()<<" proposed="<<proposals<<" active="<<ac_active<<"/"<<accepted<<" min_h8="<<mh<<"\n";}
int main(int argc,char**argv){assert(argc==5&&GMP_NUMB_BITS==64);int lo=atoi(argv[1]),hi=atoi(argv[2]),nt=atoi(argv[3]);assert(256<=lo&&lo<=hi&&hi<=511&&nt>0);std::string out=argv[4];auto P=rows(hi);std::cerr<<"SOURCE ROWS READY\n";nextrow=lo;std::vector<std::thread>workers;for(int i=0;i<nt;i++)workers.emplace_back([&]{for(;;){int m=nextrow.fetch_add(1);if(m>hi)break;runrow(P,m,out);}});for(auto&t:workers)t.join();return failed?1:0;}
```

## Full accepted-only verifier (executed)

```cpp
#define main generator_main
#include "replay.cpp"
#undef main
#include <sstream>
std::atomic<long long> comparisons{0},cert_count{0},prefix_count{0};
void checkrow(const std::vector<V>&P,int m,const std::string&path){auto ps=pref(P,m);int D=P[m].size()-1;std::ifstream f(path+"/row-"+std::to_string(m)+".tsv");assert(f);std::string line;std::vector<Cert> chain;long long local=0;while(std::getline(f,line)){std::istringstream s(line);int mm,dd;Cert c{};assert(s>>mm>>dd>>c.y>>c.B>>c.R2>>c.gamma>>c.h8>>c.dm>>c.dp);assert(mm==m&&dd==D&&valid(c)&&c.y>=1536&&c.y<=4096&&c.gamma>=0&&c.dm>=0&&c.dp>=0);for(int a=0;a<33;a++){int xi;assert(s>>xi);assert(xi>=0&&xi<=D);c.modes.push_back(xi);}c.mode=c.modes.back();int extra;assert(!(s>>extra));int64_t n=5+std::max(0,2*c.dp+1-2*c.gamma);int64_t s4=2LL*(m+1)+4+4LL*(c.dm+c.gamma)*(c.dm+c.gamma)+n*n;int64_t su8=isqrt(16*s4);if(su8*su8<16*s4)su8++;assert(64LL*(c.R2-9)>=(su8+c.h8+4)*(su8+c.h8+4));auto pow=powers(D,c.y);for(int a=0;a<33;a++){int xi=c.modes[a];assert(c.mode-xi>=-c.dm&&c.mode-xi<=32-a+c.dp);assert(c.R2<=1LL*(xi+1)*(xi+1)&&c.R2<=1LL*(D+1-xi)*(D+1-xi));std::vector<F>w(D+1);F mx{0,-100000};for(int j=0;j<=D;j++){w[j]=mul(ps[a][j],pow[j]);auto v=w[j];if(v.m&&(v.e>mx.e||(v.e==mx.e&&v.m>mx.m)))mx=v;}std::vector<U>r(D+3);W sum=0;for(int j=0;j<=D;j++){int sh=mx.e-w[j].e;assert(!w[j].m||sh>=0);r[j+1]=w[j].m&&sh<64?w[j].m>>sh:0;sum+=r[j+1];}assert(sum>0);for(int j=0;j<=D;j++)r[j+1]=U((W(r[j+1])<<60)/sum);for(int j=-1;j<=D+1;j++){int64_t d=2*int64_t(r[j+1])-(j>=0?int64_t(r[j]):0)-(j<=D?int64_t(r[j+2]):0)-4LL*(4LL*D+16);__int128_t rhs=__int128_t(c.B)*(c.R2-1LL*(j-xi)*(j-xi));assert(__int128_t(d)>=rhs);local++;}prefix_count++;}if(chain.empty())assert(c.y==4096&&8LL*(std::abs(D/2-c.mode+c.gamma)+1)<=c.h8);else assert(c.y<chain.back().y&&overlap(chain.back(),c,m));chain.push_back(c);cert_count++;}assert(!chain.empty()&&final_ok(m,chain.back()));comparisons+=local;std::cerr<<"VERIFIED "<<m<<" "<<chain.size()<<" "<<local<<"\n";}
int main(int argc,char**argv){assert(argc==2);auto P=rows(511);nextrow=256;std::vector<std::thread>workers;for(int i=0;i<5;i++)workers.emplace_back([&]{for(;;){int m=nextrow.fetch_add(1);if(m>511)break;checkrow(P,m,argv[1]);}});for(auto&t:workers)t.join();std::cout<<"TOTAL accepted="<<cert_count<<" prefixes="<<prefix_count<<" full_signed_comparisons="<<comparisons<<"\n";}
```
