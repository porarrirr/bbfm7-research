# Weighted quadratic envelope certificate source

The C++ certificate is embedded below so the research note tree remains Markdown-only. Extract it with:

    sed -n '/^```cpp$/,/^```$/{/^```/d;p}' research/BBFM7/notes/weighted-quadratic-envelope-certificate.md > /tmp/weighted-quadratic-envelope-certificate.cpp

Then compile and run it as documented in `weighted-quadratic-envelope-reproduce.md`.

```cpp
#include <gmpxx.h>
#include <vector>
#include <deque>
#include <cmath>
#include <cstdio>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <array>
#include <limits>
#include <chrono>
using namespace std;
using I=mpz_class; using R=mpq_class; using V=vector<I>; using J=__int128_t; using U=__uint128_t;
#ifndef NN
#define NN 512
#endif
constexpr int N=NN, P=1536, DIG=49, QP=56, RMAX=2*N-1, SCL=1000000, AS=1000, SS=1<<20, JS=1<<24, HM=1<<17;
const I SCALE=I(1)<<P; const uint64_t Q=1ULL<<QP; constexpr long long QE=1LL<<(QP-43);
int lowbit(int m){return m&-m;}
int degree(int m){int c=0;for(int w=1;w<=m;w*=2)c+=(m/w)*w;return 2*c;}
I pack(const V& v,int stretch=1){vector<uint64_t> a((v.size()*stretch-stretch+1)*DIG);for(size_t i=0;i<v.size();i++){size_t count=0;mpz_export(a.data()+i*stretch*DIG,&count,-1,sizeof(uint64_t),0,0,v[i].get_mpz_t());assert(count<=DIG);} I x;mpz_import(x.get_mpz_t(),a.size(),-1,sizeof(uint64_t),0,0,a.data());return x;}
V unpack(const I& x,int d){vector<uint64_t> a((d+1)*DIG);size_t c=0;mpz_export(a.data(),&c,-1,sizeof(uint64_t),0,0,x.get_mpz_t());assert(c<=a.size());V v(d+1);for(int i=0;i<=d;i++)mpz_import(v[i].get_mpz_t(),DIG,-1,sizeof(uint64_t),0,0,a.data()+i*DIG);return v;}
V slide(const V& v,int m,bool norm){int Jm=2*lowbit(m),d=v.size()+2*(Jm-1);V out(d);I s[2];int l=__builtin_ctz((unsigned)Jm);for(int k=0;k<d;k++){if(k<(int)v.size())s[k&1]+=v[k];int i=k-2*Jm;if(i>=0&&i<(int)v.size())s[k&1]-=v[i];assert(s[k&1]>=0);out[k]=s[k&1];if(norm)out[k]>>=l;}return out;}
int chooseint(int n,int k){int r=1;for(int i=1;i<=k;i++)r=r*(n-i+1)/i;return r;}
int ipow(int a,int b){int r=1;while(b--)r*=a;return r;}
int BA[6][6],BD[6][6],BE[6][6],ERR[3][6];
long long floordiv(J a,J b){assert(b>0);J z=(a>=0?a/b:-((-a+b-1)/b));assert(z>=numeric_limits<long long>::min()&&z<=numeric_limits<long long>::max());return (long long)z;}
long long ceildiv(J a,J b){return -floordiv(-a,b);}
J ab(J a){return a>=0?a:-a;}
R rat(long n,long d){R r(n,d);r.canonicalize();return r;}
long long rfloor(R a){a.canonicalize();I z;mpz_fdiv_q(z.get_mpz_t(),a.get_num_mpz_t(),a.get_den_mpz_t());assert(z.fits_slong_p());return z.get_si();}
long long rceil(R a){return -rfloor(-a);}
void init(){for(int d=-3;d<=2;d++){int *a=BA[d+3];for(int i=0;i<6;i++){for(int v=0;v<=d+3;v++)a[i]+=(v%2?-1:1)*chooseint(6,v)*ipow(d+3-v,5-i)*ipow(d+4-v,i);}for(int i=0;i<6;i++){BD[d+3][i]=(i?i*(a[i]-a[i-1]):0)+(i<5?(5-i)*(a[i+1]-a[i]):0);for(int j=max(0,i-2);j<=min(i,3);j++){int v=20*chooseint(3,j)*chooseint(2,i-j);assert(v%chooseint(5,i)==0);BE[d+3][i]+=v/chooseint(5,i)*(a[j+2]-2*a[j+1]+a[j]);}}}for(int i=0;i<6;i++){long long a=0,b=0,c=0;for(int d=0;d<6;d++){a+=abs(BA[d][i]);b+=abs(BD[d][i]);c+=abs(BE[d][i]);}ERR[0][i]=1+ceildiv((J)(5*QE+1)*a*N*SCL,(J)120*Q);ERR[1][i]=1+ceildiv((J)(5*QE+1)*b*N*N*SCL,(J)120*Q);ERR[2][i]=1+ceildiv((J)(5*QE+1)*c*N*N*N*SCL,(J)120*Q);}}
struct Flt{uint64_t m=0;int e=0;};
int bl(U x){if(x>>64)return 128-__builtin_clzll((uint64_t)(x>>64));if(x)return 64-__builtin_clzll((uint64_t)x);return 0;}
Flt norm(U x,int e){if(!x)return {};int b=bl(x),d=b-63;if(d>=0)return {(uint64_t)(x>>d),e+d};return {(uint64_t)(x<<(-d)),e+d};}
Flt cvt(const I& a){if(a==0)return {};int n=mpz_sizeinbase(a.get_mpz_t(),2),d=n-63;if(d<0)return {a.get_ui()<<(-d),d-P};int limb=d/64,s=d%64;uint64_t z=mpz_getlimbn(a.get_mpz_t(),limb)>>s;if(s)z|=(uint64_t)mpz_getlimbn(a.get_mpz_t(),limb+1)<<(64-s);assert(z>=(1ULL<<62)&&z<(1ULL<<63));return {z,d-P};}
vector<Flt> convert(const V& p){vector<Flt> v;v.reserve(p.size());for(auto &x:p)v.push_back(cvt(x));return v;}
vector<Flt> powers(int len,int num){vector<Flt> p(len);p[0]={1ULL<<62,-62};for(int j=1;j<len;j++)p[j]=norm((U)p[j-1].m*num,p[j-1].e-16);return p;}
vector<uint64_t> tilted(const vector<Flt>& p,const vector<Flt>& y,int &minexp){int maxh=-10000000;vector<Flt> pr(p.size());for(size_t j=0;j<p.size();j++){pr[j]=norm((U)p[j].m*y[j].m,p[j].e+y[j].e);if(pr[j].m)maxh=max(maxh,pr[j].e+62);}assert(maxh>=-P+150);minexp=min(minexp,maxh);vector<uint64_t> w(p.size());U W=0;for(size_t j=0;j<p.size();j++){if(!pr[j].m)continue;int d=pr[j].e+60-maxh;assert(d<=-2);w[j]=d<=-64?0:pr[j].m>>(-d);W+=w[j];}assert(W>=(U(1)<<60));for(auto &v:w)v=(U)v*Q/W;return w;}
struct Controls{long long blo,bhi,dlo,dhi,ehi;};
struct Cap{vector<uint64_t> q;vector<Controls> c;};
int c0(int m){return degree(m)/2;}
Controls ctrl(const vector<uint64_t>& q,int c,int r,int num,int i){int64_t yp[6],yd[6];for(int d=-3;d<=2;d++){yp[d+3]=yd[d+3]=1;for(int j=0;j<abs(d);j++){yp[d+3]*=d<0?65536:num;yd[d+3]*=d<0?num:65536;}}J a=0,b=0,e=0;for(int d=-3;d<=2;d++){int j=c+r-d;uint64_t v=j<0||j>2*c?0:(J)q[j]*yp[d+3]/yd[d+3];a+=(J)v*BA[d+3][i];b+=(J)v*BD[d+3][i];e+=(J)v*BE[d+3][i];}J den=(J)120*Q;return {floordiv(a*N*SCL,den)-ERR[0][i],ceildiv(a*N*SCL,den)+ERR[0][i],floordiv(b*N*N*SCL,den)-ERR[1][i],ceildiv(b*N*N*SCL,den)+ERR[1][i],ceildiv(e*N*N*N*SCL,den)+ERR[2][i]};}
array<long long,6> diffbounds(const vector<uint64_t>& q,int num){vector<long long> v(q.begin(),q.end());array<long long,6> out{};long long err=QE;J pw=N;for(int h=0;h<6;h++){J z=0;for(auto x:v)z=max(z,ab(x));out[h]=ceildiv((z+err)*pw,Q);vector<long long> w(v.size()+1);for(size_t i=0;i<w.size();i++){J a=i<v.size()?v[i]:0,b=i>0?v[i-1]:0;w[i]=a-((b*num)>>16);}v.swap(w);pw*=N;err=2*err+1;}return out;}
long double refdef(int M,long double tau){long double d=0;for(int w=1;w<=M;w*=2)d+=(long double)(M/w)*w/N*tanhl(tau*w/(2*N));return d;}
int getnum(int M,int l,int h){long double lo=1,hi=128,dist=(long double)(l+h)/(2*N);for(int i=0;i<40;i++){long double t=(lo+hi)/2;if(refdef(M,t)+3/t<dist)lo=t;else hi=t;}return llroundl(65536*expl(-(lo+hi)/(2*N)));}
struct Moment{R tl,tu,sl,su,ml,mu,gamma,Js;long long star,jup,glo;};
Moment moments(int m,int l,int h,int num){R y=rat(num,65536),x=1-y;R s=0,term=1;for(int j=1;j<=48;j++){term*=x;s+=term/j;}R tl=N*s,tu=N*(s+term*x/(49*y));tl.canonicalize();tu.canonicalize();assert(tu<=128);assert(y>=rat(3,5));Moment o;o.tl=tl;o.tu=tu;
 R sl=rat(2*m,N*N)*(1-rat(N,HM))-rat(8,3*N*N)-rat(2,(long)HM*HM),su=rat((N==256?9:17)*(m+1),(N==256?4:8)*N*N);assert(sl>0);o.sl=sl;o.su=su;o.ml=tl*sl*(1-tu*tu/(12*N*N))/4;o.mu=tu*su/4;assert(o.ml<=o.mu);o.gamma=y*(1-3*tu*tu/(4*N*N));assert(o.gamma>rat(1,2));R star=-rat(l+h,2*N)+(o.ml+o.mu)/2; o.star=rfloor(star*SS);R err=star-rat((long)o.star,SS);
 R rad=rat(h-l,2*N)+(o.mu-o.ml)/2+err; o.Js=su/4+rad*rad;o.jup=rceil(o.Js*JS);o.glo=rfloor(o.gamma*SCL);return o;}
array<long long,33> tailWeights;constexpr long long TS=1LL<<40;
void tails(){R a=rat(51,100);for(int j=1;j<=32;j++){R v=8;for(int k=0;k<2*j-1;k++)v*=a;if(v>1)v=1;tailWeights[j]=rceil(v*(long)TS);}tailWeights[0]=TS;}
long long global_bound(const array<long long,6>& D,int s,int num){R y=rat(num,65536),yy=1;for(int i=0;i<7;i++)yy/=y;R a=rat(abs(s),AS);R v=yy*(R((long)D[2])+2*a*(long)D[1]+(a*a+1)*(long)D[0]);return rceil(v*SCL);}
long long grid_error(const array<long long,6>& D,int s,int num){R y=rat(num,65536),yy=1;for(int i=0;i<5;i++)yy/=y;R h=rat(1,HM),h2=h*h,h3=h2*h,h4=h2*h2;R E0=yy*(R((long)D[2])*h2/4+R((long)D[4])*h4/30),E1=yy*(5*R((long)D[3])*h2/12+R((long)D[5])*h4/30),E2=yy*(R((long)D[4])*h2/3+R((long)D[5])*h3/15);R a=rat(abs(s),AS);return rceil((E2+2*a*E1+(a*a+1)*E0)*SCL);}
long long Qupper(const Controls& c,int s){return ceildiv((J)c.ehi*AS*AS-2*(J)s*(s>=0?c.dlo:c.dhi)*AS+((J)s*s+AS*AS)*c.bhi,(J)AS*AS);}
struct Result{bool ok=false;long long slack=LLONG_MIN;int num=0,s=0,minexp=0;long long ac=0;long long controls=0;};
Result test(int M,int l,int h,const vector<vector<Flt>>& p){Result ans;int c=c0(M),num=getnum(M,l,h);ans.num=num;if(5LL*num<3LL*65536||N*logl(65536.L/num)>127.99L)return ans;auto mom=moments(M,l,h,num);auto pow=powers(2*c+1,num);int star=mom.star;int rstar=floordiv((J)star*N,SS);int minexp=0;vector<Cap> caps(13);array<long long,6> D{};long double smin=1e20,smax=-1e20;for(int j=0;j<=32;j++){auto q=tilted(p[j],pow,minexp);auto d=diffbounds(q,num);for(int i=0;i<6;i++)D[i]=max(D[i],d[i]);if(j<=12)caps[j].q=move(q);if(j<4){for(int r=rstar-1;r<=rstar+1;r++){for(int i=0;i<6;i++){auto v=ctrl(caps[j].q,c,r,num,i);if(v.blo<=0)return ans;long double x=(long double)(v.dlo+v.dhi)/(v.blo+v.bhi);smin=min(smin,x);smax=max(smax,x);}}}}
 ans.minexp=minexp;int s=llroundl(AS*(smin+smax)/2);ans.s=s;if(s<0||s>128*AS)return ans;long long G=global_bound(D,s,num),err=grid_error(D,s,num);if(err>=5*SCL)return ans;
 int jlo=2*c+1,jhi=-1;constexpr uint64_t threshold=1ULL<<(QP-38);for(auto &cap:caps){for(int j=0;j<(int)cap.q.size();j++)if(cap.q[j]>threshold){jlo=min(jlo,j);jhi=max(jhi,j);}}
 if(jhi<0)return ans;int rlo=jlo-c-3,rhi=jhi-c+2;
 long long tailQ=0;for(int i=0;i<6;i++){J a=0,b=0,e=0;for(int j=0;j<6;j++){a+=abs(BA[j][i]);b+=abs(BD[j][i]);e+=abs(BE[j][i]);}J z=(J)(5*(threshold+QE)+1)*SCL;Controls v{0,ceildiv(z*a*N,(J)120*Q),-ceildiv(z*b*N*N,(J)120*Q),ceildiv(z*b*N*N,(J)120*Q),ceildiv(z*e*N*N*N,(J)120*Q)};tailQ=max(tailQ,Qupper(v,s));}
 vector<vector<long long>> mx(13,vector<long long>(rhi-rlo+1));vector<J> dist(rhi-rlo+1);const int dshift=2*__builtin_ctz((unsigned)N)+40; const J denom=(J)1<<dshift;for(int r=rlo;r<=rhi;r++){J d=max({(J)r*SS-(J)star*N,(J)star*N-(J)(r+1)*SS,J(0)});dist[r-rlo]=d*d;}
 J outside=max(J(0),min((J)star*N-(J)rlo*SS,(J)(rhi+1)*SS-(J)star*N));
 if(!(rlo<=rstar&&rstar<=rhi))return ans;J outside2=outside*outside;
 long long Bmax=LLONG_MAX;for(int j=0;j<=12;j++){for(int r=rlo;r<=rhi;r++){long long z=LLONG_MIN;for(int i=0;i<6;i++){auto v=ctrl(caps[j].q,c,r,num,i);z=max(z,Qupper(v,s));ans.controls++;}mx[j][r-rlo]=z;if(j<3&&abs(r-rstar)<=1)Bmax=min(Bmax,-z);}}
 if(Bmax<=0)return ans;
 vector<long long> av;for(int i=1;i<=24;i++){long double x=(long double)Bmax/SCL * ((long double)i/10) / ((long double)mom.jup/JS);av.push_back(max(1LL,llroundl(x)));}
 for(long long A:av){long long base=LLONG_MIN;array<long long,13> u{};vector<long long> ds(dist.size());for(size_t i=0;i<dist.size();i++)ds[i]=(long long)(((J)A*SCL*dist[i])>>dshift);for(int j=0;j<=12;j++){long long v=tailQ-(long long)(((J)A*SCL*outside2)>>dshift);for(size_t i=0;i<dist.size();i++)v=max(v,mx[j][i]-ds[i]);u[j]=v>=0?v:ceildiv((J)v*mom.glo,SCL);if(j<3)base=max(base,u[j]);}
 long long pay=0;for(int j=3;j<=12;j++)pay+=ceildiv((J)tailWeights[j]*max(0LL,u[j]-base),TS);pay+=ceildiv((J)tailWeights[13]*max(0LL,G-base),TS);long long variance=ceildiv((J)A*SCL*mom.jup,JS);
 long long bad=ceildiv(ab(base),1000000000)+1000;long long slack=-(base+pay+variance+err+bad);if(slack>ans.slack){ans.slack=slack;ans.ac=A;}}
 ans.ok=ans.slack>SCL/10;return ans;}
struct Tot{long long tests=0,controls=0,bands=0;long long minSlack=LLONG_MAX;int minexp=0,minw=9999,maxTau=0;};
bool cover(int M,int l,int h,const vector<vector<Flt>>& p,Tot& t){auto a=test(M,l,h,p);t.tests++;t.controls+=a.controls;t.minexp=min(t.minexp,a.minexp);if(a.ok){t.bands++;t.minSlack=min(t.minSlack,a.slack);t.minw=min(t.minw,h-l);t.maxTau=max(t.maxTau,(int)ceil(N*logl(65536.L/a.num)));return true;}if(h-l<=8){fprintf(stderr,"FAIL M=%d l=%d h=%d y=%d s=%d A=%lld slack=%lld exp=%d\n",M,l,h,a.num,a.s,a.ac,a.slack,a.minexp);return false;}int mid=(l+h)/2;return cover(M,l,mid,p,t)&&cover(M,mid,h,p,t);}
int main(int argc,char**argv){int start=argc>1?atoi(argv[1]):N,end=argc>2?atoi(argv[2]):RMAX;int dlow=argc>3?atoi(argv[3]):8,dhigh=argc>4?atoi(argv[4]):12;assert(N<=start&&start<=end&&end<=RMAX);assert(dlow<dhigh);init();tails();assert(sizeof(mp_limb_t)==8);vector<I> mass(end+1);mass[0]=1;vector<V> rows(end/2+1);rows[0]={SCALE};V prev={SCALE};deque<pair<int,V>> prefixes;Tot total;
 for(int m=1;m<=end;m++){int jm=2*lowbit(m);I wb=mass[m/2]<<(2*m);mass[m]=jm*mass[m-1]+wb;I aw=(mass[m-1]<<P)/mass[m],bw=(wb<<P)/mass[m];V bin(2*m+1);I cc=1;for(int k=0;k<=2*m;k++){bin[k]=(cc<<P)>>(2*m);if(k<2*m){cc*=2*m-k;cc/=k+1;}}V B=unpack(pack(rows[m/2],2)*pack(bin),degree(m));V A=slide(prev,m,false);assert(A.size()==B.size());V cur(B.size());for(size_t k=0;k<cur.size();k++){B[k]>>=P;cur[k]=((A[k]*aw)>>P)+((B[k]*bw)>>P);}if(m<=end/2)rows[m]=cur;prev=cur;
 if(m>=start-32){while(!prefixes.empty()&&prefixes.front().first<m-32)prefixes.pop_front();for(auto &pr:prefixes)pr.second=slide(pr.second,m,true);prefixes.emplace_back(m,cur);}
 if(m>=start){assert(prefixes.size()==33);vector<vector<Flt>> p;for(auto it=prefixes.rbegin();it!=prefixes.rend();it++)p.push_back(convert(it->second));Tot t;int lo=dlow*m/2,hi=(dhigh*(m+1)+1)/2;
 for(int l=lo;l<hi;l+=N/4){if(!cover(m,l,min(hi,l+N/4),p,t))return 2;}
 printf("M=%d N=%d range=%d..%d bands=%lld tests=%lld controls=%lld slack=%lld exp=%d minw=%d maxTau=%d\n",m,N,lo,hi,t.bands,t.tests,t.controls,t.minSlack,t.minexp,t.minw,t.maxTau);fflush(stdout);total.bands+=t.bands;total.tests+=t.tests;total.controls+=t.controls;total.minSlack=min(total.minSlack,t.minSlack);total.minexp=min(total.minexp,t.minexp);total.minw=min(total.minw,t.minw);total.maxTau=max(total.maxTau,t.maxTau);}}
 printf("TOTAL %d..%d bands=%lld tests=%lld controls=%lld slack=%lld exp=%d minw=%d maxTau=%d\n",start,end,total.bands,total.tests,total.controls,total.minSlack,total.minexp,total.minw,total.maxTau);
}
```
