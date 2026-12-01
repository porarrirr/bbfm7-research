# Reproduction of the exact conditional suffix and reduced row cutoff

The first note and certificate explain the analytic enclosure and the interval arithmetic. This companion gives the exact continuation code for the second stage. It is external C++ computation, not Lean kernel evidence.

Extract the C++ fence of modulus-reweighted-phase-48-certificate.md into base.cpp. The common prefix for the conditional suffix program is everything before `struct G{`. Insert the negative-argument reflection into the interval sine and cosine (the original tested source had a comment on the sine definition, otherwise these are the same operations). For the singleton zero interval, return 0 and 1 respectively; this is harmless and avoids a recursion on that exact point.

```python
from pathlib import Path
s=Path("base.cpp").read_text()
p=s.split("struct G{",1)[0]
p=p.replace("I Sin(I x){", "I Sin(I x){\n if(x.l==0 && x.h==0)return I(0);\n if(x.h<=0)return -Sin(-x);")
p=p.replace("I Cos(I x){", "I Cos(I x){if(x.l==0 && x.h==0)return I(1);if(x.h<=0)return Cos(-x);")
Path("shoulder.cpp").write_text(p+Path("suffix.cpp").read_text())
s=s.replace("int l=j>=-9?", "int l=a.t.l>=(N/I(8192)).h?")
s=s.replace("I(524288)", "I(8192)").replace("I(.99999)", "(1-sq(I(b.h)*N/I(8192))/12)").replace("I(1e-15)", "I(1e-11)")
Path("phase8192.cpp").write_text(s)
```

Save the following fence as suffix.cpp. Build both with `g++ -O3 -std=c++20 -fno-fast-math -ffp-contract=off FILE.cpp -Wl,-l:libmpfr.so.6 -o NAME`. Run:

```sh
for s in $(seq 0 4 124); do ./shoulder 128 $s $((s+4)) 256 1 48 4; done
for s in $(seq 0 16 240); do ./phase8192 256 $s $((s+16)) 48 64 512 64 1; done
for s in $(seq 0 16 112); do ./phase8192 128 $s $((s+16)) 64 128 256 32 1; done
for s in $(seq 0 16 48); do ./phase8192 64 $s $((s+16)) 128 384 128 16 1; ./phase8192 64 $s $((s+16)) 384 512 128 16 1; done
```

Require every run to return PASS, displayed lower > .015, upper <2. The rigorous flag 1 is mandatory.

```cpp
#include <chrono>
struct CI{I r,i;CI(I a=I(0),I b=I(0)):r(a),i(b){}};
CI operator+(CI a,CI b){return {a.r+b.r,a.i+b.i};} CI operator*(CI a,CI b){return {a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r};} CI operator*(I a,CI b){return {a*b.r,a*b.i};}
CI cislog(I log,I phase){I A=Exp(log);return {A*Cos(phase),A*Sin(phase)};}
constexpr int LC=64,AC=8,CUT=-2,JLO=-12,JHI=6,LEN=19;
struct Node{std::array<I,LC+1> R;std::array<CI,LC+1> C;};
struct Out{std::array<I,AC+1> ints;I density;};
int main(int argc,char**argv){mpfr_init2(tmp,80);int UC=argc>1?atoi(argv[1]):32,first=argc>2?atoi(argv[2]):0,last=argc>3?atoi(argv[3]):UC,mesh=argc>4?atoi(argv[4]):128;rigorous=argc<=5||atoi(argv[5])!=0;int nlimit=argc>6?atoi(argv[6]):48;int nmin=argc>7?atoi(argv[7]):4;
 double worst=1e99,maxD=0;int count=0;
 for(int ui=first;ui<last;++ui){
  auto start=std::chrono::steady_clock::now();I u=I(UC+ui,UC+ui+1)/I(2*UC);I tc=u*std::ldexp(1.,CUT);
  int ml=max(1,(int)std::floor((I(nmin)/tc).l)-1),mh=(int)std::floor((I(nlimit)/tc).h); std::vector<Out> out(mh+1);std::vector<I> Ns(mh+1);std::vector<char> valid(mh+1);for(int m=ml;m<=mh;++m){I N=I(m,m+1)*tc;if(N.h<nmin||N.l>nlimit)continue;Ns[m]=cap(N,nmin,nlimit);valid[m]=1;}
  std::array<Level,LEN> levels; for(int j=JLO;j<=JHI;++j)levels[j-JLO]=level(u*std::ldexp(1.,j));
  std::vector<I> betas; for(int k=0;k<32*mesh;){int step=k<mesh?1:k<2*mesh?2:k<4*mesh?4:k<8*mesh?8:k<16*mesh?32:64;int next=min(32*mesh,k+step);betas.emplace_back((double)k/mesh,(double)next/mesh);k=next;}
  for(I beta:betas){
   I width=I(beta.h)-I(beta.l);std::array<Data,LEN> ds;
   for(int j=JLO;j<=JHI;++j){auto a=levels[j-JLO];if(beta.h<=8)ds[j-JLO]=data(a,beta);else{I x=a.t*beta,z=Exp(-a.t);I y1=cap(I(4)*a.v*sq(Sin(x/2)),0,1),y2=cap(I(4)*a.v2*sq(Sin(x)),0,1);double lo1=sq((1-z)/(1+z)).l,lo2=sq((1-sq(z))/(1+sq(z))).l;ds[j-JLO].L1=Log(I(max(lo1,(1-y1).l),min(1.,(1-y1).h)));ds[j-JLO].L2=Log(I(max(lo2,(1-y2).l),min(1.,(1-y2).h)))/2;}}
   std::vector<Node> prev;
   if(beta.h<=8){
    int high=CUT;while((mh>>(high-CUT+1))>0)++high;
    prev.resize(1);prev[0].R[0]=I(1);prev[0].C[0]=CI(I(1));
    for(int j=high;j>=CUT;--j){int nmax=mh>>(j-CUT),lmax=min(LC,nmax);const auto& a=levels[j-JLO];const auto& d=ds[j-JLO];
     std::vector<CI> p1(nmax+1),p2(lmax+1);std::vector<I> rpow(lmax+1);p1[0]=p2[0]=CI(I(1));rpow[0]=I(1);
     I amp1=Exp(d.L1),amp2=Exp(d.L2),pa1(1),pa2(1);for(int l=1;l<=nmax;++l){pa1=pa1*amp1;I ph=-I(2*l)*d.alpha;p1[l]=CI(pa1*Cos(ph),pa1*Sin(ph));}
     for(int l=1;l<=lmax;++l){pa2=pa2*amp2;I ph=-I(l)*(I(2)*d.alpha+d.b);p2[l]=CI(pa2*Cos(ph),pa2*Sin(ph));rpow[l]=rpow[l-1]*a.r;}
     std::vector<Node> cur(nmax+1);cur[0].R[0]=I(1);cur[0].C[0]=CI(I(1));
     for(int n=1;n<=nmax;++n){Node& nd=cur[n];const Node& nx=prev[n/2];I rs(0);CI cs;int cap=min(n,LC);
      for(int l=cap;l>=0;--l){int g=max(0,(l-(n%2)+1)/2);I w=rpow[l];rs=rs+w*nx.R[g];CI gp=p1[n-l]*p2[l];cs=cs+w*(gp*nx.C[g]);nd.R[l]=rs;nd.C[l]=cs;}
     }
     prev=std::move(cur);
    }
   }
   for(int m=ml;m<=mh;++m)if(valid[m]){
    I N=Ns[m],lam=N/I(8192);I L(0),P(0),A(0);
    for(int j=JLO;j<=JHI;++j){const auto& d=ds[j-JLO];int nlo,nhi;if(j<CUT){int mult=1<<(CUT-j);nlo=m*mult;nhi=(m+1)*mult-1;}else nlo=nhi=m>>(j-CUT);
     if(j<CUT && levels[j-JLO].t.l<lam.h)nlo=0;
     A=A+I(nlo)*I(min(0.,max(d.L1.h,d.L2.h)));
     if(j<CUT&&beta.h<=8){L=L+I(nlo,nhi)*d.L1;P=P-I(2)*I(nlo,nhi)*d.alpha;}
    }
    double env=min(1.,Exp(I((A+sq(beta*I(lam.h))).h)).h);
    out[m].density=out[m].density+I(env)*width;
    if(beta.h>8){for(int a=0;a<=AC;++a)out[m].ints[a]=out[m].ints[a]-I(env)*I(sq(I(beta.h)).h)*width;continue;}
    L=L+I(-(N*sq(beta)/4096).h,0);P=P+I(-(N*beta*sq(beta)/I(4096.*4096.)).h,0);
    I sh=2+I(min(1.,max(0.,((N-4)/4).l)),min(1.,max(0.,((N-4)/4).h)));
    CI fine=cislog(L,P+sh*beta);
    I err=I(env)*(I(4)/3*(I(2)*beta+sq(beta))*sq(tc)/3+I(2)*beta*I(lam.h)+I(.0055)+I(.000002));
    Node& nd=prev[m];
    for(int a=0;a<=AC;++a){int aa=min(a,m);I val=(fine*nd.C[aa]).r/nd.R[aa];double low=(I(max(-env,val.l))-err).l;double mult=low>=0?(sq(I(beta.l))*(1-sq(I(beta.h)*lam)/12)).l:sq(I(beta.h)).h;out[m].ints[a]=out[m].ints[a]+I(low)*I(mult)*width;}
   }
  }
  double local=1e99;int lm=0;
  for(int m=ml;m<=mh;++m)if(valid[m]){I N=Ns[m],a=I(3)*I(N.l)/20;I tail=I(4)*Exp(-I(32)*a)*(I(1024)/a+I(64)/sq(a)+I(2)/(a*sq(a)))+I(1e-11);I dtail=I(4)*Exp(-I(32)*a)/a+I(1e-11);
   double l=1e99;for(int a=0;a<=AC;++a)l=min(l,out[m].ints[a].l);double dl=((I(l)-tail)*I(N.l)*Sqrt(I(N.l))).l;double du=((out[m].density+dtail)*Sqrt(I(N.h))).h;maxD=max(maxD,du);++count;if(dl<local){local=dl;lm=m;}if(dl<worst){worst=dl;printf("worst %.10g ui %d M %d N %.4f %.4f upper %.8g\n",dl,ui,m,N.l,N.h,du);fflush(stdout);}
  }
  printf("u %d M %d..%d local %.10g M %d count %d sec %.1f\n",ui,ml,mh,local,lm,count,std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());fflush(stdout);
  if(local<=.015){printf("FAIL\n");return 1;}
 }
 printf("PASS cells %d lower %.12g upper %.12g\n",count,worst,maxD);mpfr_clear(tmp);
}
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3358 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
