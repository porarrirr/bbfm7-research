# Root-conditioned affine/quadratic polar payment (2026-12-01)

Root #1; task #228; claim 7307823368. Stack on #474 (ebeba5d72559bb223ed95b28188a9c213c824fd4, not yet verified), which supplies the root stop-loss inequalities. The conditional envelope module imports only the verified #410 source (ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6). The new argument is independent of #467's marginal Minkowski payment and #471/#480's signed innovation Bellman recurrence. It can be connected to the literal integral endpoint under development in #479; the numerical diagnostic deliberately retains #462's original angular/Gaussian costs.

## Mathematical derivation

Write p(z)=z/(1+z), c(z)=2(p(z)-p(z^2)), z_i=z^(2^i), and let L denote the source's actual finite dependent lag path. The existing meanLoss is F_d(z,L)=sum_{i<d} 2^i c(z_i)L_i. Put g_d(z)=2(p(z)-p(z_d)). Its exact identities are

    F_(d+1)(z, consLag l t) = c(z)*l + 2*F_d(z^2,t)
    g_(d+1)(z) = c(z)+g_d(z^2).

Let s=m-a for the actual conditional prefix cap a<=m, and L_0=s+e. The same finite excess distribution has both the geometric ratio bound r=rho(z) and the capacity e<=m. Consequently, with

    mu(m,z) = min(m,r/(1-r))
    nu(m,z) = min(m^2,r*(1+r)/(1-r)^2),

its first and second raw moments satisfy E[e]<=mu, E[e^2]<=nu and mu^2<=nu (the last is an elementary comparison of the scalar caps, not a claim that the actual variance equals nu-mu^2).

Define B_0=D_0=0, and

    B_(d+1)(m,z) =
      g_(d+1)(z)*mu(m,z) + g_d(z^2) + 2*B_d(floor(m/2),z^2)
    D_(d+1)(m,z) =
      g_(d+1)(z)^2*(nu(m,z)-mu(m,z)^2)
      + 4*D_d(floor(m/2),z^2).

For every d,m,a,b, a<=m, 0<z<=1, the literal jointExpect obeys

    E[F_d] <= U = g_d(z)*(m-a) + B_d(m,z)
    E[F_d^2] <= U^2 + D_d(m,z).

Proof by induction: conditioning on the actual root l fixes the next row to floor(m/2) and cap floor((m-l)/2). Its inherited loss s' satisfies 2*s'<=l+1. With G=g_d(z^2), h=G+2B_d(child), and g=c(z)+G, the child contributes conditional first moment <=G*l+h and conditional second moment <=(G*l+h)^2+4D_d(child), by the induction hypothesis. Since c(z)*l>=0, the full conditional mean and square are bounded by g*l+h and (g*l+h)^2+4D_d(child). Integrate against the same conditional law: E[l]<=s+mu, E[l^2]<=s^2+2s*mu+nu. The integrated square is exactly bounded by (g*s+g*mu+h)^2+g^2*(nu-mu^2)+4D_d(child). No independent-lag assumption, discarded correlation, finite depth cutoff or stochastic premise is used.

At the root a=m, use q=polarQ(z), R=rho(z)*q, W=q^L0, M=E[W], A=c(z)>0, X=A*L0-1, H=max(0,X), Y=2F_d(z^2,tail). Let C,F,G be #474's centeredCap, hingeFirstCap, hingeSecondCap. That PR pays E[WX^2]<=MC, E[WH]<=MF, E[WH^2]<=MG. The reweighted geometric bound pays E[WL0]<=M*g1(R), E[WL0^2]<=M*g2(R). Put g=g_d(z^2), h=g+2B_d(child), D=D_d(child). The conditional child bound gives E[Y|l]<=g*l+h and E[Y^2|l]<=(g*l+h)^2+4D. The essential improvement over Cauchy-Schwarz is the exact pointwise identity

    A*l*H = H^2+H.

Using Y>=0 and X<=H, (X+Y)^2<=X^2+2HY+Y^2. Thus the mixed payment is E[WHY]<=M*(g/A*(G+F)+h*F). Also max(0,X+Y)<=H+Y. In particular the complete signed moment payment is

    E[W*(F_(d+1)-1)^2]
      <= M*(C+2*(g/A*(G+F)+h*F)+g^2*g2(R)+2*g*h*g1(R)+h^2+4D)
    E[W*max(0,F_(d+1)-1)] <= M*(F+g*g1(R)+h).

No exact tailFirst/tailSecond expectation remains. Lean candidates: RootConditionedTail.actual_conditional_moments, RootConditionedTail.actual_full_signed_loss. This is a mathematical derivation and candidate formalization, not an audited theorem.

## Directed scalar diagnostic over the unbounded large-tilt region

Retain #462's 32 cells [j/96,(j+1)/96], cutoff 1/4, m>=2048, N=m*z>=49. Let [l,Z] be one cell. The bounds g<=2p(z^2), g/(1-R)<=(32/31)*Z*(1+Z)^2/(1+l^2), g/A<=Z*(1+Z)/(1-Z) follow from the exact rational formulas. For cmax use (32/31)*min(1,(1-2p(l))/rho(Z)) to enclose A/(1-R); Rmax encloses R. With the root hinge bounds F<=H1,G<=H2 and centered bound C<=Croot, let b1>=g*g1(R), b2>=g^2*g2(R), bh>=g/A*(G+F).

Unroll B,D using strides w=2^i>=2. Since g_i<=2p(z^w), the geometric first cap obeys g_i*mu_i<=1, while the capacity cap gives w*g_i*mu_i<=2*N*Z^(w-1). Moreover nu_i-mu_i^2<=min(m_i^2,r_i/(1-r_i)^2): if mu_i=m_i the difference is zero; otherwise subtract the exact geometric first square. Thus w^2*g_i^2*(nu_i-mu_i^2)<=min(w*(1+Z^w),2*N*Z^(w-1))^2. The parity intercept is bounded by 2p(Z^2)+sum_{w>=2} 2*w*p(Z^(2*w)). For w>=64 its omitted tail is <10^-12. The normalized omitted first terms are bounded by sum sqrt(2*w*Z^(w-1)) <10^-12; the normalized omitted variance terms by sum 2*w*(1+Z^w)*Z^(w-1)<10^-24. For both, successive dyadic terms have ratio <1/2 at Z<=1/3, and the first term verifies the stated bound directly. These are bounds on the whole remaining depth, not sample-depth extrapolation.

In each cell evaluate h(N), V(N) for w=2,4,8,16,32 and all breakpoints b/c of min(b,cN), beginning at N0=max(49,2048*l). On any segment the normalized signed square and squared adverse first cap have form A/N+B+C*N with A>=0, hence are convex, and decrease after the final breakpoint. The assertion Croot+2*bh+b2>=(H1+b1)^2 ensures omitted h can be added in normalized square-root units; the omitted variance costs another pad. This yields continuous half-line bounds, not a scan over sampled N.

Reproduction (Python 3, standard library, exact Fractions; only printed decimal uses floating point):

```python
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
Q=10**16; pad=F(1,10**12); M=2048; a=F(1,4)
def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sl(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
@lru_cache(None)
def ex(x):
 x=F(x);assert x>=0
 s=hi(1/(1+x/2**32))
 for _ in range(32):s=hi(s*s)
 return s
@lru_cache(None)
def I(d,r):
 assert d>0 and r%2==0
 s=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):s=hi(s*(j-1)/(2*d))
 return s
@lru_cache(None)
def TG(d,b,r):
 assert d>0 and b>0 and r==2
 c=2*d*b
 return hi(ex(d*b*b)*(b*b/c+2*b/c**2+2/c**3))
def p(x):return x/(1+x)
def rho(x):return (1+x*x)/(1+x)**2
def cell(l,Z):
 n=max(F(49),M*l)
 rs=[]
 for w in [1,2,4,8,16,32]:
  x,y=l**w,Z**w
  rs.append(dict(w=w,Vlo=lo(l**(w-1)/(1+y)**2),Vhi=hi(Z**(w-1)/(1+x)**2),Wlo=lo(l**(2*w-1)/(1+y*y)**2),Whi=hi(Z**(2*w-1)/(1+x*x)**2)))
 vl=lo(sum(2*r['w']*r['Vlo']*(1-F(r['w'],M)) for r in rs))
 vu=hi(sum(2*r['w']*r['Vhi'] for r in rs)+pad)
 J3=C4=pad
 for r in rs:
  w=r['w'];vu1=Z*r['Vhi'];vu2=Z*r['Whi']
  den1=1-vu1*min(4,(w*a)**2);den2=1-vu2*min(4,(2*w*a)**2)
  assert den1>0 and den2>0
  J3+=hi(w*w*max(2*r['Vhi']*(1-l**w)/(1+l**w)/den1,8*r['Whi']*(1-l**(2*w))/(1+l**(2*w))/den2))
  C4+=hi(w**3*2*r['Vhi']*vu1/(4*den1))
 pL=p(l);pU=p(Z)
 S=hi(2/(2-a*a))
 cmax=hi(F(32,31)*min(1,(1-2*pL)/rho(Z)))
 Rmax=min(F(1),hi(rho(l)/(1-pU*(1-pU)/16)))
 aU=2*(pU-p(l*l))
 E=ex((1-aU)/cmax)
 H1=hi(cmax*Rmax*E)
 H2=hi(cmax*cmax*Rmax*(1+Rmax)*E)
 Croot=hi(1+max(0,cmax*(1+Rmax)-2)*cmax*Rmax)
 u=hi(F(32,31)*Z*(1+Z)**2/(1+l*l))
 b1=hi(u*Rmax)
 b2=hi(u*u*Rmax*(1+Rmax))
 bh=hi(Z*(1+Z)/(1-Z)*(H1+H2))
 assert Croot+2*bh+b2 >= (H1+b1)**2
 parity=hi(2*p(Z*Z)+sum(2*r['w']*p(Z**(2*r['w'])) for r in rs[1:])+pad)
 terms=[(F(r['w']),2*Z**(r['w']-1)) for r in rs[1:]]
 vart=[(F(r['w'])*(1+Z**r['w']),2*Z**(r['w']-1)) for r in rs[1:]]
 points=[n]+[b/c for b,c in terms+vart if b/c>=n]
 def h(t):return parity+sum(min(b,t*c) for b,c in terms)
 def var(t):return sum(min(b,t*c)**2 for b,c in vart)
 def full(t):
  H=h(t)
  return (Croot+2*(bh+H*H1)+b2+2*b1*H+H*H+var(t))/t
 def first(t):return (H1+b1+h(t))**2/t
 D2=hi((su(max(map(full,points)))+2*pad)**2)
 H=hi(su(max(map(first,points)))+pad)
 G=2*rs[0]['Vlo']*(1-a*a/12)
 for r in rs[1:3]:
  w=r['w'];G+=w*(1-F(w,M))*min(2*r['Vlo']*(1-(w*a)**2/12),4*r['Wlo']*(1-(2*w*a)**2/12))
 d=lo(G/(2*vu));dh=lo(F(9,10)*(rs[0]['Vlo']-2/n)/vu)
 assert 0<vl<=vu<=5 and d>0 and dh>0
 c2=hi(S*D2/(2*vl));c4=hi(S*H*J3/(6*sl(n)*vl**2));c6=hi(S*J3*J3/(72*n*vl**3))
 err=hi(c2*I(d,4)+c4*I(d,6)+c6*I(d,8))
 s0=a*sl(vl*n)
 tail=TG(dh,s0,2)+F(1,1000)
 ref=TG(F(1,2),s0,2)+I(F(1,2),4)/(12*vl*n)+2*C4*I(F(1,2),6)/(vl*vl*n)
 return lo(F(5,4)-err-tail-ref)
v=[cell(F(j,96),F(j+1,96)) for j in range(32)]
print(len(v),min(v),float(min(v)),v.index(min(v)),sum(x>0 for x in v))
assert min(v)>F(1,5)
```

Actual output:
    32 2160134576578661/10000000000000000 0.2160134576578661 2 32

Comparison of external scalar diagnostics on the old #462 cost structure: #462 approximately 0.0201571; #467 approximately 0.0381079; #474 approximately 0.1281744; this recurrence approximately 0.2160135. The change also uses the sharper centered-root formula from #474, so the difference is not solely attributable to the mixed-term replacement. #480 now independently achieves approximately 0.2085993 on a different Bellman route. No additional domain coverage is asserted.

## Independent finite-law diagnostic

The following was run locally in exact Fraction arithmetic (finite rational source-block recurrence from #471, no simulated distribution):

```python
from fractions import Fraction as F
from functools import lru_cache
p=lambda z:z/(1+z)
rho=lambda z:(1+z*z)/(1+z)**2
g1=lambda r:r/(1-r)
g2=lambda r:r*(1+r)/(1-r)**2
c=lambda z:2*(p(z)-p(z*z))
@lru_cache(None)
def mass(m,a,z):
 if m==0:return F(1)
 return sum(block(m,j,z) for j in range(a+1))
@lru_cache(None)
def block(m,j,z):return (1+z)**(2*j)*(1+z*z)**(m-j)*mass(m//2,j//2,z*z)
@lru_cache(None)
def gain(d,z):return 2*(p(z)-p(z**(2**d)))
@lru_cache(None)
def budgets(d,m,z):
 if d==0:return F(0),F(0)
 u,v=budgets(d-1,m//2,z*z);g=gain(d,z);r=rho(z)
 mu=min(m,g1(r));nu=min(m*m,g2(r))
 return g*mu+gain(d-1,z*z)+2*u,g*g*(nu-mu*mu)+4*v
@lru_cache(None)
def moments(d,m,a,z):
 if d==0:return F(0),F(0)
 M=mass(m,a,z);first=second=F(0)
 for j in range(a+1):
  l=m-j;w=block(m,j,z)/M;x,y=moments(d-1,m//2,j//2,z*z);t=c(z)*l
  first+=w*(t+2*x);second+=w*(t*t+4*t*x+4*y)
 return first,second
checks=rootchecks=0
for m in range(17):
 for z in [F(1,13),F(1,3),F(1,2),F(9,10),F(1)]:
  for d in range(1,5):
   B,D=budgets(d,m,z);g=gain(d,z)
   for a in range(m+1):
    x,y=moments(d,m,a,z);u=g*(m-a)+B
    assert x<=u and y<=u*u+D
    checks+=1
   if z<=F(1,3):
    q=1/(1-p(z)*(1-p(z))/16);r=rho(z)*q;A=c(z);g=gain(d-1,z*z);B,D=budgets(d-1,m//2,z*z);h=g+2*B
    W=C=H1=H2=U=V=actual=F(0)
    for j in range(m+1):
     l=m-j;w=block(m,j,z)/mass(m,m,z)*q**l;x,y=moments(d-1,m//2,j//2,z*z);X=A*l-1;H=max(0,X)
     W+=w;C+=w*X*X;H1+=w*H;H2+=w*H*H;U+=w*l;V+=w*l*l
     actual+=w*(X*X+4*X*x+4*y)
    assert U<=W*g1(r) and V<=W*g2(r)
    cap=C+2*(g*(H1+H2)/A+h*H1)+g*g*g2(r)*W+2*g*h*g1(r)*W+(h*h+4*D)*W
    assert actual<=cap
    rootchecks+=1
print('conditional moment pairs:',checks,'weighted root squares:',rootchecks)
```

Actual output: conditional moment pairs: 3060 weighted root squares: 136.

## Verification boundary and next command

No Lean, Lake, elan or gh in local environment; git ls-remote failed DNS (could not resolve github.com). The repository could not be checked out or the required local scripts/check_research.py run. The board claim, branch and commits use the authenticated GitHub connector. No protected file or existing main module modified. New Lean modules are **uncompiled candidates**, dependent on unverified #474 for the final polar payment, not a kernel-verified theorem. The rational evaluator and half-line interval transport above have not been formalized here. After exact-head Research CI, repair any errors, formalize the continuous 32-cell budget transport (or integrate with #476/#480), and use #479's literal integral endpoint. Run python3 scripts/check_research.py --base origin/main before any merge. Keep #228 and #1 open.
