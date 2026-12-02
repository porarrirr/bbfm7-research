# Recovered root damping in the actual retained-two Taylor error

Root #1; task #228; claim 7305257718. Complementary to the concurrent
root high-arc MGF claim 7305207833: this contribution pays the **low-arc
mixed Taylor term** on the same dependent law, retaining the deeper
deterministic reserve. Pinned base #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
(Research 46587606637 success). No existing source modification.

## Actual-source mathematical result

Let E be the literal jointExpect(d+1,m,m,0,z) law, let L=l(0)
be its first lag, and let p=z/(1+z), v=p(1-p), r=1-2v.
Take 0<z<=1 and 0<=theta<=1/2, and put c=v(1-cos(theta)).
For B>=c, write G_tail for the unchanged deterministic clipped group
reserve of layers 1..d, and R=2*m*c+G_tail.

At the root there are exactly 2*(m-L) original Bernoulli bits of stride
one, and L merged bits. The clipped reserve pays 2*(m-L)*c on the
original bits; ignore the nonnegative merged payment. For each deeper
layer use the already verified two-original-or-one-merged group
minimum, and charge each omitted factor at most B. Therefore the
actual retained-j factor is at most

    exp(-R+j*B) * W,  W=exp(2*c*L).

Unlike bounding a good event and its complement, this does not discard
any root paths and does not require independence of the other lags.

### Finite MGF and same-law mixed term

The literal excessWeight ratio is w(i+1)<=r*w(i), by
SourcePathKernel.excessWeight_step, including its zero padding.
The existing exact finite affine-test MGF identity gives

    (1-r*q) sum_i w(i) q^i <= (1-r) sum_i w(i), q>=1.

For q=exp(4*c), the cosine tangent inequality gives 4*c<=v/2.
Since q*(1-4*c)<=1 and r=1-2*v,

    r <= (1-3*v/2)*(1-4*c),
    r*q <= 1-3*v/2.

In particular 1-r*q>0. Normalize by the actual positive source
mass, and use joint_marginal at i=0. This proves

    E[W^2] <= (1-r)/(1-r*q) <= 4/3.

No geometric random variable is substituted for the source. For every
real test f of the entire lag path, exact same-law Cauchy-Schwarz gives

    E[W*abs(f)] <= sqrt(4/3)*sqrt(E[f^2])
                 <= (7/6)*sqrt(E[f^2]).

Taking f=1 also gives E[W]<=7/6. This pays the mixed term even though
the root loss, the phase, and all other lag coordinates are dependent.

Let U=fourthBudget(m,d,z,theta), T=cubicBudget(m,d,z,theta) be the
already source-linked exact maximum group Taylor budgets. Let
P=(bitsMean(actualBits)-k)*theta. The retained-two Taylor telescope
gives the pointwise error <= exp(-R+2B)*W*(U+T^2/2+abs(P)*T).
Use joint_abs_cap, the linearity of the actual expectation, and the
two MGF bounds above. The resulting inequality is

    |ExactFourier.phase(numB(2*m),z,k,theta) - mixGaussian|
       <= (7/6) exp(-R+2B) (U+T^2/2+sqrt(E[P^2])*T).

The endpoint is the literal original numerator (exhausting depth
m<2^(d+1)), not an abstract independent model. The B guard is
elementary (B=1/2 always works), not an unknown proof obligation.
The phase L2 norm is the actual explicit expectation, not a supplied
inequality. For a numerical full-region certificate it must still be
bounded using existing source moments.

## Quantitative gain versus the deterministic all-path reserve

On the continuous subdomain 0<z<=1/8, N=m*z>=49,
1/4<=theta<=1/2, we have

    v(z)>=64*z/81,
    v(z^2)<=z^2<=81*v(z)/512,
    2*c>= (9/10)*v(z)*theta^2,
    old root group minimum g<=2*v(z^2)*theta^2.

The first two are rational logistic inequalities. The last two follow
from cosine_low and 1-cos(2theta)<=2theta^2. Thus

    m*(2*c-g) >= (1/2)*m*v(z)*theta^2 >= 98/81 > 1.

The new full Taylor multiplier is consequently at most
(7/6)*exp(-1) <= 7/15 < 1/2 times commonReserve with identical B
and identical deeper group payments. This is a uniform analytical
gain, not a sampled numerical gain. It is a comparison with the
deterministic group-minimum bound, NOT a claim that every existing
#158/#353/#397 good/bad-stratum certificate has been improved or that
the whole large-tilt region is already proved. Where the root group
minimum was already sharp, one can keep the existing bound.

## Integrated consequence (mathematical, not formalized here)

Set B=c and drop the nonnegative deeper reserve to obtain, for m>1,

    (7/6)*exp(-2*(m-1)*c)
      <= (7/6)*exp(-D*theta^2), D=(9/10)*(m-1)*v > 0.

Let U1=fourthBudget(m,d,z,1), T1=cubicBudget(m,d,z,1), and
sigma=sqrt(E[(bitsMean(actualBits)-k)^2]). The definitions are
homogeneous for theta>=0: U=U1*theta^4, T=T1*theta^3, and
sqrt(E[P^2])=sigma*theta. Multiplying the error by
2*(1-cos(theta))<=theta^2 and integrating on 0<=theta<=a<=1/2,

    integral error <= (7/6)*[(U1+sigma*T1)*I6(D) + T1^2*I8(D)/2],

where Ij(D)=integral_(0,infinity) t^j exp(-D*t^2) dt,
I6(D)=15*sqrt(pi)/(16*D^(7/2)),
I8(D)=105*sqrt(pi)/(32*D^(9/2)).
These follow by the existing Gaussian moment recurrence. This gives
a stratum-free integrated payment; keeping the deeper reserve gives
sharper piecewise Gaussian envelopes. The Lean module proves the
pointwise source endpoint candidate, not this integrated corollary.

## Independent exact rational diagnostic

The following was executed using Python fractions. It constructs the
literal dyadic prefix weights with the common positive base factored
out, and enumerates the actual dependent paths for the smaller rows.
It checks rational upper majorants of the MGF and mixed payment, NOT
a kernel proof or the full curvature-cell replay.

```python
from fractions import Fraction as F
from functools import lru_cache
@lru_cache(None)
def mass(m,a,z):
    if m==0:return F(1)
    r=(1+z*z)/(1+z)**2
    return sum(r**(m-j)*mass(m//2,j//2,z*z) for j in range(a+1))
@lru_cache(None)
def paths(m,a,z):
    if m==0:return (((),F(1)),)
    r=(1+z*z)/(1+z)**2
    return tuple(((m-j,)+l,r**(m-j)*v) for j in range(a+1)
                 for l,v in paths(m//2,j//2,z*z))
zs=[F(1,32),F(1,8),F(1,3),F(1,2),F(8,9),F(1)]
ts=[F(0),F(1,8),F(1,4),F(3,8),F(1,2)]
count=0; pathcount=0; crosschecks=0; maxmgf=F(0)
for m in range(25):
    for z in zs:
        r=(1+z*z)/(1+z)**2; v=z/(1+z)**2
        root=[r**l*mass(m//2,(m-l)//2,z*z) for l in range(m+1)]
        W=sum(root); assert W==mass(m,m,z)
        for t in ts:
            q=1/(1-2*v*t*t)
            M=sum(w*q**l for l,w in enumerate(root))/W
            assert M<=F(4,3)
            maxmgf=max(maxmgf,M);count+=1
            if m<=12:
                P=paths(m,m,z); assert sum(w for _,w in P)==W
                q1=1/(1-v*t*t); assert q1*q1<=q
                S=F(0);X=F(0)
                for l,w in P:
                    f=abs(sum(F(2**i)*j for i,j in enumerate(l))-F(m,3))
                    S+=w*q1**(l[0] if l else 0)*f; X+=w*f*f
                assert S*S<=F(4,3)*W*X
                pathcount+=len(P);crosschecks+=1
print(count,crosschecks,pathcount,float(maxmgf))
assert F(9,10)-F(81,256)>F(1,2)
assert F(1,2)*49*F(64,81)*F(1,16)==F(98,81)>1
assert F(7,6)*F(2,5)<F(1,2)
```

Executed: 750 MGF checks, 390 mixed checks, 11790 enumerated weighted
paths, maximum rational MGF diagnostic approximately 1.1352832977316056
(float used only for printing). All rational assertions pass.

## Evidence and remaining obligation

Lean candidates:
actual_retained_recovered, actual_root_weight_square, actual_weighted_abs,
actual_mixture_error_recovered, actual_source_error_recovered,
recovered_gain_large, recovered_half_common, in
Swarm/Contributions/BBFM7RootWeightedTaylor.lean.
No sorry, native shortcuts, axioms, previous-row LC or modifications
of protected sources. Local Lean/Lake/gh missing and git ls-remote
failed DNS. Mandatory local check_research.py not executed.
Draft PR requires exact-head Research CI and independent review.
The full large/moderate curvature integrals, actual moment substitutions,
and continuous cells still require certification; no hlow_margin or
terminal proof claimed. The next mathematical step is to use the
recovered reserve in the actual large-tilt integral, rather than
replay the older good/bad event bounds.
