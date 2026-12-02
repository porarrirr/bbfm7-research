# Sharp two-moment signed deficit envelope and closed moderate replay

Refs #1, #446, #456, #397, #410. Claim 7305838701.
Stacked on exact #456 head 945efef62b0dffe6570dd323032285f09eca8380
(common #410 Research-successful head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6,
run 46587606637). #456 itself is an unverified dependency, not an audited
theorem. Three new Lean modules and this note, no edits to existing files.
Independent of #457 angular-recovery and #458 free-carry law approaches.

## New mathematics: optimal quadratic envelope for the actual score

The true mean loss X is nonnegative. The existing conditional carry
transport of #456 gives monotone-payoff domination by a finite completed
geometric affine comparator Y with exact mean mu and variance at most v.
Let the actual saddle shift S=4/(1-z) satisfy 0<=s<=S<=U.

The old bound uses max(S^2, max(0,Y-S)^2)<=S^2+(Y-S)^2.
Instead set, for arbitrary t>0,

    Q(s,t,y)=((t+1)*y-2*s)^2/(4*t).

The two identities

    4*t*Q(s,t,y)=((t+1)*y-2*s)^2
    4*t*(Q(s,t,y)-y*(y-2*s))=((t-1)*y+2*s)^2

prove Q>=0 and Q>=y*(y-2*s) for ALL real y. Therefore, for
any y, the monotone envelope of the squared signed deficit satisfies

    max(S^2,max(0,y-S)^2) <= U^2+Q(s,t,y).

Indeed, if y<=2S the envelope is S^2. Otherwise y>=0 and its
second branch is S^2+y*(y-2S)<=U^2+y*(y-2s).
This proof does not need any unsupported-path positivity assumption.

After applying #456's actual_carry_eval and outward adjoint
coefficient transport, linearity and its exact finite comparator moments
give

    E[(X-S)^2] <= U^2
        +(1/2+t/4+1/(4*t))*(mu^2+v)
        -(s+s/t)*mu+s^2/t.

This is not an independence assumption on the actual lags, nor an
assumed actual moment. The only remaining input here is explicit
scalar coefficient/ratio/capacity enclosures. The theorem
ModerateYoungEnvelope.literal_prefix_young applies directly to the
literal meanLoss on jointExpect D m m 0 z (including D>d).
The exact same comparator is used for its mean and its variance.
For outward upper variance v the coefficient of v is positive.

Writing A=mu^2+v and B=A-4*s*mu+4*s^2, the extra charge is

    (A-2*s*mu)/2 + (t*A+B/t)/4.

The infimum for A,B>0 is at t=sqrt(B/A), and equals
(A-2*s*mu+sqrt(A*B))/2. The square proof above justifies ANY
positive rational t, so no approximate minimizer needs to be trusted.
Use the directed upper square-root of B/A as t and take the minimum
with the old valid budget. The old upper and the new upper are on
the same prefix; the coarse L2 and one-sided first-moment payments
are unchanged. For the empty prefix the exact charge is S^2.

This is a genuine change to the signed phase-square majorant, not
simply a finer z mesh or a different rounding threshold.

## Exact external experiment

Independent Python Fraction/integer replay used M=2048, the original
#456 adaptive bisection strategy, identical acceptance >1/100,
same actual carry adjoint and same inherited analytic budgets. Exponential
upper bounds were also changed to a uniform directed square recurrence:

    e=up(1/(1+x/2^32))
    repeat 32 times: e=up(e*e)

because exp(-u)<=1/(1+u) for u>=0. No Taylor remainder, no float and
no special large-x branch is needed. The Lean expUpper_sound proof
candidate just uses the exponential tangent and monotonic squaring.

Independent baseline with old square envelope and 32-square exponential
(using the large-x shortcut for the baseline): 77 accepted leaves,
minimum 1367160174658804607/10^20. With new quadratic charge and
uniform 32 squares: 62 accepted closed leaves, all contiguous, no
failed leaves and both endpoints covered. Minimum exact rational

    1181923642087744131 / 100000000000000000000 > 1/100

at z interval [41/48,1973/2304], cutoff 5/128. This is a 15-leaf
reduction, approximately 19.5%; minimum margins are on different
adaptive covers and should not be interpreted as a pointwise decrease.
The domain is the full required unbounded moderate saddle m>=2048,
1/3<=z<=8/9, not a sampled row range or a larger asymptotic threshold.

The actual independently executed script SHA256:
cf8f273fc3296067e3e6376a31822eb07335f08f2e53d913f39b05c5fe79881a.
To reproduce starting with the full Python listing in the pinned #456
note moderate-unbounded-signed-carry.md, replace its exp routine with:

```python
@lru_cache(None)
def ex(x):
    x=F(x); assert x>=0
    v=hi(1/(1+x/2**32))
    for _ in range(32): v=hi(v*v)
    return v
```

Replace only the line defining sq in bounds with:

```python
E2=var+mu*mu
if E2>0:
    tau=su((E2-4*sL*mu+4*sL*sL)/E2)
    cost=max(F(0),(F(1,2)+tau/4+1/(4*tau))*E2
             -(sL+sL/tau)*mu+sL*sL/tau)
else:
    cost=F(0)
sq=sU*sU+min(var+max((mu-sL)**2,(mu-sU)**2),cost)
```

The exact formulas TG(d,a,2) and volume(c,2048,vu,2) can equivalently
be expanded to their three terms; the actual executed script used
those expanded formulas and integer bisection coordinates from 0 to
8192. Print integer cell endpoints by converting z to
(9*z-3)*8192/5 and the cutoff to 128*a.
The 62 literal endpoint/cutoff triples are stored in
BBFM7ModerateYoungCells.lean, not the externally computed margins.

## Kernel replay candidates

* BBFM7ModerateYoungEnvelope.lean: the global exact square majorants,
  moment evaluation and literal signed-prefix source transport, with
  no free joint stochastic moment premise.
* BBFM7ModerateYoungReplay.lean: independent executable rational
  evaluator including directed floors, sqrt endpoints, the uniform
  exponential upper bound, exact carry coefficient and moment
  recurrences, Gaussian and arc budgets; closed tail constant guards.
* BBFM7ModerateYoungCells.lean: one closed decide +kernel per 62
  actual scalar cells, aggregate all_cells_accepted, and actual_cell_cover
  for every real z in [1/3,8/9]. No stored accepted margin values and no
  external acceptance hypothesis in these proposed numerical declarations.

## Verification boundary

Local Lean/Lake/gh absent, git ls-remote failed DNS. Mandatory
check_research.py --base origin/main and leanchecker/axiom audit could
not run. The newly submitted Lean declarations are uncompiled candidates;
do not interpret the external result as proof that the 62 Lean decisions
succeeded. No new axiom, placeholder or native proof shortcut intended.
Request Research CI and review at exact head. The literal source upper
moment now has a sharper mathematical form, and the remaining scalar
replay is explicit rather than just a Python assertion, but full
real-to-rational row/arc/integral transport (including inherited #456
analytic inequalities, square-root soundness, and all-depth coarse
transport) still needs completion and validation. No terminal theorem,
no full moderate LC theorem claimed. Keep #446/#1 open.
