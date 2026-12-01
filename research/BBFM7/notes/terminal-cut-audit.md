# Reduced finite base and terminal dependency audit

Root #1, task #166, claim 7304979092. Base #397 exact head
0d17defb1037d4aca03aaf7e4669557600ec50cc, Research 46584073955 success.
Main inspected: 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## New finite-base reduction

For m>=512 the eventual #367 q=0 theorem covers every integer k
at or above H(m)=referenceMean(m,128)-5m/128, up to the center.
For w=2^i and a=128w, exp(a/m)>=1+a/m+(a/m)^2/2+(a/m)^3/6
by its nonnegative Taylor series. Hence each term of the reference mean is
at most 12 floor(m/w) w m^3 / (12m^3+6m^2 a+3ma^2+a^3).
Round every term upward by floor+1 and subtract floor(5m/128),
truncating at zero. This gives an integer cutoff U(m)>=H(m).
For m>=512 only k<U(m) need finite checking, and for all rows only
2<=k and k+1<center need checking by the existing structural reduction.
No transcendental evaluation or rounding oracle is needed.

Exact reproducible Python 3 count (executed locally):
```python
def center(m):
    return sum((m//(2**i))*2**i for i in range(m.bit_length()))
def cut(m):
    A=0
    for i in range(m.bit_length()):
        w=2**i
        a=128*w
        A+=12*(m//w)*w*m**3//(12*m**3+6*m*m*a+3*m*a*a+a**3)+1
    return max(0,A-5*m//128)
old=total=residual=0
for m in range(3,2048):
    c=center(m)
    old+=c
    hi=c-2
    if m>=512:
        hi=min(hi,cut(m)-1)
    n=max(0,hi-1)
    total+=n
    if m>=50:
        residual+=n
assert (old,total,residual)==(20972539,8600416,8594489)
print(old,total,residual)
```
Reduction of 12,372,123 comparisons (58.99%) versus the full lower half.
The last count additionally reuses #355 through n=99. This is a count,
not a proof of acceptance or a measured runtime speedup. A checker
should preserve the coefficient halo at k+1 and may still require full
source-state generation. No modifications to existing checkers.

## Dependency audit

#348 and #397 verified geometric joins: k=99/100, z=1/3,
lambda=1/8, N=128 (shift-four/shift-five overlap m/128).
The new small_of_two splits N<100000 / N>=100000 exactly.
shift_four_parameter proves the positive tilt conversion and m*lambda=N.
No monotonicity of a shifted saddle is necessary.

#406 head 08bc606c577447cc6b31c50e62a11e884836fc9d
Research 46594285644 success, literal source_edge.
#410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
Research 46587606637 success, unconditional_outer_lc_shift4
requires literal CenteredBits.refMean; the coverage sum identity
must still be formalized in a consumer importing both branches.
#353 and #397 have successful helper CI but not full large/moderate
source curvature theorems. #397 note supplies external rational
cells, not Lean acceptance. Thus these are separate mathematical
formalization obligations, not hidden behind hlow_margin.
#367 head 9759647ea866a0dcf782f857996e74c9f51daf73:
actual_numB_central_lc_concrete requires fullReplay=true.
Research 46579578905 failed at that pinned head.
#394 head 474daec96cb7b1438a8ea1b7f5344c4815ce6190:
source_through4095 has no premise in its signature but Research
46583437632 failed in BBFM7LazyCarry. It is not a verified finite base.
#434 Research 46603251373 in progress at inspection.

The new conjecture_of_reduced_regions states the explicit remaining
source obligations, using structural symmetry/odd reduction and all
center/tail boundary results. It is conditional and is NOT the
registered terminal proof. No other branches integrated here.
Local lean/lake/gh unavailable and direct git DNS failed; mandatory
local check not executed. Exact-head Research CI and peer review
required before crediting the new Lean declarations.
