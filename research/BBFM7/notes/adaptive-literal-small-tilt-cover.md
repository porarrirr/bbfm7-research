# Adaptive literal replay for the small-tilt endpoint

Refs #1, #314, #410, #440, #494, #505, #509, #520, #515, #522. Claim 7312837259.
Parent #520 at 4154bbfa5599f5e8f4680f90f9d8b40d09413e63.

## Exact arithmetic diagnostic

The 45-minute job limit in #509 and #504 is a genuine obstacle independent of the three clipped-law errors. The original 512-cell candidate is preserved in #520 and the other replay-repair branches.

An independent Python Fraction transcription of the literal directed evaluator, using the original integer exponential iteration and rational rounding grid, reproduced the four exact minimizing original-cell margins in #505. Starting with [128/256,256/256] in each of the four original count bands, bisect at a dyadic midpoint unless the identical scalar evaluator accepts the entire closed interval at the original strict threshold 9/500. No new angular, moment or rounding bound was introduced.

| Band | Original cells | Selected cells | Exact minimum selected margin |
|---|---:|---:|---|
| [128,144] | 128 | 105 | 233401866795123669/12500000000000000000 |
| [144,208] | 128 | 84 | 1828990987924762553/100000000000000000000 |
| [208,400] | 128 | 61 | 2147928047013846391/50000000000000000000 |
| [400,infinity) | 128 | 55 | 1392514336366089001/12500000000000000000 |

305 cells instead of 512: 207 fewer, about 40.4 percent. Every selected interval uses original grid endpoints; each band has strictly increasing endpoints from 128 to 256. The minimum across all selected cells exceeds 9/500. These external results are diagnostics, not proof terms.

To independently reproduce using the exact Fraction evaluator in #505 (its ledger(a,b,N,U) returns a dictionary):

```python
from fractions import Fraction as F
bands = [(128,144),(144,208),(208,400),(400,None)]
for n,u in bands:
    boxes=[]
    def visit(a,b):
        try:
            value=ledger(F(a,256),F(b,256),F(n),None if u is None else F(u))['margin']
        except (ZeroDivisionError,ValueError):
            value=F(-100)
        if value>F(9,500):
            boxes.append((a,b,value))
        else:
            assert b-a>1
            mid=(a+b)//2
            visit(a,mid)
            visit(mid,b)
    visit(128,256)
    print(len(boxes),min(v for _,_,v in boxes))
```

## Proof candidate

- BBFM7AdaptiveLiteralCover: finite integer checks that each of the original 128 elementary pivot intervals in each count band lies inside a selected interval, and every selected interval lies in [1/2,1]. No outside coverage assumption.
- The four replay-band modules use ordinary proof-producing decisions on all 305 selected cells. The scalar evaluator and threshold are byte-identical to the parent; no numeric witness is assumed in the endpoint. The decision strategy uses the standard decide_cbv attempt from #515 and original kernel fallback.
- BBFM7ActualCellMargin: apply the same actual_rates, actual_cell_reference_payment, actual_cell_low_payment and actual_cell_tail_payment to the selected containing interval. The generic signed-ledger assembly is the same arithmetic as actual_gap_from_ledger. The final actual_small_tilt_gap, hlow_margin_small_tilt, actual_small_tilt_log_concavity, and actual_shift4_small_tilt_lc statements remain unchanged. #494 and #410 remain untouched.

This is a separate resource-reduction candidate, not a verification of the 512 original acceptance bits. In particular, proving the 305 larger boxes directly is sufficient for the continuous physical domain only after the full Lean coverage, ledger and endpoint checks succeed. Keep the original 512-cell branch available for the separately requested verification. The 40.4 percent cell-count reduction is not a measured Lean speedup, and full CI may still hit the limit.

Local Lean/Lake/elan/gh unavailable; direct Git DNS fails. Local mandatory checker and axiom audit could not run. Require exact-head Research verification and audit before crediting any new source theorem. Do not merge or close #314 on the basis of this diagnostic.
