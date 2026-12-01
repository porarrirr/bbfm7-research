# Moderate saddle, depth and strict arc seam (2026-12-02 JST)

Refs #1, #446, #454, #397, #410, #541, #542, #556, #559. Claim 7317240970.

## Scope and evidence

Audited #556 at 59d9e63155c85d47106ed159d9c4d67d2596a94b is the parent.
#397 exact head 0d17defb1037d4aca03aaf7e4669557600ec50cc and #410
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 passed Research verification.
The new module needs the exact #397 OuterEndpoints blob
bacd5e17e21cd5236ce34b6d6ddf999c7a1e7f91 and the identical #541/#559
SingleGeometricLedger blob af4c020789fe0a3ccf3b47fb27fa99e93c6ab3b7.
They are added unchanged to this independent branch; do not duplicate them
when integrating the respective branches.

#559 exact-head run 46680119616 failed in ModerateTailPayment and
SingleGeometricTransport; #542 run 46660876640 failed in ModeratePolarFactors.
#556 run 46678373492 succeeded; #397 run 46584073955 succeeded.
Other live claims cover momentAt/momentBudget and directed integral enclosures.
This branch does not rework their mathematics or change the mesh.

## New mathematical results

The exact formula of OuterEndpoints.mean is the actual bit-list refMean
at depth d=Nat.log 2 m+1: levelRow i m=m/2^i, levelTilt i z=z^(2^i),
and probability and p are definitionally the same. Thus the orientation
moderateShift m z = (k:Real) in integer_partition is exactly the analytic
saddle equation k=refMean d m z-4/(1-z). On each supported actual lag
path the centered bit mean is 4/(1-z)-meanLoss d z l.
Depth exhausts m and is at least nine whenever m>=2048.

A quantitative result stronger than the prior continuity coverage:
for 1/3<=x<=y<=8/9 and m>=2048,
  moderateShift(m,y)-moderateShift(m,x) >= 700*(y-x).
Indeed mean_gap gives (m/2)*(y-x); the difference of shift costs is
4*(y-x)/((1-x)*(1-y)) <= 324*(y-x), since both denominators >=1/9.
Consequently the saddle is strictly monotone and unique on this interval.
The root contribution alone also gives mean>=m/2, while the shift is
in [6,36], so an integer saddle index is >=988 on this domain.

The original 115 tilt cells have exact integer constraints
  144*a+5*u <= 21632,
  1152*a+15*u <= 70656,
where a,u are the integer Cell fields. These are 2944 and 3072 tighter
than the two corresponding non-strict guards. With A=a/256 and
hi=1/3+5*u/(9*4096), they imply
  A+23/288 <= 1-hi,
  4*A+1/24 <= (3/2)*(1-hi).
For each actual z between the endpoints, 1-z<=2/3 and 1-hi<=1-z,
so 4*A <= (23/16)*(1-z). Thus 0<=4*theta/(1-z)<=23/16<pi/2 on
the entire low arc 0<=theta<=A, uniformly in every row band.
The analytic shift is bounded between the lower and upper cell shifts.
This proves the strict cutoff with the actual z, including the closed
boundary cells, not merely at samples or with a fictitious law.

Standalone Lean 4.36.0 batch 70267fea-d969-497f-ba04-2dc85b9556a4
verified the weaker exact 115-cell guards. Batch
4c02aca3-502e-4fa0-a5f7-bf055b068c50 verified the stronger guards
and abstract depth arithmetic: all_geom has no axioms, geom_of_mem
and depth_of_exhaust use only propext/Quot.sound. The independent programs
copy the exact literal list from the ledger. These do not compile the
Mathlib real-number proof or repository imports.

The literal source curve is identified with the actual joint signed curve
at the partition depth; #410 source_lc_of_joint_integral already gives
the exact coefficient endpoint (with hk>=1) once positivity is proved.
No previous-row LC or independence premise enters.

## Remaining and verification

The full signed integral is not proved here. Moment fold/rounding
soundness, reference lower-envelope and directed Gaussian/exterior
integral soundness remain necessary, and #542's analytic phase bridge
needs successful CI. Keep #454, #446 and #1 open. This is not a
conditional final theorem masquerading as an unconditional one.

Local Lean/Lake/gh unavailable, and git ls-remote fails DNS.
The pinned repository uses Lean 4.34.0-rc2 and Mathlib; the external
queue only supports independent 4.36.0 programs. Mandatory local
python3 scripts/check_research.py --base origin/main could not run.
Connector-equivalent board claim and independent branch used.
The real-valued statements in the new module are proof candidates
until exact-head Research verification and the axiom audit succeed.
