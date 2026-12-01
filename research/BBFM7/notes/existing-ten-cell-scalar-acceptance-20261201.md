# Existing ten-cell scalar acceptance (2026-12-01)

Refs #228, #442, #507, #508, #511, #512, #516, #519, #524, #525.
Claim 7312913144. Independent main-based proof module, not an alternate
cell partition. Avoids restarting #516 CI and duplicating #524/#519.

The exact existing physical endpoints are [0,4,9,19,41,56,66,75,83,90,96]/288,
and D=[284,393,396,344,408,406,381,367,360,358]/1000.
For each [l,u], use n=down(max(49,2048*l)), vl and vu exactly as #507,
jc=up(sum Jhi+10^-12), qc=up(sum Qhi+2*10^-12) with #524's Qhi=2*C4row.
Here down/up round to 10^6, as in #507. Root lower ratio is rlo(1).
The rate d is down(((191/192)*rlo(1)+(11/3)*(1-2/2048)*rlo(4))/vu),
identical to #516's two-layer rate. dh=down((9/10)*(rlo(1)-2/n)/vu).
The scalar coefficients are directed q>=qc/(vl^2*n),
c2>=S*D^2/(2*vl), c4>=S*D*jc/(6*nr*vl^2),
c6>=S*jc^2/(72*n*vl^3), S=32/31, nr^2<=n.
v0=down(vl*n), s0=down(sqrt_lower(v0)/4).

Use pi<4 rather than pi<=22/7, and exp(-x)<=(1+x/16)^(-16) rather than
the original degree-six reciprocal Taylor. These are elementary analytic
bounds on exactly the same #479 closedEven and closedTail expressions.
x0,xh are rounded downward to hundredths; e0,eh are directed upper
reciprocals. The positive reserve is weaker than the old ~0.20, but
suffices without a new mesh, tighter moment estimates or external acceptance.

Exact independent Python Fraction computation performed on all ten cells.
Margins after the #479 high payment 1/50000, floored to grid 10^6:
435674,179115,139836,73856,73314,85715,75871,69208,73701,89489.
All >3/50. Minimum >0.069208. No numerical assertion is imported as a
Lean premise: every rational guard, including exp power checks and final
margin, has its own ordinary kernel decision in an independent cell module.
The real scalar theorem cell_margin proves the actual closed-form
inequality with 3/50 slack, once literal V>=v0 is supplied. cell_cutoff,
normalized_coefficients and high_arc_rate are candidate real analytic
transport from the already identified source budget inequalities.

Verification boundary: local Lean/Lake/elan/gh absent, GitHub DNS failed;
mandatory check_research.py and leanchecker could not run locally.
All new Lean declarations are uncompiled candidates until exact-head
Research. Source transport table identities (actual #524 aggregate
inequalities, #516 dV<=R2, literal n and D) and signed phase monotonicity
adapter remain to be connected to #512 and #519. No final numB LC claim.
