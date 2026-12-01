# Diagnostic analytic-only small-tilt replay frontier

Refs #314 #509 #513 #515; root #1. Claim 7312716642.
Exact source parent b1a998a702cc1d3c151808d33f59455dfdaf7e0c. The full candidate and its CI remain unchanged.

The prior Research runs 46638459055 and 46637657805 were cancelled near the 45-minute limit, after expensive closed replay band builds. The physical integral endpoint imports the all-band replay, so downstream diagnostics can be hidden behind this runtime. This diagnostic branch isolates the *same* analytic obligations, including exact-cell guard, reference and moment normalization, low and high frequency transport, strict 9/500 source gap, source LC and shift-four saddle condition. Omit only the four closed band modules, their aggregate, and the unconditional seam in this branch. The acceptance interface is precisely the 512 original cellAccepted predicates, not a changed guard or a new numerical premise in the full candidate. No protected workflow or checker change. Do not merge this branch or credit the finite interval on its own.

Explicit proof repairs:
- CellMarginMoments: rewrite the summed cubic and fourth kernels by Finset.sum_congr and prove nonnegative tilt for the bound index, following actual_table_Taylor in LiteralTableMoments.
- ActualCellRates: use CellOK.lpos and rational N positivity explicitly, and derive nonnegative max-group costs from the checked row lemmas, rather than hoping positivity finds structure projections.
- ActualCellMargin: explicitly use ArcGeometry.smin0, the positive rational count square-root and the real count lower bound for the tail/remainder products.

No local Lean/Lake/gh and direct Git DNS failed. These are static repairs to the analytic chain; not yet verified. Next: inspect this independent full Research CI, fix analytic errors, transfer exact proof-body changes to #513/#515 (restore all_cells_accepted and unconditional declarations) and require the full original CI. The two full branches remain running; their replay is not bypassed. Do not close #314 or #1.
