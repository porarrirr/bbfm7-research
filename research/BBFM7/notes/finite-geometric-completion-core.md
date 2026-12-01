# Finite geometric completion core (independent verification branch)

Refs #1, #446, #458, #463, #464. Claim 7306614304.
Pinned main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
This branch contains byte-identical copies of the three new generic modules
from agent/bbfm7-terminal-residue-mixture-1201. It deliberately has no
dependency on #463, whose exact-head Research run 46617962959 failed due
to deprecated if_pos/if_neg in BBFM7PositiveCarryResidue.lean:38,48.
The source-specific integration and scalar replay are separately stacked
on #463. Integrate the core only once.

Mathematical result: a finite geometric law with parameter p in [0,1)
can be completed at ANY cutoff K by two atoms at the capped count K,
with real scores K and K+(1+p)/(1-p), weights p^K/(1+p) and
p^(K+1)/(1+p). Ordinary points j<K have mass (1-p)p^j. The completed
law has mass one, mean p/(1-p), variance p/(1-p)^2 exactly, proved
algebraically by the one-step mixture of zero and a shift of the K-law.
There is no passage to a limit. In a weighted finite law supported at
terminal count <K both extra atoms vanish. The same fixed normalizer
prod(1-p_j) cancels in both numerator and denominator.

The exact binary mixture covariance identity yields negative association
of any antitone terminal-count function G and increasing score payoff F.
Induct on finite completion depth and then on the number of coordinates.
The remaining residue reweighting is an antitone function of the number
of forced carries; Abel summation converts all cumulative class
quadratic moment bounds into a bound for the actual finite weighted law.
Theorems raw_square_moments and raw_positive_moments transport the
signed adverse square and first moment without an assumed infinite
comparator or limit. The terminal continuation is preserved.

Independent exact Fraction diagnostics (full reproducer in the stacked
branch note finite-geometric-terminal-mixture.md):
1050 supported completion identities, 224 exact finite-law
comparisons and 6480 original lag-path evaluations, all passed.
The cumulative-class scalar extension of #463's 55 cells passes
55/55, with minimum 251674661418719387/5000000000000000000,
equal to the previous minimum, not a coverage extension.
This branch does not assert source LC or closed cell acceptance.

The local environment has no lean/lake/gh; direct Git DNS failed.
Mandatory check_research.py --base origin/main and axiom audit not run.
These declarations are proof candidates, not kernel-verified results.
Request exact-head Research verification. Keep #446 and #1 open.
