# Literal source Fourier phase and modulus payment

Root #1, task #256, #160 sections 1–3, #180, #208, #211, #217/#219, #231.
Stacked on #180's inspected and CI-successful head
8175ea5d40258c4d2b2cabbd59107e4a5aa71bf8. Claim 7296901140.
No earlier-row LC/PC, numerical certificate or independence assumption.

For t=z exp(i theta), 0<=z<1, w>0, 1+t^w has real part at least
1-z^w>0. Its argument is therefore exactly
atan(z^w sin(w theta)/(1+z^w cos(w theta)), without a branch ambiguity.
Let g_w be this argument and A_w=|1+t^w|. The exact local factor
with retained index j has modulus A_w^(2j) A_(2w)^(m-j) and
phase 2j g_w+(m-j)g_(2w). Write p_w=z^w/(1+z^w),
alpha_w=p_w w theta-g_w, b_w=2g_w-g_(2w).
Subtracting the reference 2m p_w w theta gives
-2m alpha_w-(m-j)b_w. The phase is a real accumulated phase, not
a principal argument of the whole product.

Induction on the literal dyadic path tree now proves that the real
part of the rotated polynomial evaluation is exactly the finite cosine
payoff using those individual path norms. The positive core restricts
the root j>=1, deletes two factors (1+t), and subtracts exactly
2g_1 from the phase; this is implemented directly on the literal
rootCore polynomial, not on a potentially signed quotient.
The actual accumulated reference phase is the recursive sum over
floor capacities, independent of the path. The deficit-form recursive
payoff consequently uses precisely the signed alpha and b fields of
the interval certificate.

Monotonicity and linearity of finite positive payoffs applied to
cos(x)>=1-x^2/2 prove the exact bound on the actual rotated source
and core evaluation. No representation or cosine-square inequality
for the source is a hypothesis. The constant-one payoff is the
modulus mass, and multiplying its root-deleted version by A_1^2
gives precisely the #180 complex-modulus baseline times its literal
root-cut completion mass with ratio A_(2w)/A_w^2. This is the law
used by the adaptive conditional moment bounds, not the real tilt
or the norm of the polynomial sum. The square payoff retains all
signed phase correlations.

New Lean module BBFM7LiteralPhaseEvaluation.lean:
angle_arctan, local_phase_deficit, rotated_paths, rotated_core,
core_cosine_square, source_cosine_square, deficitPay_eq,
coreDeficitPay_eq, literal_core_deficit_cosine,
literal_core_deficit_lower, core_modulus_mass.

Remaining: pinned CI (local Lean/Lake/gh missing, git DNS fails),
connecting the recursive signed square to the interval upper moment
replay including omitted levels, normalizing the lower bound by the
positive real polynomial evaluation, amplitude bounds and all-cell
replay. The root-core identity and uniqueness from #180 identify the
literal polynomial with the positive quotient. The actual large-row
Turan margin and terminal target are not claimed. No protected/main
file changed. Board claim and branch via GitHub connector instead of
local board CLI; mandatory local check could not run.
