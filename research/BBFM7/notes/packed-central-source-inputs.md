# Exact source inputs for the central quadratic-envelope certificate

Root #1, task #178; extends the verified #184 signed integer checker
(head 5ab723e, Research run 46472224009). Base main 076a1cd.
Claim 7296788581.

## New source-level argument

The remaining central certificate cannot simply assume that a coefficient
array supplied to #184 is the true coarse prefix. For a bottom row a and
d further jumps, use the protected identity

    prefixNumerator(a+d,a) = numB(2a) * product_(i=a..a+d-1) jump(i).

Define E(a,0,b)=packedEven(a,b) and
E(a,d+1,b)=packedJump(a+d,b)*E(a,d,b). The existing protected
prefixNumerator_top_step, numB_eval_packed and jump_eval_packed prove
E(a,d,b)=prefixNumerator(a+d,a)(b), exactly in integer arithmetic.

The literal source blocks are nonnegative. A prefix is the sum of the
first a+1 of them, so each prefix coefficient lies between zero and the
corresponding full source coefficient. In particular its support lies in
[0,D], D=2*center(2(a+d)), with no separate degree assumption.

Choose the radix b=E(a,d,1)+1, i.e. one more than the actual total mass.
Then every coefficient is <b. The existing carry-free digit extraction
theorem gives for *every* natural k, also outside the support,

    coefficient(prefixNumerator(a+d,a),k)
      = floor(E(a,d,b)/b^k) mod b.

This eliminates any untrusted coefficient-array premise in #184. For
rational tilt n/q with q>0 the generated integer weights are
c_k n^k q^(D-k), zero outside [0,D]. Their normalization is exactly the
literal tilted coefficient law because the common q^D cancels. The
signed checker now accepts only scalar envelope data and source
parameters; its soundness yields the actual all-integer quadratic
envelope, including exterior neighbors. All 33 cutoffs in #162 are
covered by a=M-d, 0<=d<=32, M>=256.

## Evidence and boundary

New module Swarm/Contributions/BBFM7PackedCentralSource.lean:
- packedCoeff_eq: exact executable digits of the protected prefix, no
  certificate-array or support hypothesis.
- prefixCheck_sound: signed quadratic envelope for those exact weights.
- literal_normalized: exact equality with the real tilted source law.
- coarse_coeff_eq: specializes the source identification to the literal
  coarse prefixes.

This is distinct from #182's fixed-point arithmetic, #193/#195's
interval chain, and #179's original-row finite LC bridge. The new
checker is an exact fallback, not a claim that it is efficient enough
to replay billions of comparisons. In particular packedEven is
recursive and repeated large packed evaluations and powers are costly.
A memoized source row evaluation and chunked replay are still needed
for practical kernel checking of the full #162 certificate. The
Boolean equality for all accepted envelope/tilt chains remains open;
the checker is not evidence that any such equality holds.

Local lean/lake/gh absent; direct git ls-remote failed DNS. Board CLI
and pinned check_research.py could not run; equivalent connector
claim, branch, commit and draft PR used. No existing/protected source
changes, additional axioms or proof placeholders. The new Lean code
is an unverified candidate until the current-head Research CI and
kernel replay succeed. Keep #178 and root #1 open.
