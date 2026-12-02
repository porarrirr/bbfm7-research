# Tilt-independent source replay for the central band (BBFM7, issue #178)

Base: exact audited #367 head 0dfa7fcbfb1597a0c2a3fc692af1e21d9163e287. Main inspected at
076a1cd75734ec8b7b2f9411fd373035d2ce6d27. The reused
BBFM7LazyExactPacked module is byte-for-byte from verified #294 head
a46e89add001eeacffbcde9d34d0db3e56dfb054 (run 46568586167).

## Obstruction and new method

The central band is not unconditional until its literal fullReplay
Boolean is proved. Current #486 advances tilted recurrences by tilt;
#470 uses common-scale tilting; #477 reduces the prefix set but is not a
closed replay. Here each prefix is computed UNWEIGHTED once, independently
of tilt. For a natural x put e=max(0,bitlength(x)-64), l=floor(x/2^e),
u=ceil(x/2^e). Thus l*2^e <= x <= u*2^e.

For exact coefficient c_j and tilt n/4096, combine the boxes for c_j and
n^j, adding 12*(D-j) to their exponents. With E their maximum, round
each product down/up after shifting by E-e_j. This encloses the exact
homogeneous integer weight w_j=c_j*n^j*4096^(D-j) between
2^E L_j and 2^E U_j. The coefficient generator is the protected
packedPrefix, using #294's proven cached recurrence for evaluation;
no external polynomial digits are part of the Lean acceptance condition.
The same cached unweighted boxes are shared by every tilt of a prefix.

Let T=sum w_j, T_L=sum L_j, T_U=sum U_j and t=B*(R2-(j-xi)^2).
Check
  t*(if t>=0 then T_U else T_L) <= S*(2 L_j-U_(j-1)-U_(j+1)).
The sign is essential: replacing T_L with T_U in the negative branch
would be unsound. Multiply by 2^E and use the directed inequalities to
recover t*T <= S*(2 w_j-w_(j-1)-w_(j+1)). Outside [0,D] all bounds
are exactly zero. Both exterior indices -1,D+1 are checked. This
recovers the original referenceCheck, not a weakened surrogate.

There are 256*33=8448 unweighted prefix polynomials instead of
6469*33=213477 tilted prefix instances (not a claimed runtime ratio).
The Lean candidate uses a memoized packed word and direct digit
extraction; the independent diagnostic below uses exact shift arrays.
Power boxes and aligned boxes still require per-tilt work; arbitrary
radix division and kernel reduction dominate. The pilot is the last
prefix of M=256 for its complete tilt list. In the repaired branch its
closed Boolean computation is not asserted: kernel reduction exceeded
the configured memory budget before producing a checked bit. The Lean
endpoint for that pilot is therefore conditional on the corresponding
cell-local prefixBlock bit. This is a scope reduction of the original
uncompiled pilot candidate, not a kernel shortcut.

## Independent exact-integer diagnostic

Executed on the actual row256 witness data at the base above: 31 tilts,
33 prefixes, degree 4608; 1023 guards, 4,717,053 individual signed
comparisons, 0 failures (9.365 s in JS BigInt, not Lean kernel runtime).
This is not an acceptance theorem. The complete row is tested externally,
not the full 256-row domain. Reproduce with the following JS, passing the
literal row256 witness records from BBFM7CentralWitness256.lean
as ws = [{n:Number,B:BigInt,R2:BigInt,xi:Array<number>}, ...].

```js
function replay256(ws) {
  const M=256, S=1n<<60n;
  function shift(A,w) {
    let R=Array(A.length+w).fill(0n);
    for(let j=0;j<A.length;j++){R[j]+=A[j];R[j+w]+=A[j]}
    return R;
  }
  function add(A,B) {
    if(B.length>A.length) A=A.concat(Array(B.length-A.length).fill(0n));
    for(let j=0;j<B.length;j++) A[j]+=B[j];
    return A;
  }
  function mask(A,r,m) {
    let w=1;
    while(r>0) {
      A=shift(shift(A,w),w);
      if(m%2===0) return A;
      m=Math.floor(m/2);w*=2;r--;
    }
    let t=m+1;w*=2;A=shift(A,w);
    while(t%2===0){t/=2;w*=2;A=shift(A,w)}
    return A;
  }
  let layers=Array.from({length:10},()=>[1n]),rows=new Map();
  for(let m=0;m<M;m++){
    for(let r=9;r>=0;r--){
      let A=mask(layers[r],r,m);
      if((m+1)%(2**r)===0) A=add(A,layers[r+1]);
      layers[r]=A;
    }
    if(m+1>=M-32) rows.set(m+1,layers[0]);
  }
  let D=layers[0].length-1;
  function mant(x){
    let e=Math.max(0,x.toString(2).length-64),E=BigInt(e),lo=x>>E;
    return [lo,lo+((lo<<E)===x?0n:1n),e];
  }
  let powers=new Map();
  for(let w of ws){
    let p=1n,a=[];
    for(let j=0;j<=D;j++){a.push(mant(p));p*=BigInt(w.n)}
    powers.set(w.n,a);
  }
  let guards=0,comp=0,bad=0;
  for(let i=0;i<33;i++){
    let a=M-32+i,A=rows.get(a);
    for(let j=a;j<M;j++) A=mask(A,0,j);
    if(A.length!==D+1) throw Error("degree mismatch");
    let c=A.map(mant);
    for(let w of ws){
      let b=powers.get(w.n),E=0;
      for(let j=0;j<=D;j++) E=Math.max(E,c[j][2]+b[j][2]+12*(D-j));
      let L=[],U=[],tl=0n,tu=0n;
      for(let j=0;j<=D;j++){
        let e=BigInt(E-c[j][2]-b[j][2]-12*(D-j));
        let lo=(c[j][0]*b[j][0])>>e,top=c[j][1]*b[j][1];
        let hi=(top>>e)+(((top>>e)<<e)===top?0n:1n);
        L.push(lo);U.push(hi);tl+=lo;tu+=hi;
      }
      for(let j=-1;j<=D+1;j++){
        let x=BigInt(j-w.xi[i]),t=w.B*(w.R2-x*x);
        let lhs=S*(2n*(L[j]??0n)-(U[j-1]??0n)-(U[j+1]??0n));
        let rhs=t*(t>=0n?tu:tl);
        comp++;if(lhs<rhs)bad++;
      }
      guards++;
    }
  }
  return {D,guards,comp,bad};
}
```

The diagnostic tested the signed inequalities; it did not separately
count the metadata checks (positive mass, positive B, xi in range)
which the Lean checker explicitly tests. All integer operations in the
diagnostic are exact. Do not confuse this with a completed proof.

## Verification status / next step

The repaired branch was compiled locally with `lake build Swarm` and
then replayed with `python3 scripts/.check_research_isolated.py --base
origin/main`. The isolated replay script is a local memory-bounding
harness only and is intentionally untracked; it does not skip any
contribution module. Exact-head CI, axiom audit and independent review
remain mandatory before merge. The closed pilot bit is not asserted
because kernel reduction exceeded the configured memory budget. Before
claiming the pilot, replace slow direct digit extraction if necessary
with sequential power-of-two radix decoding, benchmark kernel chunks,
close each row and compose fullRetiltReplay_sound. Keep #1 and #178
open. Other outer curvature domains and finite base remain independent
obligations. No protected source or prior contribution is modified.