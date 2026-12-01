# Reflected finite replay and its remaining kernel cost

Refs #1, #166, #179, #269. Status: new Lean proof candidate, independent exact integer diagnostics; NOT a full finite certificate.

## Exact storage reduction

In #179 each RowState stores the complete coefficient array. Even if #269 checks only the lower half of the row, its masks still allocate and compute every coefficient of every layer. Store only indices 0..c, and read at a signed index k by zero outside [0,2c], or at min(k,2c-k) inside. This reconstructs the represented mantissa, not merely an enclosure for an exact coefficient.

The actual directed addition is commutative (unequal exponents are ordered the same way; equal exponents align with shift zero). Multiplication by 1+X^(2w) is therefore reflection-symmetric about c+w. Multiplication by (1+X^w)^2 uses the same two directed additions and exact doubling as #179, so it too is symmetric about c+w. Equal-center sums preserve the reflection. No associative law of rounded addition is presumed.

BBFM7CenteredReplay.lean supplies candidates addDown_swap, read_build, halfPair_rep, halfSquare_rep, halfSum_rep, nextLayers_rep, PackedRow.check_sound and finiteBridgeCheck_sound. These transport the CI-passing #179 full-array representation to the actual new operations. A non-even shift or a mismatched radius falls back to full-array operations, so the soundness candidate is not conditional on an unproved assertion that such cases never occur. The checker tests only the lower half with local exactness; the positive protected source coefficients ensure the represented radius cannot be too short. The final theorem still requires the literal Boolean equality finiteBridgeCheck = true.

## Independent exact diagnostics

The following JavaScript uses BigInt, not floating point for coefficients, mantissas or comparisons. It compares the two executable layouts under the same mask ordering, and independently tracks all integer radii and write counts through the full range. This is computation, not a Lean theorem.

```js
const S=1n<<63n,U=1n<<64n,Z=[0n,0],O=[1n,0];
function add(x,y){
  if(x[1]<y[1])[x,y]=[y,x];
  const a=x[0]+(y[0]>>BigInt(x[1]-y[1]));
  return a<U?[a,x[1]]:[a>>1n,x[1]+1];
}
function twice(x){return x[0]>=S?[x[0],x[1]+1]:[2n*x[0],x[1]]}
function readF(xs,k){return k>=0&&k<xs.length?xs[k]:Z}
function readH(xs,k){const c=xs.length-1;
  return k>=0&&k<=2*c?xs[Math.min(k,2*c-k)]:Z}
function op(xs,w,square,half){
  const read=half?readH:readF,shift=square?2*w:w;
  return Array.from({length:xs.length+(half?shift/2:shift)},(_,k)=>{
    const a=add(read(xs,k),read(xs,k-shift));
    return square?add(a,twice(read(xs,k-w))):a;
  });
}
function v2(n){let v=0;while(n%2===0){n/=2;v++}return v}
function mask(r,m,w){
  if(r===0)return Array.from({length:v2(m+1)+1},(_,j)=>[w*2**(j+1),false]);
  return [[w,true],...(m%2===0?[]:mask(r-1,Math.floor(m/2),2*w))];
}
function carry(r,m){return (m+1)%2**r===0}
function run(rows,m,half){
  let out=rows.map((x,r)=>mask(r,m,1).reduce((a,[w,s])=>op(a,w,s,half),x));
  for(let r=out.length-1;r>=0;r--){
    if(carry(r,m)){
      if(r+1===out.length||out[r].length!==out[r+1].length)throw Error("fallback");
      out[r]=out[r].map((a,k)=>add(a,out[r+1][k]));
    }
  }
  return out;
}
function good(l,a,r){
  if(!l[0]||!r[0])return true;
  if(!a[0])return false;
  const A=a[0]*a[0],B=l[0]*r[0],ea=2*a[1],eb=l[1]+r[1],e=Math.max(ea,eb);
  if(l[1]===0&&a[1]===0&&r[1]===0)return A>=B;
  const al=A>>BigInt(e-ea),den=1n<<BigInt(e-eb),bu=(B+den-1n)/den;
  return al>=bu+((bu+(1n<<38n)-1n)>>38n);
}
let layers=9,full=Array.from({length:layers},()=>[O]),half=Array.from({length:layers},()=>[O]);
let entries=0,triples=0,storageFull=0,storageHalf=0;
for(let m=1;m<=128;m++){
  full=run(full,m-1,false);half=run(half,m-1,true);
  for(let r=0;r<layers;r++){
    if(full[r].length!==2*half[r].length-1)throw Error("size");
    for(let k=0;k<full[r].length;k++){
      const a=full[r][k],b=readH(half[r],k);
      if(a[0]!==b[0]||a[1]!==b[1])throw Error("coefficient");
      entries++;
    }
  }
  if(m>=3)for(let k=1;k<half[0].length;k++){
    if(!good(readH(half[0],k-1),readH(half[0],k),readH(half[0],k+1)))throw Error("LC");
    triples++;
  }
  storageFull+=full.reduce((n,a)=>n+a.length,0);
  storageHalf+=half.reduce((n,a)=>n+a.length,0);
}
console.log({entries,triples,storageFull,storageHalf});
let a=Array(14).fill(0),ops=0,halfWrites=0n,fullWrites=0n,maxH=0,maxF=0;
for(let m=1;m<=8191;m++){
  for(let r=0;r<14;r++){
    for(const [w,s] of mask(r,m-1,1)){
      if(!s&&w%2!==0)throw Error("odd pair");
      a[r]+=s?w:w/2;ops++;
      halfWrites+=BigInt(a[r]+1);fullWrites+=BigInt(2*a[r]+1);
    }
  }
  for(let r=13;r>=0;r--){
    if(m%2**r===0){
      if(r===13||a[r]!==a[r+1])throw Error("mismatch");
      halfWrites+=BigInt(a[r]+1);fullWrites+=BigInt(2*a[r]+1);
    }
  }
  if(a.some(x=>x!==a[0]))throw Error("unequal centers");
  maxH=Math.max(maxH,a.reduce((s,c)=>s+c+1,0));
  maxF=Math.max(maxF,a.reduce((s,c)=>s+2*c+1,0));
}
console.log({ops,finalRadius:a[0],maxH,maxF,halfWrites,fullWrites});
```

Observed:
- 905472 full-array entries match the reflected half-array values through m=128; 50235 lower-half coefficient triples pass the directed comparison.
- Across every one of the 8191 integer-radius updates, all 229166 mask operations have the required radius/parity; no fallback needed in the radius simulation.
- Maximum simultaneous layer entries: 2752554 full vs 1376284 half (about 50%). This counts stored mantissas, not actual process memory.
- Total mask-plus-carry element writes (not a runtime benchmark): 24133132119 full vs 12066688827 half. Checking only the lower half does not fix these dominant writes. This explains why the full finite bridge cannot be regarded as a routine proof-by-decide once the initial checkpoint certificates pass.

## Next

Check the new source with the pinned Research CI. Prove a scalable block/checkpoint certificate with the compressed state, bound resources of ordinary kernel reduction and investigate reducing mask applications/layer recomputation (or lowering the analytic threshold) if full kernel replay remains intractable. The present work is not a new certified finite range: the acceptance equality for m=8191 is still open. It neither changes the registered statement nor relies on an external certificate as an axiom.

Local Lean/Lake/gh unavailable; direct git DNS failed. Used connector equivalents for branch, claim and commits. Mandatory local check_research.py not executed. Stacked on #179 head 153b2a98a41897c387571c58f5f90ce853105cef (Research CI success 46469935292); no protected file changes. Keep #166 and #1 open.
