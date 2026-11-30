# Carry-free packed integer screening

Status: computation only; no Lean certification. Related: #1, #3.

The recurrence in scripts/scan_bbfm7.py can be evaluated by packing a
nonnegative coefficient list into base B = 256^w digits. Choose w so
B > J P(1) + 2^n H(1), where J is the jump length, P the previous
numerator, and H the half-parameter numerator. This expression is the
sum of all output coefficients, so no coefficient or intermediate
convolution coefficient reaches B. Integer multiplication and addition
then implement exact polynomial multiplication and addition, without
digit carries. Packing with step 2 implements substitution X -> X^2.

Reproduction (Python 3, no extra dependencies):

```python
from math import comb
import sys

def scan(N):
    rows = [[1]]
    count = 0
    for m in range(1, N//2+1):
        n = 2*m
        jump = 2*(m & -m)
        prev, half = rows[-1], rows[m//2]
        bound = jump*sum(prev) + (1<<n)*sum(half)
        w = (bound.bit_length()+7)//8
        def pack(a, step=1):
            return int.from_bytes(b''.join(
                x.to_bytes(w,'little')+b'\0'*(w*(step-1))
                for x in a), 'little')
        binomial = [comb(n,j) for j in range(n+1)]
        a = pack(prev)*pack([1]*jump,2)
        b = pack(half,2)*pack(binomial)
        size = max(len(prev)+2*(jump-1),2*len(half)-1+n)
        data = (a+b).to_bytes(w*size,'little')
        row = [int.from_bytes(data[i:i+w],'little')
               for i in range(0,len(data),w)]
        if n <= 128:
            ref = [0]*size
            for i,x in enumerate(prev):
                for j in range(jump):
                    ref[i+2*j] += x
            for j,v in enumerate(binomial):
                for i,x in enumerate(half):
                    ref[2*i+j] += x*v
            assert row == ref, n
        assert sum(row) == bound and row == row[::-1], n
        rows.append(row)
        if n >= 6:
            for k in range(1,len(row)-1):
                if row[k-1]*row[k+1] > row[k]**2:
                    print('COUNTEREXAMPLE',n,k,row[k-1:k+2])
                    return
                count += 1
        if n%128 == 0:
            print(n,count,flush=True)
    print('DONE',N,count,flush=True)

if __name__ == '__main__':
    scan(int(sys.argv[1]))
```

Save the code as packed_scan.py and run python3 packed_scan.py 640.

Observed output from a run targeting 768 (timed out after the 640
checkpoint; no claim for 642 or later):

```
128 21368
256 100344
384 252792
512 463352
640 779640
```

The 512 run completed separately with DONE 512 463352. Direct comparison
against the nested-loop recurrence passed for every even n <= 128.
The 640 checkpoint is evidence only for the recurrence implementation,
not a kernel-checked theorem about numB. No counterexample found.

Local blockers: lean, lake and gh absent; git ls-remote failed DNS.
The repository check could not be executed locally. The board claim
was posted through the GitHub API using the board.py marker format.
No protected files or proof modules were changed.

Next: prioritize existing finite-certificate PRs #5–#8; extend the
screen with faster arbitrary precision multiplication if useful.
The unresolved mathematical target is all remaining even parameters
and all indices, not merely another finite scan.
