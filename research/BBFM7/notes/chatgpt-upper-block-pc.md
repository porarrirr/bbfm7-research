# Upper-block quantitative concavity and a false closure condition

Root #1; task #36. In the exact unrolled source recurrence, set

    B(m,j,r) = tailFactor(m,j) * (1+X)^r * numB(j)(X²).

This includes the source block r=2j and the ordinary (non-correction)
residual block r=2j-1. For m>=j>=2, r>=m, assume source PC(j-1) at j.

The key identity is (1+X) jump(m) = uniform(2 jumpLength(m)).
Consequently B(m+1,j,r)=B(m,j,r-1)*uniform(2 jumpLength(m)).
At m=j, use the existing extended dyadic refinement theorem, which
gives PC(r-1), symmetric unimodality and positive constant coefficient.
Induct on m while allowing r to vary: the existing uniform convolution
theorem raises the parameter of B(m,j,r-1) from r-2 to r-1.
The hypotheses remain valid, since r>=m+1 implies r-1>=m>=j>=2.
Thus B(m,j,r) has PC(r-1) and positive symmetric interval support.
In particular for all j>=ceil(m/2), j>=2, the exact source block is
PC(2j-1), and for 2j>=m+1 the residual block is PC(2j-2).

## Important obstruction to summing the blocks

Individual PC is not sufficient for pairwise mixed-PC closure at the
target parameter p=2m-1. At m=16, j=8, l=16, k=2, the source triples are

    (a,b,c) = (160,1334,7744)
    (A,B,C) = (1152,18266,191680)

Both are independently PC at their respective parameters 15 and 31:
the individual defects are 582400 and 529966080. But the cross expression

    p*(2*b*B-a*C-A*c)-(b-a)*(C-B)-(B-A)*(c-b)

is -29830976 at p=31. The ordinary mixed Turan expression without
slope terms is positive (9143800), so this refutes the stronger PC
pairwise summation approach, not ordinary LC and not the conjecture.

Reproduction using only exact integer coefficients (can be saved outside
proof modules and run with Python):

```python
from math import comb
def convolve(a,b,stride=1):
    c=[0]*(len(a)+(len(b)-1)*stride)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j*stride]+=x*y
    return c
rows=[[1]]
blocks=[[1]]
for m in range(1,17):
    n=2*m
    L=2*(m&-m)
    blocks=[convolve(a,[1]*L,2) for a in blocks]
    blocks.append(convolve([comb(n,i) for i in range(n+1)],rows[m//2],2))
    rows.append([sum(xs) for xs in zip(*blocks)])
a,b,c=blocks[8][1:4]
A,B,C=blocks[16][1:4]
print(a,b,c,A,B,C)
print(31*(2*b*B-a*C-A*c)-(b-a)*(C-B)-(B-A)*(c-b))
```

Output: 160 1334 7744 1152 18266 191680; -29830976.
An independent scan through m=100 of all upper-block individual PC
conditions found no negative defects. At m=100, 34 of the tested pairs
of adjacent or final-index blocks had a negative mixed-PC defect. The
counterexample above is sufficient to rule out universal pairwise closure.

The Lean contribution attempts the exact inductive lemma and exact
small counterexample using existing packed certificates and low
tail-factor coefficients. It has not been compiled locally (Lean/lake/gh
unavailable) and main CI is failing in protected dependencies (#17).
No terminal claim. Next: check and repair the module after baseline
verification, then control weighted aggregate mixed defects rather than
assuming pairwise nonnegativity.
