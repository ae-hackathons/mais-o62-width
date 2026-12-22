# A triangular minor from the marked errors

**Paper theorem.** For any odd $p=2m+1\ge3$, put
$f=\mathbf1_{3\mid p}$, $g=\mathbf1_{5\mid p}$ and $d=m-f-2g$.
Let $U=1+4m-f-g$ be the [signed construction width](../E015-signed/PROOF.md).
Then unrestricted exact real quadratic addition with one-hot targets
and no free output bias satisfies
$$
\boxed{
U-\max\left(0,\left\lfloor\frac{3d-1}{8}\right\rfloor\right)
\ \le\ H_{\min}(p)\ \le\ U .
} \tag{1}
$$
The leading term of the lower bound is $29m/8$, or $29p/16$ in terms
of the modulus. At eleven the result leaves twenty or twenty-one.
At seventeen it leaves thirty-one through thirty-three.

This is a retrospective paper audit. [H1](PREREG.json) concerns
matrix rank. H2 is the lower estimate $U-\lfloor3d/8\rfloor$.
H3 adds one when $d$ is positive and divisible by eight. Together
they give (1). There is no Lean verification.

## Inputs from the previous two proofs

Allow arbitrary real lookup tables and output vectors. Project away
any one column of nonzero sum as in [E021](../E021-growth/PROOF.md).
The remaining $n=H-1$ rows supply the nonconstant output characters
up to constants. Let $r$ be the rank of their interaction tensors,
each an outer product of the centered left and right slopes. Represent
the target interactions in any basis selected from the row tensors.
This replaces the projected readout by a recombined readout. In that
readout let $E$ denote the matrix of all nonconstant single-input
errors, with both input sides in the same matrix. Its rank is at most
$n-r$ by E021, since the change of readout annihilates all interactions.

We recall the counts from [E022](../E022-leakage/PROOF.md) to make
clear where the improvement enters. Use $[j]=\{j,-j\}$ and the
permutation $\sigma[j]=[2j]$ of nonconstant pairs.

* In the recombined readout, components of $h$ output pairs linked
  by overlapping supports cost at least $4h-1$ independent terms.
  Call equality a saving. Slopes in a saving component use only
  that component's pairs. The component labels are disjoint.
* Let $x$ count saving fixed singletons and $s$ saving nonfixed
  singletons. Doubling on the latter induces $P$ paths (including
  isolated vertices), $k$ complete swaps and $c$ longer cycles.
  Thus $s\ge P+2k+3c$. The error rows of these nonfixed singletons
  have rank at least $s-c-k$. Write $S$ for their set of pairs.
  Those rows vanish upon deleting the column blocks $S\cup\sigma S$.
* Among saving groups of two pairs, let $a$ count groups containing a
  fixed pair, $b$ complete swaps, and $t$ all others, called eligible.
  Let $v$ count saving groups of at least three pairs. There is at most
  one fixed pair and at most one swap at odd cyclic order, hence
  $x+a\le f$ and $k+b\le g$. Counting pairs and independent terms gives
  $$
  m\ge x+s+2(a+b+t)+3v,\qquad
  r\ge4m-(x+s+a+b+t+v). \tag{2}
  $$
* By the local two-pair argument of E022, each eligible component
  has an error at one or both of its doubled labels. Mark one such
  label per component. Markers are distinct by injectivity of doubling.
  None belongs to $\sigma S$. Upon deleting $S\cup\sigma S$, at
  least $t-P$ markers survive, because $|S\setminus\sigma S|=P$.
  Write $q$ for the actual number surviving.

These statements concern the recombined readout. No decomposition of
the original readout into disjoint groups is assumed.

## 1. The scalar minor

For each surviving marker $i$ choose any nonzero real entry of its
own component's error at that marker. Choose its output row and
marginal column together. They may refer to either input side or
either real coordinate. The $q$ rows are distinct because they are
from different components. The $q$ columns are distinct because
they are from different pairs. In this common index order their
submatrix $M$ has nonzero diagonal.

For a component with labels $[u],[w]$ its possible errors have
frequency pairs
$$
[u],\ [w],\ [2u],\ [2w],\ [u+w],\ [u-w].
$$
Only one of its two doubles can be a marker, its own. The last two
terms thus account for at most two off-diagonal positions per row.
The first two account for **at most one position per column over
the entire matrix**, since each label belongs to just one component.
Coincidences can only reduce this upper bound. Consequently $M$ has
at most $3q$ nonzero off-diagonal entries.

Write $D_i$ for the set of off-diagonal indices in row $i$ with
nonzero entries, and $d_i=|D_i|$. For any ordering of the indices retain
$i$ if it precedes every member of $D_i$. The principal submatrix on
the retained indices in that order is upper triangular with nonzero
diagonal. Averaging its size over all permutations gives, for $q>0$,
$$
\operatorname{rank}M\ \ge\ \sum_i\frac1{1+d_i}
\ \ge\ \frac{q^2}{\sum_i(1+d_i)}\ \ge\ q/4 \tag{3}
$$
by Cauchy–Schwarz. This is an exact finite count. For $q=0$ use
rank zero. This proves H1.

## 2. The width calculation

Project the row space of $E$ onto the chosen columns. Its kernel
contains the independent singleton rows counted above. Its image
contains the row span of $M$. Rank-nullity and (3) give
$$
n-r\ge s-c-k+q/4\ge s-c-k+(t-P)/4.
$$
Using (2),
$$
4m-n\le x+a+b+v+\tfrac34t+c+k+\tfrac14P. \tag{4}
$$
The path and cycle counts give
$c+k+P/4\le 3s/8+k/4$. Substituting and using the pair count
in (2) gives
$$
4m-n\le \tfrac38m+\tfrac58x+\tfrac14 a+\tfrac14(b+k)-\tfrac18 v
\le \tfrac{3m+5f+2g}{8}.
$$
Since $3m+5f+2g=3d+8f+8g$, integrality proves H2.

## 3. Equality forces sets of four

Assume $d$ is a positive multiple of eight and that H2 holds with
equality in width. Then the right side before rounding is integral,
so every inequality leading to (4) and the final bound must be tight.

In particular $v=0$, $a=0$, $x=f$ and $b+k=g$. Indeed the coefficient
of $a$ is strictly smaller than that of $x$. Equality in
$c+k+P/4\le3s/8+k/4$ forces $c=P=0$ and $s=2k$, since every
long cycle uses at least three vertices. The pair count in (2) is
tight. Thus the fixed and swap orbits are completely allocated
outside the eligible groups. Exactly $d=2t$ other pairs remain, all
in eligible groups. We have $q=t>0$ and $\operatorname{rank}M=q/4$.
In particular no marker belongs to a fixed pair or a swap, because
doubling is a permutation on each orbit.

Equality in (3) forces $d_i=3$ for every $i$. Every ordering selects
exactly $q/4$ indices, since none can exceed the average at equality.
Draw an arrow $i\to j$ when $j\in D_i$.

**The arrows occur in opposite pairs.** If $i\to j$ but $j$ does
not point to $i$, put these two vertices first with $i$ first.
Both are selected. Interchanging them removes $i$ from the selection
and leaves all other decisions unchanged, impossible.

**Adjacent vertices have the same other neighbors.** If a third
vertex $h$ is adjacent to $i$ and not $j$ for adjacent $i,j$, start
with $h,i,j$. Neither $i$ nor $j$ is selected. Starting with $h,j,i$
selects $j$ and leaves the status of everyone else unchanged. This
is again impossible. Therefore each vertex and its three neighbors
form a complete connected component of size four.

## 4. Why the four labels cannot occur

All $3q$ off-diagonal positions allowed by the count in Section 1
must be occupied. Each row therefore has two distinct off-diagonal
markers from $[u+w],[u-w]$. The remaining off-diagonal entry in each
row must come from one source label $[u]$ or $[w]$. Each column is
used exactly once in this last role, since at most one such use is
possible per column. There is no double counting between these roles
at equality.

Fix a complete four-vertex component of the arrow graph. In any row,
the diagonal marker is $[2u]$ or $[2w]$. The diagonal and the two
cross markers satisfy a signed additive relation, since
$(u+w)+(u-w)=2u$ and $(u+w)-(u-w)=2w$. Thus the three labels left
after omitting the source column of that row admit signed representatives
summing to zero modulo $p$. As rows run over the four vertices the
omitted columns run over all four, each once. **Every triple of the
four labels admits such a relation.**

Take any two of these distinct pairs $[A],[B]$. Each of the other two
must be one of $[A+B],[A-B]$ by the triple relations. Being distinct,
they must be exactly those two. Apply the same reasoning starting
from $[A+B],[A-B]$. The two labels left must be $[2A],[2B]$.
Hence $\{[A],[B]\}$ is invariant under doubling. It consists of fixed
points or a swap, both excluded for these markers. This contradiction
proves H3, including composite moduli. It uses no division by a
potential nonunit.

## 5. Controls

The matrix of all ones of size four has three off-diagonal entries
per row and rank one. Every ordering selects exactly one index.
Disjoint diagonal copies give equality at any positive size divisible
by four. This checks that Section 3 alone cannot improve the quarter
bound without using the structure of the labels.

The [E022 lower bound](../E022-leakage/PROOF.md) is $U-\lfloor2d/5\rfloor$.
Since $d\ge0$ and $3/8\le2/5$, H2 implies it, and thereby also the
earlier [E021 bound](../E021-growth/PROOF.md) including its extra case.
For $d=0$ both endpoints coincide and H3 does not apply. For positive
$d$ the strict improvement over H2 occurs exactly when $8\mid d$.

| Modulus | $d$ | E022 | H2 | With H3 | Construction |
|---:|---:|---:|---:|---:|---:|
| 3 | 0 | 4 | 4 | 4 | 4 |
| 5 | 0 | 8 | 8 | 8 | 8 |
| 7 | 3 | 12 | 12 | 12 | 13 |
| 9 | 3 | 15 | 15 | 15 | 16 |
| 11 | 5 | 19 | 20 | 20 | 21 |
| 13 | 6 | 23 | 23 | 23 | 25 |
| 15 | 4 | 26 | 26 | 26 | 27 |
| 17 | 8 | 30 | 30 | 31 | 33 |
| 25 | 10 | 44 | 45 | 45 | 48 |
| 31 | 15 | 55 | 56 | 56 | 61 |
| 33 | 15 | 58 | 59 | 59 | 64 |
| 51 | 24 | 91 | 91 | 92 | 100 |
| 85 | 40 | 152 | 153 | 154 | 168 |
| 135 | 64 | 242 | 243 | 244 | 267 |

The first eleven cases are the comparison set from the design.
The final three cases test the additional unit with a fixed point,
a swap and both exceptions respectively, as requested in
[design review](../../reviews/V050.jsonl). In particular at order
$135$ the exceptional orbits use three of the sixty-seven pairs and
$d=64$. This proof does not construct circuits attaining a new
lower endpoint, or infer that the actual readout has the supports
used after recombination.
