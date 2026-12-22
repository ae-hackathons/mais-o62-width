# A third of the marked errors are independent

**Paper theorem.** Let $G$ be any finite abelian group of odd order
$N=2m+1$. Write $f,g,h$ for the numbers of subgroups of orders
$3,5,7$, respectively, in the character group $\widehat G$. Set
$$
d=m-f-2g,\qquad U=1+4m-f-g .
$$
The least number $H$ of real quadratic neurons satisfying
$$
\sum_j V_j\big(u_j(a)+v_j(b)\big)^2=e_{a+b}\quad(a,b\in G)
$$
with arbitrary whole-input lookup tables and no free output bias obeys
$$
\boxed{U-\lfloor d/3\rfloor\ \le H\le\ U-h.} \tag{1}
$$
In particular, for $G=\mathbb F_7^r$,
$$
\boxed{H=1+11(7^r-1)/6.}
$$
For cyclic odd $p$, $f,g,h$ are just indicators of divisibility by
$3,5,7$. The lower bound has leading term $11p/6$. At $p=23$ it
raises the [E023 bound](../E023-minor/PROOF.md) from 41 to 42.

This is an audit of a proposed argument. The lower estimate uses the
[directed Brooks theorem](https://arxiv.org/pdf/2109.01600#page=2)
and the lab's earlier paper lemmas. The upper estimate uses
[Owen's width-twelve example](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666),
checked separately in [E027](../E027-certificate/PROOF.md).
[MAIS issue 94](https://github.com/Math-for-AI-Safety/MAIS/issues/94)
also describes sharing a constant across coprime cyclic divisors.
There is no Lean proof here of the new bound.

## 1. The reduction for an odd abelian group

Use additive labels in $\widehat G$ and write $[u]=\{u,-u\}$ for
a nontrivial pair. Doubling induces a permutation $\sigma$ of the
pairs. A fixed pair satisfies $3u=0$, so there are $f$ fixed pairs.
A nonfixed pair returning after two doublings has $4u=-u$ and
order five. Each subgroup of order five gives one swap, so there
are $g$ swaps. In particular $d\ge0$.

Here is the precise input we use from [E021](../E021-growth/PROOF.md)
and [E022](../E022-leakage/PROOF.md), including the group extension.

* Character orthogonality follows by writing $G$ as a product of cyclic
  groups and summing geometric series in each factor. The constant
  and the two real components per pair give a real basis. Discard
  any one readout column of nonzero sum by subtracting its normalized
  multiple of the total output. Such a column exists since the target
  sums to one. This leaves $n=H-1$ squared sums and all nonconstant
  characters of the sum up to additive constants.
* The product part after centering both tables gives coordinatewise
  complex multiplication on $\mathbb C^m$ over the reals. The
  nonconstant terms involving only one input have zero readout.
  Write $P$ for the matrix of the $n$ interaction tensors of centered
  slopes, $\rho$ for its rank and $L,R$ for the two marginal matrices
  of the squares, including offsets. Re-express the interaction
  readout $C$ in a basis chosen from the rows of $P$, writing $C'$
  with zeros outside the basis. Both readouts include the same
  factor of two for the cross term. Then
  $$
  (C'-C)P=0,\qquad E=C'[L\ R]=(C'-C)[L\ R],\qquad
  \operatorname{rank} E\le n-\rho . \tag{2}
  $$
  This bound pays for the errors of the changed readout.
* Connect output pairs with overlapping supports in $C'$. The
  [component lemma in E021, Section 2](../E021-growth/PROOF.md)
  needs only the diagonal multiplication tensor, conjugate support
  symmetry and independence of the selected rows. They hold here.
  A component with $\ell$ pairs costs at least $4\ell-1$ independent
  terms. Call a component **saving** at equality. Its slopes use only
  its own pairs. Its supports satisfy the tight rank and coordinate
  inclusions of that lemma. We make no decomposition assumption about
  the original readout.
* A saving nonfixed singleton has a nonzero marginal error block at
  its double. Its three left directions are distinct since annihilating
  two would leave one product for a rank-two slice. Their squared
  coefficients span two real columns, while its rank-two readout
  has kernel dimension one. Its error uses only its own pair and
  its double.
* A saving two-pair component with no fixed pair that is not a full
  swap is **eligible**. It has a nonzero error block at one or both
  doubles by the [local test of E022](../E022-leakage/PROOF.md).
  To check the transfer, choose labels $u,w$ so $[2w]$ is outside
  the component. The signed interaction and tight-support hypotheses
  in [E021, Section 4](../E021-growth/PROOF.md) are unchanged.
  At $2w$ there is no offset. The only repeated label giving $2w$
  is $w$ by injectivity of doubling. Two distinct contributing labels
  from $\{\pm u,\pm w\}$ must be $-w$ and one of $\pm u$, since
  opposite labels sum to zero and using $w$ would repeat it. Thus
  even when $3w=\pm u$ the marginal has exactly the allowed form.
  The zero-set and division arguments there are over the coefficient
  field, using only those products. The pure-side cases use the
  doubled marginal within a pure support and require only that its
  label be nonfixed. These checks exhaust the use of label arithmetic
  in the local test. No generator of the whole group is required.

Let $x,s$ count saving fixed and nonfixed singletons. On the set $S$
of the $s$ nonfixed ones, retain the doubling edges staying in $S$.
Let $P_0$ count paths (including isolated vertices), $k$ swaps and
$c$ longer cycles. Thus $s\ge P_0+2k+3c$. Deleting one vertex per
cycle and ordering the remainder topologically yields a triangular
minor of size $s-k-c$ using one nonzero doubled entry per retained
singleton. Indeed the only other possible column in each such row
comes from its predecessor. All these rows vanish off $S\cup\sigma S$.

Let $a,b,t$ count saving two-pair components containing a fixed pair,
forming a full swap, or eligible, respectively. Let $v$ count saving
components of size at least three. Disjointness gives
$$
x+a\le f,\quad k+b\le g,\quad
m\ge x+s+2(a+b+t)+3v,\qquad
\rho\ge4m-x-s-a-b-t-v . \tag{3}
$$
A component containing two fixed pairs still uses at least one of
the $f$ available fixed pairs. This accounts for groups with more
than one such pair.

## 2. A triangular minor from three colors

Mark one nonzero doubled block per eligible component. The markers
are distinct, and none belongs to $\sigma S$. Delete column blocks
$S\cup\sigma S$. Since $|S\setminus\sigma S|=P_0$, at least
$q\ge t-P_0$ markers survive, where $q$ denotes their actual number.
For each survivor choose one nonzero real entry there from that
component. Take its row and column as in [E023](../E023-minor/PROOF.md).
The resulting $q$ by $q$ scalar matrix $M$ has nonzero diagonal.

Form the loopless digraph with arc $i\to j$ if $i\ne j$ and
$M_{ij}\ne0$. The component at row $i$ with labels $[u],[w]$ can use
only the pairs
$$
[u], [w], [2u], [2w], [u+w], [u-w].
$$
Of the two doubles only its own marker can be a selected column.
The last two pairs can account for at most two arcs per row. The
first two, called source labels, can account for at most one arc
**per column**, since components have disjoint labels. Thus every
induced subgraph on $z$ vertices contains at most $3z$ arcs. A row
can have more than three outgoing arcs.

**There is no bidirected clique of size four.** Such a set would
attain all twelve available arcs internally. Within these four rows,
each must use two distinct cross labels off the diagonal and each
column must occur once as a source label off the diagonal. These
roles cannot overlap at equality. As each row has three off-diagonal
entries, exactly one is its source. The diagonal and the two cross
labels have signed representatives summing to zero, since $2u$ and
$2w$ are the sum and difference of $u+w,u-w$. Omitting the source
in each row shows that **every triple** of the four markers admits
a signed zero sum.

Take any two of the four pairs $[A],[B]$. The other two must then
be $[A+B],[A-B]$ in some order. Applying the same argument to those
two shows that $\{[A],[B]\}=\{[2A],[2B]\}$. This holds for **every**
choice of two. Intersecting two such invariant pairs of vertices
that share only $[A]$ shows that $[A]$ is fixed. But no marker can
be fixed, since each is the double of a nonfixed pair and doubling
is a permutation. This argument allows individual markers in swaps
and uses no assumption of equality for the overall width.

**Three acyclic colors suffice.** Suppose a smallest induced
subgraph needing more colors exists. It is weakly connected, since
different components could be colored separately. Every vertex
has at least three out-neighbors and at least three in-neighbors.
Otherwise remove it, color the smaller graph and use a color missing
from the smaller of its two neighborhoods. No monochromatic directed
cycle through the new vertex is then possible. The induced arc bound
forces every in-degree and out-degree to equal three. By the directed
Brooks theorem ([Aboulker and Aubian, Theorem 1.2](https://arxiv.org/pdf/2109.01600#page=2)),
a connected digraph of maximum in- and out-degree three requiring
four acyclic colors must be the bidirected complete graph on four
vertices. This contradicts the label argument.

The largest color class has at least $\lceil q/3\rceil$ vertices.
In topological order its principal submatrix is upper triangular
with nonzero diagonal. Hence
$$
\operatorname{rank} M\ge \lceil q/3\rceil .
$$
For $q=0$ the claim holds directly. As a control the four-by-four
all-ones matrix satisfies the arc count but has rank one. The
forbidden clique argument supplies an essential additional hypothesis.

## 3. Returning to the original width

Project the row space of $E$ onto the $q$ chosen columns. The kernel
contains the independent $s-k-c$ singleton rows. The image contains
the row space of $M$. Thus (2) gives
$$
n-\rho\ge s-k-c+(t-P_0)/3.
$$
Using (3) and $c+P_0/3\le(s-2k)/3$ yields
$$
\begin{aligned}
4m-n
&\le x+a+b+v+2t/3+k+c+P_0/3\\
&\le x+a+b+v+2t/3+s/3+k/3\\
&\le (m+2x+a+b+k)/3\\
&\le (m+2f+g)/3=f+g+d/3.
\end{aligned}
$$
Integer rounding proves the lower endpoint in (1). In particular
$(m+2f+g)/3\le(m+f)/2$ since $d\ge0$, implying the earlier cyclic
bound N03.C8. For $d>0$ one has $\lfloor d/3\rfloor\le
\lfloor(3d-1)/8\rfloor$ by writing $d=3j+i$, $0\le i<3$.
The zero case agrees with the earlier clipped expression.

## 4. A shared constant across prime-order character subgroups

For $\ell\in\{3,5,7\}$ take one generator $\chi$ of each order-$\ell$
subgroup of the dual. There is a surjective homomorphism
$\pi:G\to\mathbb Z/\ell$ with $\chi(a)=\exp(2\pi i\pi(a)/\ell)$.
Apply the scalar circuit to $\pi(a),\pi(b)$. Its one-hot output
supplies every character in the subgroup evaluated at $a+b$ by
linear readout. The nonzero labels of different prime-order
subgroups are disjoint, even for subgroups of the same order, since
a common nonzero label would generate both.

Each scalar construction has one paid square identically one.

* At order three the [fixed-pair construction](../E006-cycles/PROOF.md)
  uses three more rows for one pair.
* At order five the [scalar construction](../E002-eight/PROOF.md)
  uses seven more for two pairs.
* At order seven the [audited certificate](../E027-certificate/PROOF.md)
  uses eleven more for three pairs. Its fourth explicit row has
  preactivation $\pm1$. Replacing this by $1$ preserves the square.

For every remaining pair write $\chi=C+iS$. Use the four squares
with preactivations $C(a)+C(b), S(a)-S(b), S(a)+C(b), C(a)+S(b)$.
The first two squares sum to $2+2C(a+b)$ and the other two to
$2+2S(a+b)$. One universal row $1^2$ supplies all constant terms by
adding their readout vectors. Fourier inversion for output $z$ is
$$
N^{-1}\left(1+2\sum_{[\chi]}\Re\big(\overline{\chi(z)}\chi(a+b)\big)\right).
$$
Everything after squaring is real-linear in those rows. The width is
$$
1+3f+7g+11h+4(m-f-2g-3h)=U-h.
$$
No assumption about disjoint input coordinates is used. The counts
also give $d\ge3h$. For the trivial group the target is the constant
one, requiring and admitting exactly one square.

In $\mathbb F_7^r$ all nonzero dual elements have order seven.
There are $h=(7^r-1)/6$ lines, $m=3h$ and $f=g=0$. Hence $d=3h$
and the bounds coincide at $1+11h$. In dimension one this is twelve
as checked separately by [E016](../E016-deficit/PROOF.md) and E027.
In dimension two the eight scalar copies share one row, giving
$8\cdot12-7=89$. In dimension three there are 57 copies, giving 628.

## 5. Numerical consequences of the formulas

The E023 column is its cyclic lower bound. Both rightmost columns
are from (1). A gap is a limit of these arguments.

| Group | $(f,g,h)$ | $d$ | E023 | Lower | Upper |
|---|---|---:|---:|---:|---:|
| Cyclic 3 | (1,0,0) | 0 | 4 | 4 | 4 |
| Cyclic 5 | (0,1,0) | 0 | 8 | 8 | 8 |
| Cyclic 7 | (0,0,1) | 3 | 12 | 12 | 12 |
| Cyclic 9 | (1,0,0) | 3 | 15 | 15 | 16 |
| Plane over 3 | (4,0,0) | 0 | — | 13 | 13 |
| Cyclic 15 | (1,1,0) | 4 | 26 | 26 | 27 |
| Cyclic 23 | (0,0,0) | 11 | 41 | 42 | 45 |
| Cyclic 25 | (0,1,0) | 10 | 45 | 45 | 48 |
| Plane over 5 | (0,6,0) | 0 | — | 43 | 43 |
| Cyclic 49 | (0,0,1) | 24 | 89 | 89 | 96 |
| Plane over 7 | (0,0,8) | 24 | — | 89 | 89 |
| Cyclic 343 | (0,0,1) | 171 | 621 | 628 | 684 |
| Three dimensions over 7 | (0,0,57) | 171 | — | 628 | 628 |

The plane over three has four fixed pairs and no eligible markers.
The plane over five has multiple swaps and agrees with the
[independent decomposition argument in E024](../E024-vectors/PROOF.md).
At order 49 the intervals overlap. These bounds alone do not separate
the two group laws or classify the neurons in an optimal adder.
