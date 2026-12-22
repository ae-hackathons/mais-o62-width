# The exact cost of a graph of linear corrections

This paper audit checks the [earlier exploratory argument](../../../../../.proof-cache/perm.md)
against [E014's predictions](PREDICTIONS.md). The sketch and the
[single-cycle argument in E010](../E010-exchange/PROOF.md) predate
registration. The proof below gives the graph bound directly and checks
the boundary cases separately. It has no Lean verification.

## Theorem

Let $d\ge1$ and $L\in\mathbb R^{d\times d}$. Set the diagonal of $L$ to
zero to get $M$. Suppose every row of $M$ has at most one nonzero entry.
Draw **$i\to j$ when output $i$ requests input $u_j$** through
$M_{ij}\ne0$. A vertex can have many incoming edges. Count as $s_2$ each
pair $i\leftrightarrow j$ with no edge into the pair from outside, once.

For all $u\in\mathbb R^d$ require the identities
$$
u_i^2+(Lu)_i=q_i+\sum_{a=1}^{n} c_{ia}(x_a u+t_a/2)^2
\qquad(1\le i\le d).
$$
Here the $x_a$ are arbitrary real rows on the entire input space.
The offsets and all readout coefficients are real. The constant
function is free, with a separate coefficient $q_i$ for each output.
The minimum number of squares is
$$
\boxed{r=d+\operatorname{rank}M-s_2.} \tag{1}
$$

For the registered graph convention, first take $L$ itself to have
at most one nonzero per row. Include loops $i\to i$ when $L_{ii}\ne0$.
Write $p$ for the number of vertices of indegree zero, including
isolated vertices. Let $s_0$ count cycles of length one or two with
no incoming edge from outside, once each. Then (1) reads
$$
\boxed{r=2d-p-s_0.} \tag{2}
$$
Every present edge may have either sign. A zero weight deletes the edge.
In particular the saving $2d-r$ is zero for a single cycle of length
at least three. We prove (2) first, permitting loops throughout.

## Construction with the stated number of squares

At each source use $u_i^2$ alone. No output needs the linear form $u_i$.
For every other vertex outside the isolated short cycles, take both
$P_i^\pm=(u_i\pm1)^2$. These yield
$$
u_i^2=(P_i^++P_i^-)/2-1,\qquad u_i=(P_i^+-P_i^-)/4.
$$
Every edge outside those cycles ends at a vertex with this pair.
This includes loops with an outside predecessor and vertices shared by
several outputs. On an isolated loop with weight $\lambda_i$ take
$(u_i+\lambda_i/2)^2$ and subtract $\lambda_i^2/4$ in the readout.

On an isolated pair write the targets as
$u_1^2+\lambda_1 u_2$ and $u_2^2+\lambda_2 u_1$ after relabeling.
Use the real cube root $a=\sqrt[3]{\lambda_2\lambda_1^2}$ and put
$b=-a^2/\lambda_1$. Both are nonzero, and
$$
\lambda_1 b=-a^2,\qquad b^2=a^4/\lambda_1^2=a\lambda_2.
$$
Thus in coordinates $v_1=u_1/a$, $v_2=u_2/b$ the targets are
$a^2 A$ and $b^2 B$ with
$A=v_1^2-v_2$ and $B=v_2^2+v_1$.
For $z\in\{1,-2,1/2\}$ set $h_z=z^2/2+z/4$ and take
$Q_z=(v_1+zv_2+h_z)^2$. We have $2h_z=z^2+z/2$ and
$2zh_z=5z/2-1$ since
$$
z^3+z^2/2-5z/2+1=(z-1)(z+2)(z-1/2).
$$
Consequently
$$
Q_z-h_z^2=A+z(2v_1v_2+v_1/2+5v_2/2)+z^2 B.
$$
In the listed order the readout rows for $A,B$ on these three
constant-adjusted squares are $(-2/3,1/15,8/5)$ and
$(2/3,2/15,-4/5)$. Their products with the columns of values of
$1,z,z^2$ are $(1,0,0)$ and $(0,0,1)$ respectively.
Multiplication by $a^2$ and $b^2$ recovers the requested outputs.
No outside output requests either coordinate of this pair.

This costs two units per vertex with one saved for each source,
isolated loop and isolated pair. It proves $r\le2d-p-s_0$.

## A lower bound allowing slopes across the entire graph

Assume an identity with $n<2d-p-s_0$. Append an unused square $u_i^2$
for each source and for one selected vertex of each isolated short
cycle. Give each appended square zero readout in every output. The new
list has $N=n+p+s_0<2d$ entries. Indices count separately even for
equal rows. No independence or nonvanishing of the original rows,
offsets or readout columns is assumed.

### A minimal subspace

For a subspace $U$ let $A(U)=\{a:x_a|_U\ne0\}$. Choose a nonzero $W$
of least dimension $k$ for which $|A(W)|<2k$. The full space qualifies.
Set $A=A(W)$, $p_a=x_a|_W$, and $h_i=e_i|_W$ for coordinate rows $e_i$.
For $J\subseteq A$ let $R_J$ be the span of the $p_a$ with $a\in J$,
and $\rho_J=\dim R_J$. Every nonempty $J$ satisfies
$$
|J|\le2\rho_J-1. \tag{3}
$$
Indeed $\rho_J\ge1$. If $\rho_J=k$, apply $|A|\le2k-1$.
Otherwise the common kernel $U\subset W$ of these rows has dimension
$k-\rho_J$ strictly between zero and $k$. Minimality gives
$2(k-\rho_J)\le |A(U)|\le |A|-|J|$, as needed.
Call a nonempty set **tight** if it attains equality in (3).

### What an output can use

Write $X_J$ and $P_J$ for the matrices with rows $x_a$ and $p_a$,
respectively, in the same order and using a basis of $W$. For output
$i$ let $S_i=\{a\in A:c_{ia}\ne0\}$ be its support among surviving
rows. For $S=S_i$ let $D_i$ be the diagonal of the coefficients
$c_{ia}$ on $S$ and let $t_S$ be the column of the corresponding $t_a$.
Comparing the quadratic and linear terms gives
$$
X_S^\top D_i P_S=e_i^\top h_i,\qquad
t_S^\top D_i P_S=
\begin{cases}
\lambda_i h_j & \text{if } i\to j,\\
0 & \text{if } i\text{ has no outgoing edge}.
\end{cases} \tag{4}
$$
For the first equality, polarize the quadratic identity on a free
vector of $\mathbb R^d$ and a vector in $W$. Each product on the left
contains the factor $p_a$ in its second argument. Thus rows outside
$A$ drop out, while the first factor retains the full slope.
In the linear term the factor $2$ cancels the offset denominator.

If $S$ is empty the first equality gives $h_i=0$. Otherwise $D_i$ is
invertible on $S$. The image of $P_S$ loses at most
$|S|-\operatorname{rank}X_S$ dimensions under $X_S^\top D_i$, so
$$
1\ge\operatorname{rank}(e_i^\top h_i)
\ge\operatorname{rank}X_S+\rho_S-|S|
\ge2\rho_S-|S|\ge1.
$$
Here $\rho_S\le\operatorname{rank}X_S$ by restriction, and the last
bound uses (3). All inequalities are equalities. Hence $h_i\ne0$,
$S$ is tight, and $\operatorname{rank}X_S=\rho_S$. Taking column
and row spans of the nonzero product in (4) shows
$e_i\in\operatorname{rowspan}X_S$ and $h_i\in R_S$.

### Which vertices can be active

Call $i$ active when $h_i\ne0$, equivalently $S_i\ne\varnothing$.
Some vertex is active since $W\ne0$. A padded vertex cannot be active.
Its extra row would belong to $A$ but lie outside $S_i$ owing to its zero
readout. Its restriction $h_i$ already belongs to $R_{S_i}$. Adjoining
its index to the tight set $S_i$ would violate (3).

If $j$ is active, every predecessor $i\to j$ is active, since
$\lambda_i h_j\ne0$ in (4). Every active vertex has a predecessor
because each source was padded. Let $H$ be the nonempty active set.
The number of edges ending in $H$ is at least $|H|$. All of those edges
start in $H$, and each vertex starts at most one edge. Equality follows.
Each vertex of $H$ has exactly one predecessor and one successor there.
Following predecessors from any vertex now traces a cycle through that
vertex, since the successor map on $H$ is a permutation. No outside
vertex points to it. This excludes sinks and all cycles with an incoming
branch. An isolated loop or pair would contain a padded vertex. Thus
only isolated cycles of length at least three remain possible.

### Why the supports on a cycle coincide

Two facts connect the rank bound to the linear corrections.

**Intersections.** Suppose $B,F$ are tight and
$m=\dim(R_B\cap R_F)>0$. Apply (3) to $B\cup F$ to get
$$
|B\cap F|=|B|+|F|-|B\cup F|
\ge(2\rho_B-1)+(2\rho_F-1)-[2(\rho_B+\rho_F-m)-1]=2m-1.
$$
Thus the intersection is nonempty. Applying (3) to it gives
$|B\cap F|\le2\rho_{B\cap F}-1\le2m-1$ by inclusion of spans.
It is tight and $R_{B\cap F}=R_B\cap R_F$.

**Minimality inside one support.** For an active $j$ put $F=S_j$.
Suppose a proper nonempty tight subset $B$ of $F$ has $h_j\in R_B$.
Let $J=F\setminus B$, and let $U$ be the common kernel of $R_B$ in $W$.
Set $a=\rho_F-\rho_B$. Tightness gives $|J|=2a>0$.
The kernel of restriction $W^*\to U^*$ is exactly $R_B$, since
every form there vanishes on $U$ and the kernel has dimension $\rho_B$.
As $R_J+R_B=R_F$, the rows of $P_J$ restricted to $U$ have rank $a$.
Now restrict the second argument of the quadratic identity for $j$
in (4) to $U$. Its right side vanishes, as do all terms of $B$, giving
$$
X_J^\top D_{j,J}(P_J|_U)=0
$$
where $D_{j,J}$ retains the diagonal entries indexed by $J$ and is
invertible. The image of $P_J|_U$ has dimension $a$ and lies in the
kernel of $X_J^\top D_{j,J}$ of dimension $|J|-\operatorname{rank}X_J$.
It follows that
$\rho_J\le\operatorname{rank}X_J\le |J|-a=a$. This contradicts
$|J|\le2\rho_J-1$ because $|J|=2a$.

On an active edge $i\to j$, (4) gives
$0\ne h_j\in R_{S_i}\cap R_{S_j}$. The intersection fact gives a tight
subset $S_i\cap S_j$ spanning $h_j$. Minimality inside $S_j$ forces
$S_j\subseteq S_i$. Chaining these inclusions around a cycle gives a
single support $S$ for every output on the cycle.

### Why a common support cannot serve a long cycle

Fix an active cycle and denote its successor map by $\sigma$.
Put $\rho=\rho_S$, so $|S|=2\rho-1$. The image of $P_S$ lies in
the image of $X_S$, and both have dimension $\rho$. Let $V$ be this
common image in $\mathbb R^S$. For each $i$ on the cycle put
$\ell_i(X_S u)=u_i$. This is well-defined since $e_i$ belongs to
the row span of $X_S$. These functionals on $V$ are independent,
since pulling back any relation by $X_S$ gives the same relation among
distinct coordinate rows on $\mathbb R^d$.

Every $w\in V$ has a preimage in $W$. Using it in (4) and a full-space
preimage for $v\in V$ gives
$$
v^\top D_i w=\ell_i(v)\ell_i(w),\qquad
t_S^\top D_i w=\lambda_i\ell_{\sigma(i)}(w). \tag{5}
$$
Let $K_i=\ker(\ell_i:V\to\mathbb R)$. The first identity implies
$D_i K_i\subseteq V^\perp$ in the ordinary Euclidean pairing.
The left side has dimension $\rho-1$ by invertibility of $D_i$,
and the right side has dimension $|S|-\rho=\rho-1$. Thus
$D_i K_i=V^\perp$ for each $i$. This dimension argument allows signs
of either kind on the diagonal.

Choose any $j$ and set $b=\sigma(j)$, $i=\sigma(b)$.
Since the cycle has length at least three, $j,b,i$ are distinct.
Put $T=D_j^{-1}D_i$. Then $T K_i=K_j$, so $Tv,Tw\in V$ for
$v,w\in K_i$. We need this inclusion only on $K_i$. The matrices
$T$ and $D_b$ are diagonal, hence $T^\top D_b=D_bT$. By (5),
$$
\ell_b(Tv)\ell_b(w)=(Tv)^\top D_b w
=v^\top D_b(Tw)=\ell_b(v)\ell_b(Tw).
$$
The restriction of $\ell_b$ to $K_i$ is nonzero by independence
from $\ell_i$. Fixing $w$ with $\ell_b(w)\ne0$ shows that
$\ell_b\circ T$ is proportional to $\ell_b$ on $K_i$. But there
the second identity of (5) gives
$$
\lambda_j\ell_b(Tv)=t_S^\top D_j T v=t_S^\top D_i v
=\lambda_i\ell_{\sigma(i)}(v).
$$
The indices $i,b,\sigma(i)$ are distinct. In particular on a triangle
$j\to b\to i\to j$ we have $\sigma(i)=j$. Any relation between
$\ell_b$ and $\ell_{\sigma(i)}$ on $K_i$ would give a combination
vanishing on $K_i$, hence a multiple of $\ell_i$ on $V$. Independence
rules this out, contradicting the displayed equality since both weights
are nonzero. On a two-cycle the choice $i=\sigma(b)$ would instead give
$i=j$ and $\sigma(i)=b$, so the contradiction disappears.

There can be no active cycle. This contradicts $W\ne0$ and proves
$r\ge2d-p-s_0$. The construction attains this bound. In particular
the residual $2d-r-p-s_0$ is zero. The reasoning used one subspace
of the whole input space and did not assume additivity over components.

## Arbitrary diagonal terms and the rank formula

For general $L$ as in (1), let $\mu$ be its diagonal as a column.
Put $v=u+\mu/2$. Then for every $i$,
$$
u_i^2+(Lu)_i=v_i^2+(Mv)_i-\mu_i^2/4-(M\mu)_i/2.
$$
The last two terms are output constants. Substituting $v=u+\mu/2$
or $u=v-\mu/2$ changes only the offsets of the affine forms. A list for
either family produces one of the same length for the other. Apply (2) to
the loop-free matrix $M$. Each nonzero column is supported on rows
disjoint from the support of every other column. These columns are
therefore independent, and the number of sources is
$d-\operatorname{rank}M$. Only isolated pairs contribute to $s_0$.
This proves (1).

When each row of $L$ originally has at most one nonzero entry, deleting an
isolated loop loses one isolated short cycle and creates one source.
Deleting a loop with an outside predecessor does neither. No other
vertex changes indegree, and pairs keep all their outside incoming edges.
Thus $p+s_0$ is unchanged even if a diagonal addition cancels a loop.
When a row has both its own diagonal term and an off-diagonal term,
use the graph of $M$ throughout.

## Independent boundary checks

For the first seven rows of the registered control table we can bound
the cost from below without the support argument. The slopes span all
coordinate rows. Indeed the quadratic identity
$e_i^\top e_i=\sum_a c_{ia}x_a^\top x_a$ puts $e_i$ in their span.
Choose any $d$ independent slopes. Their affine forms vanish together
at the solution of an invertible linear system. At this point the
chosen squares have zero derivative, and each remaining unit
contributes a matrix of rank at most one to the output Jacobian.
Consequently, for some $y\in\mathbb R^d$,
$$
n-d\ \ge\ \operatorname{rank}(\operatorname{diag}y+M).
$$
Here $y_i=2u_i+L_{ii}$ at the chosen point. A minor that never vanishes
for any $y$ supplies a lower bound. In each example the construction
above meets it. Edge weights are indexed by the output row.

| Graph | Check for arbitrary diagonal | Attained minimum |
|---|---|---:|
| Isolated vertex or single loop | The quadratic coefficient forces one slope. Use $u_1^2$ or complete the square. | 1 |
| Isolated two-cycle | Entry $(1,2)$ is nonzero. Use the three signed squares above. | 3 |
| $1\to2\to\cdots\to d$, $d\ge2$ | Rows $1,\ldots,d-1$ and columns $2,\ldots,d$ give a lower bidiagonal matrix with determinant $\prod_{i=1}^{d-1}\lambda_i$. Only vertex 1 needs no linear extraction. | $2d-1$ |
| $1\to3,\ 2\to3$ | Entry $(1,3)$ is nonzero. One pair at 3 serves both outputs and two single squares cover 1 and 2. | 4 |
| $1\to1,\ 2\to1$ | Entry $(2,1)$ survives even when the loop cancels. Pair at 1 and use $u_2^2$. | 3 |
| $1\leftrightarrow2,\ 3\to1$ | Rows $1,3$ and columns $2,1$ give determinant $\lambda_1\lambda_3$ since entry $(3,2)$ is zero. Pair at 1 and 2 and use $u_3^2$. | 5 |
| $1\leftrightarrow2,\ 3\leftrightarrow4$, loop at 5, isolated 6 | Rows $1,3$ and columns $2,4$ give a diagonal minor with determinant $\lambda_1\lambda_3$. Use two lists of three, one completed square and $u_6^2$. | 8 |

The path saves exactly one, including after deleting the closing edge
of a cycle. The attached pair shows why isolation matters. Counting the
pair and the new source as two separate savings would predict four
units, contradicted already by the displayed minor.

**A single triangle.** The matrix $M$ has rank three. Setting
$y_i=-\lambda_i$ kills the all-ones vector in $\operatorname{diag}y+M$.
The path minor on rows 1 and 2 still has rank two, so the best
uniform Jacobian lower bound here is five squares. The three distinct
functionals in (5) exclude five, and the three pairs give six.
This agrees with [E010](../E010-exchange/PROOF.md), whose separate
row exchange argument would require an invertible row scaling to make
the triangle symmetric. The entry at $(1,2)$ stays nonzero and its
reverse stays zero under such a scaling.

**Two disjoint triangles.** The same diagonal choice gives Jacobian
rank four on the six coordinates, while $M$ has rank six. The two
path minors together guarantee only the lower bound of ten by this
method. If fewer than twelve squares sufficed, the global minimal
subspace argument would give an active cycle in at least one triangle.
Its three functionals are independent even if their common support
uses variables in both triangles. Equation (5) rules it out. Six pairs
attain twelve. No restriction to either triangle is needed.

## What the number constrains

In a layer supplying these polynomial outputs on every real input,
mixing coordinates across components cannot save any additional units.
For example, making a new output request a member of an isolated pair
raises the minimum from three to five if the new coordinate has no
other edges. The count alone leaves the directions of optimal slopes
undetermined. A network evaluated only on a finite set would require
a separate argument that those inputs force the polynomial identities.
