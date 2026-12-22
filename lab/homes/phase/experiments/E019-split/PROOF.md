# A restriction on which output pairs can survive at seven

**Paper result.** Suppose an exact real quadratic one-hot adder modulo
seven of width twelve exists. Choose any nonzero-sum output column to
eliminate as in [E016](../E016-deficit/PROOF.md), and any pair of real
subspaces of least positive total dimension on which fewer rows survive
than that dimension. Either just one frequency pair is active, or all
three are active and their readout supports form a connected graph.
Here an overlap on even one retained row gives an edge.

We exclude the other cases below. This proof makes no use of the
separate proposed exclusion at one active pair. It does not decide
whether twelve units suffice. Both arguments in this retrospective
paper audit were developed in an [earlier draft](../../../../../.proof-cache/seven-original.md).
There is no Lean verification or priority claim.

## Projection and support counts

Use arbitrary real input tables and arbitrary real readout vectors, with
no free bias. The projected equation gives all nonconstant characters
of the sum up to constants on the entire grid. No list of ten such
squares suffices. A single extra constant square would then supply the
constant terms for inverse Fourier synthesis, contradicting the lower
bound of twelve in E016. In particular the actual eleven-row list has
no zero readout column, constant square or pair of proportional
preactivations. A constant square could be absorbed into the allowed
constants. Proportional squares could be merged. These contradictions
apply to the original list without modifying its supports.

Write $X_i,Y_i$ for the columns of left and right Fourier coefficients
at signed label $i\in\{\pm1,\pm2,\pm4\}$, with conjugate columns at
opposite labels. Write $t$ for the sum of the two means and $C$ for the
readout multiplied by two in Fourier coordinates. We have
$$
C(X_iY_j)=\delta_{ij}e_i,\qquad
C L_k=C R_k=0,\quad
L_k=2tX_k+\sum_{i+j=k}X_i X_j, \tag{1}
$$
where $R_k$ replaces $X$ by $Y$. Products are entrywise. Use real
and imaginary parts when referring to real ranks or directions. A
real readout to a chosen output pair can equivalently be represented
by the two conjugate signed rows of $C$. For real slope vectors the
**interaction tensor** of a neuron is their outer product. Its
coordinates in the Fourier basis are the products in (1).

Retain a row if either slope is nonzero on its chosen subspace.
Let $A$ consist of the retained rows and $B$ of the rest. Recall from
[E016](../E016-deficit/PROOF.md) the following facts, with $r_X,r_Y$
denoting full slope ranks.

* Every nonempty $J\subseteq A$ has
  $|J|\le r_X(J)+r_Y(J)-1$. In particular both full slopes are nonzero
  on every retained row. The interaction tensors there are independent.
  Indeed a dependence on a nonempty support $J$ gives
  $X_J^\top D Y_J=0$ for an invertible diagonal $D$, forcing
  $r_X(J)+r_Y(J)\le |J|$ by the matrix product rank inequality.
* The retained support $S_i$ of readout $i$ agrees with $S_{-i}$.
  A pair is active when this support is nonempty. At least one is
  active. Each active support attains equality in the row bound,
  and both full row spans contain the two coordinate functionals of
  that pair. Its interaction identity already holds on $A$ alone.
  Thus each active readout row restricted to $B$ gives a dependence
  of the interaction tensors there, possibly the zero dependence.
* The same rank equality and span inclusions hold on the union for
  each connected component. A component on $l$ pairs uses at least
  $4l-1$ rows. At equality its two slopes on every row use only those
  pairs. Different components use disjoint retained rows.

## A local obstruction on at most four rows

Fix an active pair $i$. Suppose $S_i$ has at most four rows and on it
the left slope uses only $i$. The two real readout rows $V$ for this
pair on $S_i$ cannot kill both real columns of $z^2$, where $z=X_i$
there. This applies whenever the doubled left marginal must vanish
using just these rows. The assertion also holds with the sides exchanged.

Write $w=Y_i$ on this support. We have $V(z\bar w)=0$ and $V(zw)$
has two independent real columns by (1). Every $z$ entry is nonzero.
The support has at least three rows by the rank bound for complex
multiplication in [E003](../E003-seven/PROOF.md). For three rows its
three distinct left directions give two independent columns of $z^2$,
which a rank-two readout with a one-dimensional kernel cannot kill.

For four rows suppose $V(z^2)=0$. Tightness gives right slope rank three.
Choose a nonzero real column $b$ from a right frequency outside $i$.
Then $V(zb)=0$. If the directions of $z$ on the support of $b$ span
two real dimensions, $zb$ spans the whole kernel. Consequently
$z^2=T(zb)$ for a fixed nonzero real-linear map $T$ on the complex
plane, and $b$ is nowhere zero. Every direction satisfies
$$
\Im(z^2\overline{T(z)})=0.
$$
This is a nonzero homogeneous cubic. If it vanished identically,
substitution of $1,i,1+i,1-i$ with $i$ here denoting the imaginary
unit would force $T=0$. Thus there are at most three real directions.
Within one direction, multiplying $z$ by a real factor multiplies
$b$ by the same factor, by the equation for $z^2$. It also multiplies
$w$ by that factor since $z\bar w$ lies in the kernel spanned by $zb$.
Thus $zb$ and $zw$ together span at most three real dimensions by
row scaling. But the first spans the two-dimensional kernel and the
second has rank two modulo it. This is impossible.

Otherwise $z$ on the support of $b$ has a single direction. That
support has at least two entries since $V(zb)=0$ and every readout
column on $S_i$ is nonzero. Choose a nonzero left input in plane $i$
annihilating the indicated direction. Multiplication by that input
has rank two. The complement must have at least two entries with
independent readouts, so both sets have exactly two. Neither outside
direction agrees with the support direction. The two outside directions
are distinct, since killing both would leave the dependent readouts
on the support of $b$. Hence the three directions yield two independent
columns of $z^2$, spanning the kernel. A nonzero real combination of
these columns giving a component of $zb$ vanishes on both outside rows.
Their squares are therefore collinear. The squared support direction
is off that line by rank two. A real functional vanishing on the
squared support direction but nonzero on the outside squares now gives
a kernel vector supported on the two independent outside readouts,
a contradiction.

## All three pairs active, disconnected

Doubling permutes the pairs in the order $1,2,4,1$. On any component
of three rows for a single pair, each side has a nonzero doubled
marginal image in that output by the local obstruction. Offsets may
contribute only at the original pair. Two such components require
a correction of rank at least two on each side. To see this, name
their pairs $i,2i$ in cyclic order. On those two output blocks and
the two marginal frequencies $2i,4i$ the block matrix is lower triangular
with both diagonal blocks nonzero. Picking one nonzero entry in each
gives a nonzero minor. This uses the fact that the cycle has length
three.

For three components, each has at least three rows and $|B|\le2$.
With $B$ empty at least one triple is left without correction. With
one row in $B$ at least two triples need a rank-two correction, impossible.
With two rows in $B$ all three components are triples. The required
rank-two correction forces two independent readout columns on $B$.
All outputs are active, so (1) on $B$ alone gives zero interactions.
Independence forces each of its two interaction tensors to vanish.
Each row can therefore correct at most one input side, whereas both
sides need rank two.

For two components the larger needs at least seven rows. The singleton
has at most four. With $B$ empty the local obstruction applies since
one of the two full ranks on the singleton must be two by tightness.
With $|B|=1$ the singleton is a triple. The only remaining row has
zero interaction since all outputs are active and its readout is nonzero.
It cannot correct both sides. This excludes every disconnected graph
on three active pairs.

## Exactly two pairs active

Multiplication of labels by a unit modulo seven lets us take the active
pairs to be $1,2$ and the inactive one to be $4$. Only $B$ supplies
output $4$. By E016 it needs at least four rows, as a triple alone
cannot cancel its doubled frequency. We first examine what four rows
can do.

### Corrections from four rows

If the four interaction tensors are independent, the active readout
on $B$ vanishes by (1). Otherwise their rank is three, since they
must supply complex multiplication at $4$. Select an interaction
basis of three rows and express all interactions in it. The argument
of E016 applies to this basis. Equality at three products implies
that each basis tensor uses only pair $4$ on both sides, including
in the full space. The fourth tensor if nonzero does likewise since
it is in their span. A zero fourth tensor is impossible. Its constant
side could not correct the doubled marginal of the other three for
output $4$ on that side. The three rows still supply the entire
interaction for this output in that case.

Write $z=X_4,w=Y_4$ on these four rows, all entries nonzero. The
real rank of the two columns of $z\bar w$ is one. Indeed the full
interaction space has rank three and is spanned by the components
of $zw,z\bar w$ with the first pair independent modulo the kernel of
the output-$4$ readout. The second pair lies in that kernel and
is nonzero. The three basis rows already give three distinct left
directions. Thus $z^2$ spans two real dimensions, and by the doubled
marginal condition it spans the entire kernel of that readout. The
columns of $tz$ are also in this kernel by the undoubled marginal.

If two $z$ directions coincided, $z\bar w$ and $tz$, as real-linear
functions of $z^2$, would force $w$ and $t$ to scale just as $z$ on
those rows. This would give proportional preactivations. Hence there
are four distinct directions. The relation $tz=T(z^2)$ now forces
$T=0$ by the cubic argument of [E006](../E006-cycles/PROOF.md).
Explicitly $\Im(T(z^2)\bar z)$ vanishes on four directions so vanishes
identically, and evaluation at $1,i,1+i,1-i$ forces $T=0$. Therefore
$t=0$ on $B$. Its single-input terms can affect only the doubled
pair $1$. In either the independent or dependent case $B$ contributes
nothing to active readouts at marginal frequencies $2$ and $4$.

### Two components

Here $|A|$ is six or seven. In the seven-row case $B$ has four rows,
so the doubled marginal of a three-row singleton at pair $1$ or $2$
cannot be corrected. In the six-row case $B$ has five rows and both
components are triples. As before, the two triples require a correction
of rank at least two. Thus the active readout on $B$ has rank at least
two, giving two independent relations on its interactions. These
interactions have rank exactly three, since multiplication at $4$
requires three. Every nonzero tensor is pure at $4$ on both sides as
in the preceding basis argument.

A pure row at $4$ makes no marginal at $2$ even with offsets.
To correct the doubled marginal from pair $1$ on both sides thus
requires two zero-interaction rows in $B$, one for each side. No
more than two are available. Both must have zero readout in output
$4$. Indeed at marginal $2$ on each side just one of these rows
contributes, with a nonzero coefficient needed for the correction,
and output $4$ must vanish there. This leaves output $4$ entirely
to three pure rows, impossible.

### One component

There are seven rows in $A$ using only $1,2$ on both sides, and four
in $B$. On $A$ put $x=X_1,y=X_2,u=Y_1,v=Y_2$. Let $K$ be the kernel
of the four signed active output rows restricted to $A$. They have
rank four by (1), so $\dim K=3$. It is convenient to work with the
complexification, with real ranks unchanged. All unmatched products
$X_iY_j$ for $i\ne j$ on $A$ lie in $K$. Thus $K$ restricts nontrivially
to each row, since both slopes are nonzero and the coefficients occur
in conjugate pairs. By the four-row argument $B$ cannot contribute at
either of the following two marginal pairs in the active readouts.
Consequently $K$ contains
$$
x^2+2ty,\qquad u^2+2tv,\qquad
y^2+2\overline{xy},\qquad v^2+2\overline{uv}. \tag{2}
$$

**Zeros of the doubled input columns.** Suppose $y$ vanishes on a
nonempty set $Z$ of exactly its zero rows, and put $T=A\setminus Z$.
The right row span on $T$ contains both coordinate forms at pair $2$.
This follows by taking the left input supported at that pair in the
interaction identity, which eliminates $Z$ and produces multiplication
there. Write $b$ for the right row rank on $T$. The span on $A$ of
$yY_j$ for $j\ne2$ has dimension $b-1$, since the right column at
label $2$ is independent of the others on $T$ by the coordinate
inclusion. This span belongs to $K$ and vanishes on $Z$.
Hence $b$ cannot be four.

If $b=2$, the right slopes on $T$ are pure at $2$ and the left slopes
on $Z$ pure at $1$. Each set needs at least three rows by restricting
both input arguments to the corresponding pair. If $|Z|=3$ the
three projected pair-$1$ interactions there are independent by the
minimum of three. The output-$2$ readout vanishes on $Z$ by (1) since
$T$ has no pair-$1$ right slope. The right marginal at $4$ on $T$
is just $v^2$. Its vanishing under this readout by (2) contradicts
the local obstruction on the tight support $S_2\subseteq T$ of size
at most four. If $|T|=3$, the same interaction independence at $2$
forces output $1$ to vanish on $T$. The left marginal at $2$ on
$Z$ is $x^2$, contradicting the local obstruction on $S_1\subseteq Z$.

Thus $b=3$, and $K$ restricts to exactly one dimension on $Z$. This
line has a real generator nonzero on every row there by conjugation
and the earlier observation about the unmatched products. There
are at least two rows in $Z$. Indeed a nonzero real right input at
pair $1$ can be chosen annihilating the right slopes on $T$, since
their span already contains both pair-$2$ forms and has dimension
three. Multiplication by this input has rank two.

If $v$ were nonzero somewhere on $Z$, the four real products of the
components of $x$ and $v$ on $Z$ would all be multiples of this same
generator. Their row tensors would therefore be nonzero and proportional
throughout $Z$, so $x$ would have a fixed real direction. The product
$x\bar u$ also lies on the complexified generator. Then so does
$xu=(x/\bar x)\overline{x\bar u}$ because $x/\bar x$ is constant
there. All interaction columns would restrict to that line, contrary
to independence of the rows. Thus $v$ vanishes wherever $y$ does.

Exchanging sides proves that either both columns are nowhere zero,
or their zero sets agree. In the latter case both ranks on $T$ are
three. Thus $x$ and $u$ each have a fixed real direction on $T$
where nonzero. The interactions on $Z$ are pure at $1$ with rank at
most three, since the two real columns of $x\bar u$ span only one
dimension there while $xu$ supplies at most two. If $|Z|=3$, these
independent row tensors span both target components at $1$. To see
this, describe a real tensor on that pair by its matched and unmatched
complex coordinates $(xu,x\bar u)$, an invertible real change of its
four coordinates. On the three-dimensional row span the second
coordinate has rank one. Its kernel is the entire two-dimensional
matched plane. By independence of all seven tensors, output $1$
must then use only $Z$ within $A$. The first column of (2) reduces
to $x^2$ there, impossible for a triple.

It follows that $|Z|=2$ when nonempty. Its two tensors and the single
possible direction of the projected pair-$1$ tensors on $T$ must be
independent by the three-product lower bound. Since output $2$ kills
that projection, it vanishes on $Z$.

**A pairing contradiction.** Take $T=A$ if there are no zeros.
Otherwise retain the notation above. We have shown that $y,v$ are
nonzero throughout $T$ and $S_2\subseteq T$. Write $X_0,Y_0$ for
the spans on $A$ of the respective columns omitting the signed label
$2$, so the label $-2$ remains. Then
$$
\{w\in K:w|_{A\setminus T}=0\}=yY_0=vX_0. \tag{3}
$$
Both right-hand spaces are contained in the left by (1). Each has
dimension three when $T=A$ and two otherwise by the rank computation
above. The left side has the same dimension by the restriction rank
of $K$.

Divide the last two columns of (2) by $y$ and $v$ respectively on $T$.
They vanish off $T$ before division. Hence the resulting vectors
$$
a=y+2\overline{xy}/y,\qquad b=v+2\overline{uv}/v
$$
are restrictions of vectors in $Y_0,X_0$ respectively by (3).
Their bilinear pairing with weights $C_2$ is zero by (1) since neither
space uses signed label $2$.

On the other hand $\overline{xy}/y$ pairs to zero with every $Y_m$
for the same weights. For $m\ne-2$ the column $\bar y Y_m$ belongs to
$K$ and vanishes off $T$. Divide it by $y$ using (3) and pair the
resulting member of $Y_0|_T$ with $\bar x$. For $m=-2$ use
$\bar x Y_m$ instead, which vanishes off $T$ since $v$ does, and
pair its quotient with $\bar y$. Both pairings are zero by (1).

Restrict now to $S_2$ where all weights are nonzero. The annihilator
of the right column span has dimension
$|S_2|-r_Y(S_2)=r_X(S_2)-1$ by tightness. It contains $X_0|_{S_2}$
of exactly this dimension because the row span contains the coordinate
at $2$. Thus $a$ is $y$ plus a member of $X_0$ there. Exchanging sides
makes $b$ equal to $v$ plus a member of $Y_0$ there. Their pairing
is therefore one by (1), contradicting zero. This finishes the
two-active-pair case.

## Positive controls and limits

The [four-square Fourier block at seven](../E006-cycles/PROOF.md)
is pure on both sides with ranks two and two. Four rows exceed the
tight-support count of three for these ranks. It can cancel its own
doubled marginal since each of the two sums of squares uses the cosine
and sine once on each input. With the other two blocks and a constant
the network has thirteen units. No exclusion above applies.

In the [eight-unit network at five](../E002-eight/PROOF.md) the
two pairs swap under doubling. Removing its constant leaves seven
rows. In that modulus doubling $2$ gives $-1$, inside the active set.
The doubled marginal can contain the offset term $2t\bar x$.
The last two columns of (2) used an absent third pair to remove the
offset. That step is unavailable at five. Also the two-edge subgraph
used in the triangular rank argument would now be a cycle.

The argument concerns supports of the projected output Fourier
coefficients on retained rows. It gives neither a width-twelve circuit
nor a proof of impossibility for a connected three-pair support.
