# Each supported output needs three input directions per side

**Conditional paper theorem.** Suppose twelve real quadratic neurons
with arbitrary lookup tables and no free output bias give exact one-hot
addition modulo seven. Project away any readout column with nonzero
sum as in [E016](../E016-deficit/PROOF.md). Choose any minimizing
pair of subspaces in that argument. Assume all three frequency pairs
are active and connected by intersections of their retained readout
supports.

For each output pair take the rows with nonzero projected readout
there. On these rows the left centered tables span at least three
real directions and the right centered tables do too. Each support
has at least five rows. As an interpretive corollary, on each side
some row in this support mixes the chosen pair with another pair.
The two row indices may differ.

This is an audit of an exploratory argument. It does not require the
separate single-pair exclusion or a dense readout. It neither asserts
existence at twelve nor has Lean verification.

## One side of rank two would force exactly five rows

Use the [projection and rank lemma of E016](../E016-deficit/PROOF.md).
There are eleven projected rows. The connected group on three pairs
costs at least $4\cdot3-1=11$ retained rows, so all rows are retained.
The readout support $S$ of each output pair satisfies
$$
|S|=r_X(S)+r_Y(S)-1, \tag{1}
$$
where $r_X,r_Y$ are the real ranks of the centered left and right
lookup tables. Equivalently these are their ranks in a real Fourier
basis. Each row span contains the entire chosen pair. On every
nonempty subset $J$ of the eleven rows,
$|J|\le r_X(J)+r_Y(J)-1$. Both slopes are therefore nonzero everywhere.
The eleven outer products of the left and right slopes are independent.
Indeed a dependence with support $J$ would give
$X_J^\top D Y_J=0$ with an invertible diagonal $D$, forcing
$r_X(J)+r_Y(J)\le |J|$ by the product rank inequality.

Relabel signed frequencies by a nonzero multiplier modulo seven to
make the chosen pair $1$. On swapping inputs if necessary suppose
$r_X(S)=2$. Thus each left slope on $S$ uses only pair $1$.
The complement $T$ must supply multiplication of both other planes
when both arguments are restricted to them, requiring at least six
rows by [E003](../E003-seven/PROOF.md). Hence $|S|\le5$.

Use complex Fourier coefficients $X_i,Y_i$ at signed labels
$i=\pm1,\pm2,\pm4$. Opposite columns are conjugate. Write $t$ for
the combined offset column and $C_i$ for twice the projected readout
row of label $i$. As in [E019](../E019-split/PROOF.md), entrywise
products satisfy
$$
C_i(X_jY_k)=\mathbf1_{i=j=k},\qquad
C_i\left(2tX_k+\sum_{a+b=k}X_aX_b\right)=0 \tag{2}
$$
and the same single-input equality for $Y$. The sums use only nonzero
indices. In what follows we restrict all columns to $S$ unless
specified. Put $q=C_1|_S$, $z=X_1|_S$, $w=Y_1|_S$ and
$W=\operatorname{span}_{\mathbb C}\{z,\bar z\}$. Both $q$ and $z$
are nowhere zero there.

Let $Y$ denote the complex span on $S$ of all the right columns. It
has codimension one by (1). By (2) the functional
$$
h\longmapsto q(\bar z h)
$$
kills $Y$. It is nonzero, so its kernel is exactly $Y$. The left
marginals at $-2$ and $-1$ give $q(\bar z^2)=q(t\bar z)=0$. Thus
$\bar z,t\in Y$. Conjugation gives $z\in Y$ as well.

Now the functional $h\mapsto q(zh)$ on $Y$ extracts the coefficient
of $w$ by (2). Its conjugate extracts the coefficient of $\bar w$.
The two functionals vanish on $W$ and $t$. Indeed $q(z^2)=q(tz)=0$
by the other left marginals, and $q(z\bar z)=0$ because $z\in Y$.
Consequently
$$
W+\mathbb C t\ \subseteq\
Y_{\rm other}=\operatorname{span}\{Y_2,Y_{-2},Y_4,Y_{-4}\}.
$$
The two coefficient functionals show that
$\dim Y_{\rm other}=\dim Y-2$. Since $\dim W=2$ it follows that
$r_Y(S)\ge4$. Combining (1) with $|S|\le5$ gives exactly five rows,
$r_Y(S)=4$, $Y_{\rm other}=W$ and $t\in W$. The readouts $q,\bar q$
kill all pairwise products of elements of $W$ by the same calculation.

## The other two frequencies cannot share those two directions

We need one more property of the six rows $T$. Restrict the **left**
argument to pairs $2,4$. Rows of $S$ disappear so $T$ implements their
two multiplications. With the right argument also restricted, E003
partitions $T$ into triples $T_2,T_4$. On $T_j$ the left restricted
form uses only $j$ and is nonzero. The right form uses only $j$ even
on the full input. In fact, the six maps given by each restricted
left form times its output projected to pairs $2,4$ are independent.
A dependence would remove one term in the six-product algorithm.
Testing the right argument in plane $1$ therefore forces its coefficient
on every row of $T$ to vanish. The output columns on $T_j$ use only
$j$, by the triple separation in E003 and the definition of $S$.
The left forms on $T_j$ may still have components at $1$.

For $j=2,4$ let $W_j$ be the complex span of $Y_j,Y_{-j}$ on $S$.
We show that neither $W_j$ contains the other. In output pair $j$,
the coefficients on $S$ must supply a nonzero interaction tensor.
Otherwise independence of all row tensors forces that readout to
vanish on $S$. This would leave just $T_j$ supplying the output, and
its three pure right slopes cannot cancel the right doubled harmonic
by E003. The right slopes are pairwise nonproportional and the
readout on the triple has rank two.

All the interactions supplied on $S$ involve left pair $1$. For
output $j$ they must be cancelled by $T_j$, whose right slopes use
only $j$. Thus on $S$ the output-$j$ readout kills every product of
$W$ with $W_k$ for the other $k\in\{2,4\}$. If $W_j\subseteq W_k$,
it also kills every product of $W$ with $W_j$. Its products involving
right pair $1$ must already vanish on $S$ because $T_j$ has no such
right slope. This would make its whole interaction contribution zero,
a contradiction. Exchanging $j,k$ rules out either inclusion.

The two incomparable subspaces of $W$ must be distinct lines.
In particular, writing $r=Y_2$ and $s=Y_4$ on $S$, each is nonzero
and proportional to its conjugate. Write $s=\alpha z+\beta\bar z$.
Both coefficients are nonzero since $z,\bar z$ are independent
and $\mathbb C s$ is invariant under conjugation.

Finally, the right marginal at frequency $4$ on $S$ is
$$
2ts+r^2+2\bar w\bar r+2w\bar s.
$$
The first two terms lie in the span of products from $W$ and are
killed by $q$. The third term is also killed since $\bar r\in W$
and $\bar w$ has signed label $-1$. But
$$
q(w\bar s)=\bar\alpha q(w\bar z)+\bar\beta q(wz)
=\bar\beta\ne0,
$$
contradicting (2). Rank two is impossible. Exchanging the inputs
finishes the proof for either side. Substitution in (1) yields the
lower bound of five rows.

## What the rank means for neurons

Here is an additional deduction from independence, beyond the registered
rank test. Suppose on the chosen support every left slope either uses
only pair $1$ or entirely omits it. Restrict the left argument to the
other planes. The output at $1$ must vanish. The rows omitting $1$
are unchanged by the restriction, while all other rows disappear.
Thus the former rows give a zero combination of their full interaction
tensors with nonzero readout coefficients. Independence forces that
set to be empty. All left slopes on the support would then be pure
at $1$, contradicting the rank just proved. This gives one left
mixed witness for each output pair, and separately one right witness.
It gives no lower bound of three mixed neurons.

## Boundary checks

* **Width thirteen at seven.** Remove the constant of the
  [pure construction](../E006-cycles/PROOF.md). Each output uses
  four rows. The two input ranks there are two and two, since each
  side uses just cosine and sine and uses both. The count in (1)
  would give three. Thus the tightness premise fails.
* **Width eight at five.** Remove the constant of the
  [mixed construction](../E002-eight/PROOF.md). The two output
  pairs use respectively rows $1,2,5,6,7$ and $3,4,5,6,7$. Their
  three common rows have nonzero coefficients in both sine readouts.
  On either input side the two exclusive rows supply both independent
  directions in the chosen plane. The common rows add exactly one
  direction in the other plane, the cosine-minus-sine direction.
  Each of the two supports therefore has size five and both input
  ranks equal three. This checks the rank count in a smaller example.
  It makes no assertion of attainability at seven.
