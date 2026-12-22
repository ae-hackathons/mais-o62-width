# A single active pair at projected width eleven is impossible

**Paper theorem.** Suppose twelve real quadratic units give exact one-hot
addition modulo seven. Project away any readout column of nonzero sum
as below. For any deficient pair of real input subspaces of minimum
positive total dimension, at least two frequency pairs are active on
the retained rows.

The proof concerns the projected readout, so activity depends on the
column chosen for elimination. It gives a necessary condition on hidden
units and readout coefficients. Existence at width twelve is a separate
question. The sketches and a full exploratory draft preceded registration.
This is a paper audit, without Lean verification. We use two previously
proved bounds at seven, the [E016 lower bound](../E016-deficit/PROOF.md)
of twelve for unrestricted one-hot addition and the
[E006 minimum](../E006-cycles/PROOF.md) of thirteen under one-sided
frequency purity.

## 1. Projection and lifting

Put $\omega=\exp(2\pi i/7)$ and
$Z(s)=(\omega^s,\omega^{2s},\omega^{4s})$. We use the three real
planes of $D=\mathbb C^3$, with coordinatewise multiplication.
A pair means a frequency and its negative. Define
$S(w)=\sum_s w_s$ and $F(w)=\sum_s w_s Z(s)$. The original identity is
$$
\sum_{a=1}^{12} V_a (u_a(s)+v_a(r))^2=e_{s+r}
$$
with arbitrary real tables, real output columns, and no free output
bias. Some $S(V_b)$ is nonzero because the target has sum one. For
any such $b$, apply $F-dS$ with $d=F(V_b)/S(V_b)$ and omit row $b$.
The six signed nonconstant characters form a basis of centered tables
over the complex numbers, by summing a geometric series. Conjugate
coefficients give real tables. Absorbing the two means into $t_a$,
the remaining eleven rows satisfy
$$
\sum_a c_a(t_a+X_a(Z(s))+Y_a(Z(r)))^2=Z(s)Z(r)-d,                 \tag{1}
$$
where $X_a,Y_a$ are real linear functionals on $D$ and $c_a$ are
vectors of three complex readout coefficients.

Conversely, given such a projected identity with $n$ rows, add one
constant square to restore $d$ and the constant Fourier mode. Indeed for
$w=Z(s)Z(r)$ the one-hot coordinate at $h$ is
$$
\frac{1+2\Re\sum_{j=1,2,4}\omega^{-jh} w_j}{7}.
$$
This is a real linear readout of the $n+1$ squares. The same lifting
works after replacing $d$ by any other output constant. Therefore a
projected list with at most ten rows contradicts E016. In particular
the eleven rows in (1) have nonzero readout, no constant squares and
no two proportional squares, since deleting or merging would shorten
the list. Also, neither side can be pure throughout. If all the
centered tables on one side use at most one pair per row, possibly
different between rows, lifting preserves that restriction, contrary
to E006. These two uses of lifting apply throughout the proof.

Subtract the two one-input averages and add back the grand average
in (1). Since $Z(s)$ spans $D$ over the reals, this gives
$$
\sum_a 2c_a X_a(u)Y_a(v)=uv\qquad (u,v\in D).                    \tag{2}
$$
Each separate input average in (1) must also be constant. We will
retain both such conditions.

## 2. One active pair would leave a pure triple

For real subspaces $U,V$ of $D$ retain a row if either $X_a|_U$ or
$Y_a|_V$ is nonzero. Write $A$ for the retained indices, $B$ for the
rest. A deficient pair has
$|A|<k=\dim U+\dim V$. The full pair qualifies since $11<12$.
Choose any deficient pair of minimum positive $k$. A frequency pair
is active if its output has any nonzero coefficient on $A$ in (2).

For every nonempty $J\subseteq A$, writing $r_X,r_Y$ for the two
restricted slope ranks on $J$, one has
$$
|J|\le r_X+r_Y-1.                                               \tag{3}
$$
Intersect $U,V$ with the respective kernels of the rows in $J$.
The new total dimension is $k-r_X-r_Y<k$. If positive, minimality
bounds it by $|A|-|J|$. Otherwise $|J|\le k-1$ suffices.

If an output is inactive, restricting just one argument in (2) to
its subspace makes that output identically zero. Thus its coordinate
vanishes on both $U,V$. In particular some output is active. Suppose
there is just one. Relabel all frequencies by multiplying by a
nonzero residue so that the active pair is 4, with $2\cdot 4=1$
modulo seven. Both subspaces lie in that plane, so $k\le4$. Every
row in $A$ has nonzero coefficient at 4 by nonzero readout.

Complexify, using the signed coordinates $i=\pm1,\pm2,\pm4$, with
negative labels giving conjugates on real inputs. Write $e_i$ for
the corresponding coordinate functional. Let $X_A,Y_A$ denote the
full slope matrices and $P,Q$ their restrictions to $U,V$.
With $D_4$ the diagonal of the nonzero readout entries for label 4
in (2), restricting one argument at a time gives
$$
X_A^\top D_4 Q=e_4^\top(e_4|_V),\qquad
P^\top D_4Y_A=(e_4|_U)^\top e_4 .
$$
Here $A$ is nonempty by activity. The first product has rank at least
$\operatorname{rank}X_A+r_Y-|A|\ge1$ by (3) and the product rank
inequality. Its rank is at most one. Equality and the exchanged
identity force preservation of both ranks under restriction and
$|A|=r_X+r_Y-1$. The full spans contain $e_4$ and its conjugate,
so both ranks are at least two. Thus $k=4$, $|A|=3$, both subspaces
are the full plane at 4, and both slopes on every row of $A$ use only
that plane. On $B$ both slopes are supported on pairs 1 and 2.
In particular the output-4 coefficients on $B$ give zero interaction
on the entire input space.

A real multiplication on one complex plane needs at least three
rank-one terms. Killing one nonzero left slope by a nonzero input
leaves a map of rank two. At equality all left directions are distinct,
as are all right directions by exchange. Therefore the three rows on
$A$ have three distinct directions on each side. If $z$ is their
column of complex coefficients of $\omega^{4s}$, their left marginal
at 1 is $z^2$ entrywise. Its real and imaginary columns are independent,
since squares on one real line can come from at most two real
directions. The rank-two real readout at 4 on $A$ has kernel of
dimension one, so it cannot annihilate both columns. The same argument
applies on the right. Thus the output at 4 requires a nonzero correction
from $B$ at marginal 1 **on both sides**.

## 3. Rank of the eight remaining interaction tensors

Write $R$ for the rank of the real row tensors $X_a\otimes Y_a$ on
the eight rows $B$. They span the two complex multiplication outputs
at 1 and 2. Their nonzero dependence through the output-4 readout
implies $R\le7$.

Here is the needed two-plane instance of the [E003 rigidity lemma](../E003-seven/PROOF.md).
Select $R$ independent tensors spanning the outputs. The left forms
span the four-dimensional dual, since multiplication by the identity
is invertible. In any basis of four selected left forms, take for
each plane the union of the basis supports of its two coordinate forms.
Each union has size at least two. Choose a set of at most two basis
indices meeting both unions. On the space annihilating the unchosen
basis forms, neither coordinate plane vanishes identically. A vector
with both components nonzero exists since two proper real subspaces
cannot cover a vector space. Its multiplication map has rank four
and uses at most $R-4+2$ terms. Thus $R\ge6$.

If $R=6$ the unions cannot overlap, since one chosen index would then
suffice. Thus they are disjoint pairs. Every selected left form is
pure, as each can be included in a basis. Exactly three forms serve
each plane by the single-plane bound. For either plane, choose an
input in it killing one of its three left forms. The remaining two
output vectors must span that output plane, and their two right forms
must vanish on the other input plane by independence. Varying the
killed term shows all selected tensors are pure on both sides at
matching pairs. Any further nonzero rank-one tensor in their span is
likewise pure at a matching pair, since its matrix is block diagonal
and two nonzero blocks would have rank at least two.

The alternatives are therefore $R=6$ or $R=7$. The predicted number
of exact projected configurations with one active pair is zero.

## 4. Fourier equations on the remainder

If $R=6$, the pure-side obstruction eliminates every case except
possibly two zero tensors, one row constant on the left and the other
constant on the right. In that case the six nonzero tensors are
independent. The readouts on them for their two respective planes are
fixed by multiplication, each triple contributing to its own plane
alone. The same holds for the active triple at 4. On the left, project
to outputs 1 and 2 and marginal frequencies 2 and 4. The pure triples
give a block triangular map, with a nonzero block from output 1
at frequency 2 and another from output 2 at frequency 4 by the
three-direction argument in Section 2. The only possible off-diagonal
block is output 2 at frequency 2, from offsets. This map has rank
at least two. Only one zero-tensor row can contribute any nonconstant
left marginal, and it contributes rank at most one. This excludes
$R=6$.

Henceforth $R=7$. Write $\delta$ for a nonzero real generator of the
unique interaction dependence on $B$. Both output-4 real readout rows
on $B$ are multiples of $\delta$. The correction in Section 2 requires
$\delta$ to give a nonzero marginal at 1 on each side. No interaction
tensor can vanish, since then the dependence would be supported on
that row alone and would have a constant side.

Write $x,y$ for the columns on $B$ of left Fourier coefficients at
1 and 2, and $u,v$ for their right analogues. For example the centered
left table is $2\Re(x_a\omega^s+y_a\omega^{2s})$. In the following
calculations a complex column counts as its two real columns, and a
tensor such as $x\otimes v$ means all four products of their real
components. Products of columns are pointwise. Equivalently one can
complexify and include both signs of each label.

Let $C_1,C_2$ be the respective two-real-output readouts from (2) on
$B$, and $C$ their stack. The target interactions are independent.
The four rows of $C$ and the row $\delta$ are independent, since their
interaction images have rank four with only the latter row zero.
Their joint kernel $K$ has dimension three. It is the span of the
following unwanted products,
$$
p=x\bar u,\qquad q=y\bar v,\qquad x\otimes v,\qquad y\otimes u.      \tag{4}
$$
Indeed (2) kills these by comparing all mismatched signed
frequencies, and the dependence kills every interaction. Together
with the real columns of $xu,yv$ they span the entire seven-dimensional
interaction column space. Thus (4) supplies at least three dimensions
and hence exactly $K$. It restricts nontrivially to every nonzero
interaction row.

The left marginal columns at 1, 2 and 4 are respectively
$$
L_1=2tx+2\bar x y,\qquad L_2=x^2+2ty,\qquad L_4=y^2+2\bar x\bar y.
                                                                    \tag{5}
$$
These are exactly the nonconstant Fourier coefficients of the squared
left table including the offset. Write $R_j$ for the same expressions
with $u,v$ in place of $x,y$. Then
$$
C L_j=C R_j=0,\qquad
L_2,R_2\in K,\qquad \delta L_1\ne0,\quad\delta R_1\ne0.             \tag{6}
$$
The second condition follows because the active triple has no marginal
at 2, so a nonzero output-4 multiple of $\delta$ must kill both
columns there. Each of $L_4,R_4$ has at least one nonzero choice of
real projection in $K$, possibly giving the zero column. Indeed take a
nonzero real linear combination of its real and imaginary columns
annihilated by the one row $\delta$. The projections on the two sides
can differ.

A fact used below about a single pair is that the four real coordinates
of its projected interaction tensor can equivalently be written as
the real coordinates of the good and bad products, for instance
$xu$ and $x\bar u$. This is an invertible real change of coordinates
by expanding the products. The plane of target tensors is precisely
the kernel of the projection of a tensor to its bad product. Therefore
a three-dimensional pure span with a one-dimensional bad image contains
the whole target plane.

## 5. A direction count and separated supports

We first prove two elementary facts used to handle a zero pattern.
Directions of complex numbers are real lines. Suppose $z$ is a nonzero
entry on every row of a set, $w$ is complex, and $d$ is a nonzero
column of real entries, possibly zero at some rows.

**Direction count.** If the two real columns of $zd$ span a plane
containing $z^2$, then $z^2=T(zd)$ for some nonzero real-linear map
$T:\mathbb C\to\mathbb C$. Hence $d$ is nowhere zero, and
$\Im(z^2\overline{T(z)})=0$ on the given directions. This homogeneous
cubic cannot vanish identically. Evaluation at $1,i$ would force
$T(1),T(i)$ real, and at $1+i,1-i$ would force their real sum and
difference zero. Thus there are at most three directions. Within
each direction, multiplying $z$ by a nonzero real $\rho$ multiplies
$d$ by $\rho$ by the same identity. All columns in the plane scale
by $\rho^2$ within a direction.

**Four rows.** Suppose at most four rows with nonzero two-real-output
readouts $V$ realize the complex multiplication at one pair from
$z,w$, so $V$ kills $z\bar w$ and maps $zw$ to two independent
components. Suppose also $V$ kills $z^2$ and $zd$ for a nonzero
$d$ as above. This is impossible. Three or fewer rows are excluded
by Section 2. For four rows $\ker V$ is a plane. If $zd$ spans it,
the direction count and $z\bar w\in\ker V$ make $w$ scale like $z$
within each direction. Thus the real columns of $zd,zw$ have joint
rank at most three, whereas the readout requires four.

Otherwise the support of $d$ has one $z$ direction. It contains at
least two indices since no output column vanishes. Killing that left
direction in multiplication leaves rank two, so exactly two indices
are outside the support, with independent readout vectors and neither
in the killed direction. These two outside directions cannot coincide,
since killing both would leave dependent readout vectors on the support
by $V(zd)=0$. Thus $z^2$ spans the kernel by its three distinct input
directions. Its real projection giving a nonzero column of $zd$ vanishes
at both outside indices, so the outside squared directions coincide.
The squared support direction must differ from that line because
$z^2$ spans a plane. A projection killing the squared support direction
now leaves nonzero entries on the two independent outside output
vectors, a contradiction.

**Separated supports.** Suppose all rows lie in two sets $Z,T$, with
$y=0$ on $Z$ and $u=0$ on $T$. Put every row with $y=0$ in $Z$.
Thus $x$ is nonzero throughout $Z$ and $v$ throughout $T$.
Both sets have at least three rows by projecting to their respective
pairs. If $v$ vanishes on $Z$ or $x$ vanishes on $T$, one side is pure
throughout, already excluded. Assume otherwise.

On $Z$ the restriction of $K$ has dimension at most two since
$q$ vanishes there and is nonzero on $T$. It contains $x^2,p$ and
$x\otimes v$. We claim that $Z$ has at most three $x$ directions,
and $u,v$ scale as $x$ within each. If $xd$ spans a plane for some
real projection $d$ of $v$, this follows from the direction count
and membership of $p,x\otimes v$ in that plane. Otherwise all $x$
on the support of $v$ have one direction, by choosing a projection
nonzero on that entire support. Off that support $K$ restricts to
at most a line, since a nonzero component of $x\otimes v$ vanishes
there. Thus $x^2$ permits at most two further orthogonal directions.
If $x^2$ spans a plane it gives the asserted scaling since all other
listed columns belong to that plane. If it spans only a line, all
$x$ are on two orthogonal axes. On the axis other than the support
direction of $v$, $p$ is proportional to $x^2$ by the restricted
rank bound. Killing the support direction leaves at most a rank-one
multiplication on pair 1, impossible. This proves the claim.

The projected tensors $x\otimes u$ on $Z$ have rank at least three
since $T$ has $u=0$. They therefore span all columns scaling as
$x^2$ within the at most three direction classes. Output 2 kills
these projected terms on $Z$ and hence also kills every quadratic
single-input term there, in particular $R_4$ which has no offset
term. It also kills $x\otimes v$ there. Thus on $T$ alone it must
supply multiplication at 2 and kill $v^2$ and $v\otimes x$.

If $|T|\le4$, all four rows must have nonzero output at 2 by Section 2.
Apply the four-row fact with $z=v,w=y$ and a nonzero real projection
of $x$ for $d$. This is impossible. If $|T|=5$, then $Z$ has just
three rows with independent projected tensors at 1. The dependence
$\delta$ must vanish there. But $T$ has no right marginal at 1,
contradicting (6). This excludes separated supports, including their
images under exchange of the two inputs.

## 6. Classifying the other zeros

Suppose $y$ vanishes on a nonempty set $Z$, and write $T$ for its
complement. The right row span on $T$ contains the two coordinate
forms at pair 2 by (2) with left input at that pair. If its rank is
four then the three signed columns $y\bar v,yu,y\bar u$ are independent
over the complex numbers and span the complexification of $K$. They
vanish on $Z$, which is impossible. Rank two would make $u=0$ on
$T$, already excluded in Section 5.

At rank three the same three columns span a two-dimensional space.
Indeed the right coordinate form at signed label 2 belongs to the
row span on $T$, so removing its column lowers rank by one.
Consequently $K$ restricts to a line on $Z$. Some nonzero real
input on pair 1 kills all right forms on $T$, since they use only
one real direction there at pair 1. The rank-two multiplication slice
on that input needs at least two independent interaction tensors on
$Z$. If $v$ were nonzero somewhere on $Z$, then $x\otimes v$ would
be proportional and nonzero throughout $Z$ because $K$ restricts to
a line nonzero at each row. This fixes the direction of $x$. Now
$xu=(x/\bar x)\bar p$ on $Z$, so all interactions there would be
proportional by (4). Thus $v=0$ on $Z$. Interchanging sides gives
identical zero sets for $y,v$. Also $x,u$ each lie along a fixed
real direction on the complementary rows.

The argument uses only multiplication and (4) after excluding the
separated case. Thus it works as well for zeros of $x$ or $u$.
In that application the rank-two alternative is the same separated
case with left and right interchanged. Write $F$ for the pure pair-2
rows, $Z$ for the pure pair-1 rows, and $M$ for rows using both pairs
on both sides. These sets exhaust $B$. The set $M$ is nonempty by
one-sided purity. The following consequences will be used repeatedly.

* If $Z$ is nonempty, it has at least two rows. On it $K$ restricts
  to a line containing $x^2$ and $p$. The $x$ directions are thus two
  orthogonal axes, with $u$ scaling as $x$ within each. Both axes are
  needed since on $M$ the pair-1 projection has just one product
  direction. The $u$ axes on $Z$ are also orthogonal since $p$ has
  fixed direction. The interaction rank on $Z$ is exactly two.
  The pair-1 product direction on $M$ is a third independent one.
  The left and right directions there differ from both respective
  $Z$ axes, since killing a shared direction would leave rank at most
  one for a real multiplication slice.
* If $F$ is nonempty the interaction rank there is two or three.
  It is at most three by its one-dimensional bad-product image and
  at least two because $M$ gives just one pair-2 product direction.
  On $F$ neither $y$ nor $v$ has fixed direction, since that and the
  fixed direction of $q$ would give rank one. By $L_2=2ty$ there
  and the one-dimensional restriction of $K$, the offsets vanish
  because a nonzero $ty$ would be nonzero on the entire set and fix the
  direction of $y$. Thus both marginal-2 columns vanish on $F$.

## 7. Both pure classes present

Assume $Z,F$ are both nonempty. The two mixed tensors in (4) vanish
on both pure classes and so their components span just one real
column, since $p,q$ already have independent restrictions there.
All four coefficient directions on $M$ are fixed by Section 6.
After a common nonzero real rescaling of the two slopes and offset
in each row of $M$, write
$$
(x,y)=(a,br),\qquad (u,v)=\lambda(c,er),                           \tag{7}
$$
with fixed nonzero complex $a,b,c,e$ and variable nonzero real
$r,\lambda$. Indeed the two mixed tensors have a fixed ratio, so
the two pair-2 to pair-1 amplitude ratios are proportional. Divide
the rescaled squared activations on $M$ by $\lambda$, absorbing all
rescalings into the readout. Here and below the kernel columns and
dependence are understood in the new row coordinates. In particular
the mixed column on $M$ is now proportional to $r$.

There must be at least two distinct $r$ values, since a single mixed
product direction together with pure ranks two and at most three
would give rank at most six. The bad product $p$ has constant value
$a\bar c$ on $M$ after normalization. Its direction there agrees
with its direction on $Z$. Otherwise a real projection killing
its restriction on $Z$ would give a nonzero constant on $M$ from a
column vanishing on both pure classes, whereas that space is spanned
by the nonconstant $r$.

The marginal-2 columns are zero on $F$ and lie in $K$. Since their
values on $Z$ are $x^2$ and $u^2$, the equations on $M$ become
$$
(a^2+2tbr)/\lambda=H+Jr,\qquad
\lambda c^2+2ter=H'+J'r,                                        \tag{8}
$$
with complex constants. Specifically, fix one row on $Z$ with
coefficients $h,k$ at 1. Then $H=h^2\rho$, $H'=k^2\rho$ for the same
nonzero real $\rho=a\bar c/(h\bar k)$, by using $p$ to extend the
restriction from $Z$. The remaining terms vanish on both pure
classes and thus are multiples of $r$.

Take a real projection of the first equation killing $b$. If
$a^2$ were parallel to $b$, two distinct $r$ values would force
$H$ parallel to $b$ as well. But $a^2$ is not parallel to $h^2$
since $a$ lies on neither orthogonal axis. Thus $1/\lambda$ is
affine in $r$. The other equation, projected to kill $e$, makes
$\lambda$ affine by the same reasoning. A repeated $r$ would give
identical $\lambda,t$ and proportional original squares. At three
or more distinct $r$ the product of the two affine expressions equals
one identically, so both are constant. Then (8) gives
$t=A/r+B_0$ for real constants with $A\ne0$, since $a^2$ is not
parallel to $H$.

If there are only two mixed rows, the two real coefficient rows
of output 2 annihilate the constant on $M$ by the three independent
pair-1 projected directions. They annihilate $r$ by the mixed
column. Thus they vanish on $M$. The same two tests force $\delta$
to vanish on $M$. The pure rank on $F$ must be three by the total
rank seven. The unique dependence is supported within one of the
two disjoint pure classes, and it cannot be supported on $F$ by
$\delta L_1\ne0$. Consequently $F$ consists of three independent
rows. These three alone provide the pair-2 product and must kill
its doubled marginal since $Z$ contributes nothing at 4. This
contradicts Section 2.

Now $|M|\ge3$ and $\lambda$ is constant. If the rank on $F$ is two,
then $|F|=2$, since any dependence there would be the unique one,
unable to correct marginal 1. The two pair-2 directions on $F$ and
the single projected direction on $M$ are independent, by the rank
three bound for multiplication. The $M$ contributions at pair 2
are equivalent for multiplication and the doubled marginal to one
more pure row with slopes $b,\lambda e$ and readout equal to the
sum of the normalized readout columns weighted by $r^2/\lambda$.
Indeed the pair-2 interaction and both squared coefficients scale by
$r^2/\lambda$ relative to that row, and the cross terms in $L_4,R_4$
are multiples of $r$ killed by (4). The $Z$ rows have no such terms.
The three pure terms again contradict Section 2.

If $F$ has rank three, the eight rows must split as three on $F$,
two on $Z$ and three on $M$. Each output-2 readout row vanishes
on $Z$ and kills the constant on $M$ by the independent pair-1
directions. It also kills $r$. On $M$ the normalized $L_1$ equals
$$
\frac{2a(A/r+B_0)+2\bar a b r}{\lambda}.
$$
Since $L_1$ vanishes on $F$, that readout must kill $1/r$ on $M$ too.
The three functions $1,r,1/r$ are independent at three distinct
nonzero values. Thus output 2 vanishes on $M$ and three pure $F$
rows alone cannot cancel their doubled marginal. This excludes
both pure classes occurring together.

## 8. Exactly one pure class

Write $P$ for the nonempty pure class and $T=M$ for all remaining
rows. We first obtain a common parametrization. The interaction
rank on $T$ is at least five by total rank seven unless $P=F$ has
rank three and the rank on $T$ is four. In that exception the spans
on $P$ and $T$ are independent. The entire target plane at 2 lies
in the three-dimensional pure span by Section 4. Thus the output-2
coefficients on $T$ give zero interaction there. The unique dependence
cannot be supported on $F$, where $L_1=0$, so by independence of
the two spans it is supported on $T$. The output-2 coefficients on
$T$ are therefore multiples of $\delta$ there. Each multiple must
vanish by $C_2 L_1=0$ and $\delta L_1\ne0$. This leaves just three
independent $F$ rows to cancel their doubled marginal, impossible.

### A circle of directions on the mixed rows

On $T$ rescale the left and right coefficients at the label of
$P$ to $a,\lambda b$ respectively for fixed nonzero complex $a,b$
and varying nonzero real $\lambda$. This is possible by the fixed
directions in Section 6, using the same real rescaling for both
slopes and the offset in each row. At the other pair write the
coefficients as $z,\lambda w$. Divide the resulting activations by
$\lambda$ as in (7). The restrictions to $T$ of columns of $K$
vanishing off $T$ form a two-dimensional space $K_0$ since the
restriction to $P$ has rank one. This space contains $z,w,z\bar w$
by (4) and the normalization. Each of $z$ and $w$ in real components
spans $K_0$, since the other pair uses only $T$ for multiplication.
So $w$ is an invertible real-linear function of $z$.

The $T$ interaction columns lie in the span of one constant, the two
real components of $z$ and the three formal binary quadratics in those
components. Because the rank is at least five, at most one dimension
of formal binary quadratics can evaluate into $K_0$. In particular
both real components of the formal quadratic $z\bar w$ lie on one
line of forms. Therefore $w$ is a fixed complex multiple of $z$.
Indeed after a phase rotation the real-linear map taking $z$ to $w$
preserves every real direction, so it is scalar by testing on a basis
and its sum.

It follows that $|z|^2$ is a real-linear form in $z$ on $T$. Dividing
by $|z|^2$ puts $1/z$ on a real affine line missing zero. Thus for
nonzero complex $c,e$ and nonreal $p$,
$$
z=\frac{c}{s-p},\qquad w=\frac{e}{s-p},\qquad D=(s-p)(s-\bar p),
                                                                    \tag{9}
$$
with finite real parameters $s$. There are at least five distinct
parameters since each gives only one normalized interaction tensor.
There are at most six rows since $|P|\ge2$. The complexification of
$K_0$ is exactly the linear numerators over $D$. This follows by
taking $z,\bar z$ as its basis. The restrictions of all of $K$ to
$T$ are spanned by these and the constant from the pure-class bad
product. Its phase agrees on $T$ and $P$, since otherwise a real
projection killing $P$ would give a nonzero constant in $K_0$, which
is impossible at five distinct parameters. In what follows a linear
or quadratic numerator has degree at most one or two, respectively.
Conjugation of a polynomial acts on its coefficients.

### The pure class is at 1

Here on $T$ the left slopes are $a,z$ and the right slopes are
$\lambda b,\lambda w$. By the restriction of $L_2,R_2$ to $P$ and
the description of $K_0$,
$$
a^2+\frac{2tc}{s-p}=\lambda(H+L/D),\qquad
\lambda b^2+\frac{2te}{s-p}=H'+L'/D,                              \tag{10}
$$
where $L,L'$ are linear polynomials. As in (8), for a pure row with
coefficients $h,k$ we have $H=h^2\rho$, $H'=k^2\rho$, with
$\rho=a\bar b/(h\bar k)$ real and nonzero. Eliminating $t$ gives
$\lambda G=F_0$ on the parameters with
$$
G=(H+(c/e)b^2)D+L,\qquad F_0=(a^2+(c/e)H')D+(c/e)L'.
$$
Neither polynomial vanishes identically. If one did, both would
by the number of distinct parameters. Comparing quadratic
coefficients would give $HH'=a^2b^2$. But $a/h$ and $b/k$ have the
same angle modulo $\pi$ by reality of $\rho$. The proposed equality
would make $(ab/(hk))^2=\rho^2$ positive, forcing that common angle
to be a multiple of $\pi/2$. The two orthogonal pure axes exclude
this by Section 6.

If $|T|=5$, the three $P$ rows have rank two so $\delta$ is supported
on $P$. Both full marginal-4 columns vanish on $P$ and belong to $K$.
The left one satisfies
$$
\frac{c^2}{(s-p)^2}+\frac{2\overline{ac}}{s-\bar p}=\lambda U/D
$$
on $T$ with $U$ linear. Multiply by $G(s-p)D$ and substitute
$\lambda G=F_0$. The resulting polynomial equality has degree at
most four, so five distinct points give an identity. At $p$ it
requires $G$ to have strictly higher vanishing order than $F_0$,
because the left factor multiplying $G$ is nonzero there and the
right contains $F_0(s-p)$. For the right marginal the equation is
$$
\lambda\left(\frac{e^2}{(s-p)^2}
          +\frac{2\overline{be}}{s-\bar p}\right)=U'/D.
$$
The same calculation forces the reverse strict inequality, impossible.

If $|T|=6$, choose real projections of $L_4,R_4$ in $K$ as in Section 4.
They vanish on $P$. Clearing $D^2$ from their equations on $T$ gives
$$
M=\lambda U D,\qquad \lambda N=U'D
$$
with $U,U'$ linear, $M,N$ of degree at most three and
$M(p)N(p)\ne0$. In fact a nonzero real projection uses a nonzero
complex coefficient on the displayed squared term and its conjugate
on the conjugate term. At $p$ only the squared term survives.
Thus $GM=F_0 UD$ and $F_0N=GU'D$ have degree at most five and give
identities at six distinct parameters.

If only five parameters are distinct, the repeated one must have
two different $\lambda$ values. Otherwise (10) determines $t$ uniquely
and the original squares would be proportional. Hence both $G,F_0$
vanish there. Divide both by the common linear factor. Both equations
continue to hold even at the repeated parameter because $M,N,U,U'$
each vanish there by the two distinct $\lambda$ values. The reduced
degree is at most four, giving polynomial identities at five points.
In either case the two identities at $p$ again demand opposite strict
inequalities of vanishing orders.

### The pure class is at 2

The case $|T|=5$ is impossible. Then there are three pure rows on $F$.
The two output-1 rows have rank two restricted to $T$. Some output-2
row must use $T$, since three pure terms alone cannot cancel the
doubled marginal. Its restriction to $T$ is independent of the two
output-1 rows, by testing against the pair-1 interactions which
vanish on $F$. Thus the kernel of the four outputs restricted to
the five rows $T$ has dimension at most two. It contains $K_0$,
under the normalization already made, so is exactly $K_0$. Both
marginal-1 columns vanish on $F$ and belong to this kernel on $T$.
By definition $K_0$ consists of restrictions of columns in $K$
vanishing on $F$, so $\delta$ kills both columns. This contradicts (6).

For six rows $T$ the left slopes are $z,a$, the right slopes
$\lambda w,\lambda b$. The equations at marginal 2 vanish on $F$
by Section 6. On $T$ they read
$$
\frac{c^2}{(s-p)^2}+2ta=\lambda L/D,\qquad
\frac{\lambda e^2}{(s-p)^2}+2tb=L'/D
$$
for linear $L,L'$. Eliminating $t$ gives $\lambda G=F_0$ with
$$
G=L\cdot(s-p)+(a/b)e^2(s-\bar p),\qquad
F_0=c^2(s-\bar p)+(a/b)L'\cdot(s-p).
$$
These polynomials have degree at most two and are nonzero at $p$.
Reality of $t$ in the first equation implies
$$
\lambda [L/a-\overline{L/a}]D
 =(c^2/a)(s-\bar p)^2-\overline{(c^2/a)}(s-p)^2.
$$
Multiply by $G$, replacing $\lambda G$ by $F_0$. The equality has
degree at most five. Six distinct nodes would make it an identity,
contradicting evaluation at $p$. If a parameter repeats, its two
$\lambda$ values differ since the first marginal equation fixes $t$.
Divide $G,F_0$ by the common linear factor there. Both sides of the
reality equation before multiplication vanish separately at this
node by the two $\lambda$ values. Hence the reduced equality holds
at all five distinct nodes and has degree at most four. The same
contradiction at $p$ follows.

## 9. Every remaining row uses both pairs

All of $x,y,u,v$ are now nowhere zero. In this section let $X_i,Y_i$
denote the signed coefficient columns on $B$ at $i=\pm1,\pm2$.
We work in the complexification, where the four signed columns of
each input are independent by (2). Let $C_k$ now denote the single
signed output readout at label $k$ in (2). Thus
$$
C_k(X_iY_j)=\mathbf1_{\{i=j=k\}} .
$$
Write $Y_{\ne i}$ for the span of the three columns other than $Y_i$.
Multiplication by $X_i$ is invertible entrywise, so
$K=X_iY_{\ne i}$ by dimension, with $K$ here complexified.

### Deriving the rational parametrization

For $i\ne j$ and $m\ne j$, the column $(X_j/X_i)Y_m$ belongs to
$Y_{\ne i}$ since $X_jY_m\in K$. For $k\ne m,j$ its coordinate along
$Y_k$ is
$$
 C_k\big(X_k(X_j/X_i)Y_m\big)
 =C_k\big(X_j(X_kY_m/X_i)\big)=0.
$$
Indeed the last quotient belongs to the span of $Y$, and $k\ne j$.
Therefore
$$
X_j/X_i=A+B\,Y_j/Y_m                                             \tag{11}
$$
for complex constants with $B\ne0$ by independence of $X_j,X_i$.
Fix $j$. As $i,m$ vary all the indicated ratios on both sides are
nonconstant affine functions of a single parameter, by (11) with
one index fixed in turn. Write these affine forms as
$L_i=X_j/X_i$ and $M_i=Y_j/Y_i$, with $L_j=M_j=1$.
This parameter takes at least seven distinct values. Equal parameter
values make all ratios agree and hence give proportional interaction
tensors, whereas their rank is seven. For $i\ne j$ reverse $i,j$ in
(11) and take $m$ equal to the original $j$. Then
$1/L_i=A'+B'/M_i$. The identity
$M_i=A'L_iM_i+B'L_i$ holds on at least seven parameters, so comparison
of quadratic terms gives $A'=0$ and $M_i$ proportional to $L_i$.

Consequently the reciprocal $1/X_i$ columns span a plane, and the
$1/Y_i$ are the corresponding columns times a common nonzero row
factor and nonzero constants depending on $i$. The reciprocal $X$
plane is closed under conjugation. Take two real basis columns, the
first nowhere zero by avoiding finitely many proper subspaces.
Write their ratio (second divided by first) as $s$. Each reciprocal
column is the first column times an affine form in $s$. These forms
are pairwise independent, since proportional reciprocals would give
proportional original columns. Thus each has a finite nonreal root,
as a constant form or one with real root would be proportional to its
opposite-label conjugate. The roots are distinct. The common row
factor relating reciprocal $X,Y$ can be taken real, since comparing a
pair of conjugate columns fixes its ratio to its conjugate across
all rows. Absorb that fixed phase into the constants.

Rescale each full preactivation by the corresponding first real basis
entry. For constants $a,b,c,e\ne0$ and nonzero real row factors
$\lambda$ this gives
$$
x=\frac{a}{s-p},\qquad y=\frac{b}{s-q},\qquad
u=\frac{\lambda c}{s-p},\qquad v=\frac{\lambda e}{s-q}.
$$
Here $p,q$ now denote the two roots for the positive labels. Set
$D=(s-p)(s-\bar p)(s-q)(s-\bar q)$. Again divide the resulting squared
activations by $\lambda$. Each mismatched product then has a quadratic
numerator over $D$. By dimension these are precisely the columns of
the transformed $K$.

### The two marginal equations obstruct these parameters

The left and right marginal at 2 give for quadratic $P,Q$
$$
\frac{a^2}{(s-p)^2}+\frac{2tb}{s-q}=\lambda P/D,\qquad
\frac{\lambda c^2}{(s-p)^2}+\frac{2te}{s-q}=Q/D.                   \tag{12}
$$
Elimination gives $\lambda G=F_0$ where
$$
G=P\cdot(s-p)+(b/e)c^2 D/(s-p),\qquad
F_0=a^2 D/(s-p)+(b/e)Q\cdot(s-p).
$$
These are polynomials of degree at most three, nonzero at $p$.

Choose the two real projections of the marginal columns at 4 from
Section 4. On the left the expression before division by $\lambda$ is
$$
\frac{b^2}{(s-q)^2}+
\frac{2\overline{ab}}{(s-\bar p)(s-\bar q)} .
$$
A real projection combines it with its conjugate, with both
coefficients nonzero. Multiplying by $D(s-q)(s-\bar q)$ gives a
polynomial $M$ of degree at most four, with $M(q)\ne0$ from the
squared term. The corresponding right expression has an additional
factor $\lambda^2$ before normalization. Thus the projected identities
give
$$
 M=\lambda U(s-q)(s-\bar q),\qquad
 \lambda N=V(s-q)(s-\bar q)
$$
for quadratic $U,V$ and $N$ of degree at most four with $N(q)\ne0$.
The notation here means multiplication of polynomials by the two
linear factors. Consequently
$$
 GM=F_0 U(s-q)(s-\bar q),\qquad
 F_0N=GV(s-q)(s-\bar q).                                         \tag{13}
$$
Both sides have degree at most seven. Eight distinct parameters give
identities. If there are only seven, the repeated parameter must have
different $\lambda$ values since (12) determines $t$ once $s,\lambda$
are fixed. Thus $G,F_0$ both vanish at the repeated parameter.
Divide them by that common linear factor. The reduced equations (13)
still hold at the repeated node, since $M,U,N,V$ all vanish there
by the two distinct $\lambda$ values. They have degree at most six
and hence are identities at seven distinct nodes. This argument did
not require cancellation at any other parameter.

In either case the first identity demands strictly larger vanishing
order at $q$ for $G$ than for $F_0$, and the second demands the
reverse, since $M(q)N(q)\ne0$. This excludes the dense case and
finishes the contradiction.

## 10. Boundary check and interpretation

The [thirteen-unit construction](../E006-cycles/PROOF.md) uses a
constant and, at each pair, the four preactivations
$$
 c_s+c_r,\quad s_s-s_r,\quad s_s+c_r,\quad c_s+s_r ,
$$
where $c_h+i s_h=\omega^{jh}$ at that pair $j$. The first two squares
sum to $2+2c_{s+r}$ and the last two to $2+2s_{s+r}$. Inverse Fourier
synthesis supplies the one-hot outputs. In this readout the constant
column alone has nonzero sum since each other column is a centered
output harmonic. Projecting that column away leaves twelve rows.

Indeed no subspace pair is deficient for this list. On a single plane,
if the projection of $U$ has real dimension $d_U$, at least $2d_U$
of the four left slopes survive, since each coordinate direction is
used twice. Likewise at least $2d_V$ right slopes survive. Their union
has at least $\max(2d_U,2d_V)\ge d_U+d_V$ rows. Write $\pi_j$ for
the coordinate projections. The joint projection is injective on
each subspace, so
$$
\dim U\le\sum_{j=1,2,4}\dim\pi_j(U),\qquad
\dim V\le\sum_{j=1,2,4}\dim\pi_j(V).
$$
Summing the row bounds over the three disjoint blocks therefore
gives at least $\dim U+\dim V$ surviving rows. Thus the count that
forced a triple at projected width eleven does not apply at twelve.

The number of exact projected configurations tested here with one
active pair is **zero**. Empty activity was separately excluded in
Section 2. Consequently, in a hypothetical width-twelve adder at
seven, even a minimum deficient pair of subspaces must retain rows
whose output coefficients collectively use at least two frequency
pairs after the specified projection. This statement does not require
that a single retained row itself serve both pairs. It leaves the
two- and three-active-pair cases for separate analysis.
