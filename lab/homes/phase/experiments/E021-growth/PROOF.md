# A lower bound growing by seven neurons per two frequency pairs

**Paper theorem.** For odd $p=2m+1\ge3$, put $f=\mathbf1_{3\mid p}$.
For real quadratic neurons with arbitrary lookup tables, exact one-hot
outputs for addition modulo $p$, and no free output bias,
$$
\boxed{H_{\min}(p)\ \ge\ 1+4m-\left\lfloor\frac{m+f}{2}\right\rfloor.} \tag{1}
$$
When $m$ is even and $\gcd(p,15)=1$, the right side increases by
**one more neuron**. The leading coefficient of the bound is $7/2$
per frequency pair, or $7/4$ per residue.

The key step is a cost of at least $4h-1$ products on each connected
group of $h$ pairs in an independent interaction expansion. A three-row
group on one pair saves a product but usually incurs an extra cost
in the single-input terms. We account for those terms even though
replacing dependent products changes the readout.

This is a retrospective paper audit of an exploratory argument.
[Registration](PREREG.json) separates the component bound, (1), and
the extra unit in a boundary case. It has no Lean verification.

## 1. The actual readout and the readout in an interaction basis

Start with any exact fit
$$
\sum_{a=1}^H V_a(u_a(s)+v_a(t))^2=e_{s+t}.
$$
Write $\omega=\exp(2\pi i/p)$, $Z(s)=(\omega^{is})_{i=1}^m$ and
$D=\mathbb C^m$ over the reals. Use the output projection from
[E003](../E003-seven/PROOF.md). For $F(w)=\sum_s w_s Z(s)$ and
$S(w)=\sum_s w_s$, choose any column $V_b$ with nonzero sum and
apply $F-F(V_b)S/S(V_b)$. Such a column exists by summing the output.
On the remaining $n=H-1$ rows we have
$$
\sum_a c_a(\tau_a+x_a(Z(s))+y_a(Z(t)))^2=Z(s)Z(t)-d
$$
for a constant $d$. The centered tables are real forms $x_a,y_a$
on $D$ by the Fourier basis. This basis is valid for composite odd
moduli by geometric summation. Let $C$ have columns $2c_a$ in real
coordinates. Double centering in the two inputs gives
$$
\sum_a 2c_a x_a(u)y_a(v)=uv \quad(u,v\in D), \tag{2}
$$
where multiplication is coordinatewise. This follows on the grid first
and then on $D$ by bilinearity and spanning.

Let $P$ have the $n$ real row tensors $x_a\otimes y_a$ and let $L$
have as its rows the nonconstant real Fourier coefficients of
$(\tau_a+x_a(Z(s)))^2$. Define $R$ on the right similarly. The actual
readout satisfies $CL=CR=0$ by averaging the other input. Write
$r=\operatorname{rank}P$. Choose **any** basis of $r$ of its rows.
Represent each output of (2) uniquely in this basis and pad the
readout with zero columns away from the basis to obtain $C'$.
Then $C'P=CP$. In particular
$$
\operatorname{rank}[C'L\ \ C'R]
=\operatorname{rank}((C'-C)[L\ \ R])\le n-r. \tag{3}
$$
Indeed every row of $C'-C$ lies in the left kernel of $P$. Zero
products and one-sided rows are included in this accounting.

Ignore basis terms with zero coefficient in every output of $C'$ and
write $r_0\le r$ for the number still used. We do not charge a lost
dimension of $P$ for an unused independent term. All supports in
the component count refer to **$C'$**. They need not be supports in
the actual network. The bound that returns to the original neurons
is (3).

## 2. How much one connected group can save

Join two output pairs when their supports in $C'$ overlap. Consider
any connected component on $h$ pairs, with union of supports $I$.
Its rows alone supply those outputs of (2) on the **full** inputs.
Different components have disjoint row sets.

**Lemma.** $|I|\ge4h-1$. At equality all slopes on $I$ use only those
$h$ planes. Every nonempty subset $J\subseteq I$ satisfies
$|J|\le r_x(J)+r_y(J)-1$ in that equality case, and each individual
pair support is tight, with both row spans containing its coordinate
plane. Here $r_x,r_y$ denote full row ranks.

**Proof.** It suffices to analyze $|I|<4h$. Inside the two copies
of the $2h$-dimensional input space of this component choose subspaces
$U,V$ with least positive total dimension $k$ on which fewer than
$k$ rows of $I$ survive. A row survives if either of its restrictions
is nonzero. The full pair of component input spaces qualifies.
Denote the surviving set by $A$. For nonempty $J\subseteq A$, write
$\rho_x(J),\rho_y(J)$ for the two restricted ranks. Then
$$
|J|\le \rho_x(J)+\rho_y(J)-1. \tag{4}
$$
Indeed annihilate these rows inside $U,V$. The new dimension sum
$k-\rho_x(J)-\rho_y(J)$ is smaller than $k$. If positive, it is at
most $|A|-|J|$ by minimality. Otherwise use $|J|\le k-1$.

Complexify. The signed coordinates are the nonzero characters and
their conjugate pairs. Multiplication is diagonal. Write $e_i$ for
a signed coordinate form. If output $i$ uses a nonempty support $J$
on $A$, let $D_i$ be the invertible diagonal of its coefficients
on $J$. Write $X_J,Y_J$ for full slope matrices. Restrict one input
at a time to obtain
$$
X_J^\top D_i(Y_J|_V)=e_i^\top(e_i|_V),\qquad
(X_J|_U)^\top D_iY_J=(e_i|_U)^\top e_i.
$$
Every summand outside $A$ drops out. The first rank is at least
$r_x(J)+\rho_y(J)-|J|\ge1$ by (4), and at most one. Reversing
sides too gives equality in (4) and preservation of both ranks
under restriction. Both full row spans contain $e_i$ and its
conjugate, since the two signed supports coincide. Restriction to
$V$ is injective on the full right row span. The first identity
therefore also holds without restricting its right argument, as
the difference before restriction has rows in that span.

The remaining coefficients of this output on $I\setminus A$ now
give a zero relation on the interaction tensors. Independence forces
all those coefficients to be zero. Thus each pair is supported wholly
on $A$ or wholly outside it. At least one uses $A$ since $k>0$ and
the inputs were chosen inside the component, so some coordinate
restriction is nonzero. Connectivity forces every pair to use $A$.
In particular $A=I$.

For completeness, the union of intersecting tight supports is
tight. Apply (4) to their union and intersection. Their cardinalities
sum to the original total, while submodularity bounds the new sum
of ranks above by the original sum. Thus equality holds in (4)
for both sets and in rank submodularity separately on each side.
Restriction preserves the ranks on the intersection since its
spans are subspaces of the original spans. Full rank submodularity
then bounds each full union rank above by the corresponding restricted
rank. This gives rank preservation on the union too. Iterating along
a spanning tree gives tightness and rank preservation on $I$.

Both full ranks on $I$ are at least $2h$ by the coordinate inclusions,
and each restricted rank is at most $2h$ by construction. Hence both
equal $2h$, all slopes use just these planes, and $|I|=4h-1$.
This proves the lemma. $\square$

## 3. Charge the single-input errors of triples

Call a component saving if it uses exactly $4h-1$ rows. All others
use at least $4h$. Let $s$ count saving singletons, each a triple
on one plane, and $b$ count saving components with at least two
pairs. Then
$$
r\ge r_0\ge4m-s-b,\qquad s+2b\le m. \tag{5}
$$

Doubling permutes the frequency pairs. Its fixed pairs satisfy
$2i=\pm i$ with $i\ne0$, so there are exactly $f$ of them.
For a triple at a nonfixed pair $i$, the three left directions are
distinct. In the multiplication on that plane, killing a repeated
direction by a nonzero input would leave at most one product for a
rank-two map. The coefficients $z_a$ of $\omega^{is}$ in those left
tables thus have three distinct real directions. The columns of
$\Re z_a^2,\Im z_a^2$ are independent because the preimage of a
line under complex squaring consists of two lines. The rank-two
readout of the triple has a one-dimensional kernel, so its left
marginal error in $C'L$ has a nonzero block at the doubled pair.
Its only other possible nonconstant block is at $i$ from offsets.
A change of sign of the doubled representative only conjugates
the coefficients.

Let $c$ count complete doubling cycles contained in the $s$ triples,
including fixed points. Remove one triple per such cycle from this
rank test. The remaining $s-c$ vertices induce no cycle. Restrict
$C'L$ to their output planes and the corresponding doubled marginal
planes. Order the vertices topologically by the edges of doubling
and index a column block by the vertex whose double it represents.
The doubled blocks lie on the diagonal. An offset block can only
lie in the column of a predecessor, strictly earlier. The matrix
is block lower triangular with each diagonal block nonzero. Selecting
one nonzero entry per diagonal block gives a nonsingular minor of
size $s-c$. No other component contributes to these readout rows
in $C'$.

From (3) and (5) it follows that
$$
n-r\ge s-c,\qquad n\ge4m-b-c. \tag{6}
$$
Since at most $f$ cycles have length one, $2c\le s+f$.
Thus $b+c\le\lfloor(m+f)/2\rfloor$. Restoring the eliminated neuron
proves (1). In particular this proof charges the rank of the joint
error, allowing cancellation across different components.

## 4. When equality would require only groups of two

Suppose $m$ is even and $p$ is coprime to fifteen. A two-cycle of
doubling requires $4i=\pm i$ and hence $3i=0$ or $5i=0$. Neither
is possible for a nonzero label even at composite $p$ under the
coprimality assumption. There are no fixed points either. Thus
$c\le s/3$. Equality in (1) requires $b+c=m/2$ by (6), while
$b+c\le(m-s)/2+s/3$. This forces $s=0$ and $b=m/2$.
Every component then has exactly two pairs and seven rows.
Moreover $n=r=r_0$, so $C'=C$. Each such component must cancel
its own two marginal errors, without any other rows. We show this
is impossible.

### A connected two-pair component needs a closed doubling orbit

Let the two distinct pairs be represented by $a,b$, neither fixed,
and suppose $2b$ lies outside both pairs. One can choose such a $b$
if their union is not closed under doubling. Use the seven rows of
this component only. Their slopes use no other frequencies by the
lemma. The signed readout $V$ to the four coordinates $\pm a,\pm b$
has rank four, and $K=\ker V$ has dimension three. In the notation
of Fourier columns $X_j,Y_j$ on these rows, $V(X_jY_k)=\delta_{jk}e_j$,
where $e_j$ now denotes an output vector. Thus every unmatched
product belongs to $K$. Each row has two nonzero slopes by (4),
so $K$ restricts nontrivially to each row by conjugacy.

Write $x=X_a,y=X_b,u=Y_a,v=Y_b$. The two marginal columns at $2b$
must lie in $K$. The left column is
$$
M=y^2+\sum_{\substack{j+k=2b\\j\ne k}}X_jX_k,\qquad j,k\in\{\pm a,\pm b\},
$$
and the right column $N$ is analogous. There is no offset at this
frequency. The only equal-index term is $y^2$ since doubling is
invertible. Each distinct-index term must involve $-b$ and one
of $\pm a$. Indeed an index $b$ forces the other to be $b$,
and opposite labels give zero frequency. This argument includes
the possibility that there are no such terms.

We give the extension of the [E019 pairing argument](../E019-split/PROOF.md)
since it is important that no special congruence at seven be needed.
We use the following local fact proved under “A local obstruction on
at most four rows” in that paper. On a tight support of at most four
rows for one pair, if one side is pure at that pair then its squared
coefficient cannot be killed by the pair's readout. The proof uses
only the matched and unmatched products, the two ranks, nonzero
readout on the support and nonzero slopes. In particular the cubic
and the separate case with two equal directions are independent
of the modulus. For a pure side its squared coefficient is the
doubled marginal since the pair is nonfixed.

Suppose $y$ has nonempty zero set $Z$, with complement $T$. The
right row span on $T$ contains both forms at pair $b$ by taking a
left input in that plane in the interaction identity. If its rank
is $l$, the products $yY_j$ for $j\ne b$ span $l-1$ dimensions
of $K$ vanishing on $Z$. This uses that the column at $b$ is
independent of the other signed columns on $T$ by the coordinate
inclusion. Hence $l\ne4$.

If $l=2$, the right slopes on $T$ are pure at $b$ and the left
slopes on $Z$ pure at $a$. Both sets have at least three rows
by restriction to the corresponding multiplication planes.
If $|Z|=3$, the projected pair-$a$ tensors there are independent
since the multiplication needs three products. No other row
contributes to that projection, so the output at $b$ vanishes
on $Z$. Its support within $T$ of size at most four has a pure
right side, violating the local fact. If $|T|=3$, interchange the
sets, pairs and input sides. Output $a$ vanishes on $T$ and has
a pure left side on $Z$, again impossible. Here the argument uses
the original single-input cancellation at $2a$ on the pure side
of the output support, whether or not $2a$ is in the two pairs.

For $l=3$, $K|_Z$ has dimension one, with a real generator nonzero
on every row of $Z$. Also $|Z|\ge2$, since a nonzero real right
input in plane $a$ annihilates the right slopes on $T$ and has
multiplication rank two. If $v$ is nonzero somewhere on $Z$ then
the four real products of the components of $x,v$ on $Z$ are all
multiples of this generator and some is nonzero. The row tensors of
these two coefficients are nonzero and proportional, so $x$ has
fixed direction. Since $x\bar u$ is a multiple of the generator,
$xu=(x/\bar x)\overline{x\bar u}$ is too. All row tensors on $Z$
would be proportional, contrary to independence. Thus $v$ vanishes
on $Z$.

Exchanging sides gives identical zero sets for $y,v$, possibly
empty. In the nonempty case both ranks on $T$ are three and $x,u$
each have a fixed direction there wherever nonzero. On $Z$ the
tensors are pure at $a$ with rank at most three since $x\bar u$
spans just one real dimension and $xu$ at most two. If there are
three rows there, their independent tensors span the two target
directions at $a$. In fact the real tensor coordinates $(xu,x\bar u)$
give the two matched and two unmatched coordinates by an invertible
real change of basis. Projecting the row span to the unmatched
coordinates has rank one, so its kernel is the full matched plane.
Independence on the seven rows would then force output $a$ to use
only those three, impossible for the doubled marginal. This leaves
two rows in $Z$. Together with the at most one projected pair-$a$
tensor direction on $T$ they must give three independent directions
by the lower bound for multiplication. Output $b$ therefore vanishes
on $Z$.

In either case take $T$ to be the common nonzero set. Let $X_0,Y_0$
be the spans of the columns omitting signed label $b$. Then
$$
\{h\in K:h|_Z=0\}=yY_0=vX_0
$$
by inclusion and dimension, three if $Z$ is empty and two otherwise.
Both $M,N$ vanish on $Z$ by the description of the possible cross
terms. Hence on $T$, $M/y$ and $N/v$ belong to the respective
restrictions of $Y_0,X_0$. Their pairing with weights $V_b$ is zero.

On the support of $V_b$ each cross term $X_jX_k/y$ is orthogonal
under those weights to every $Y_l$. Indeed choose one of $j,k$
different from $l$, say $k$. Then $X_kY_l$ belongs to $K$.
Choose $k=-b$ whenever $l\ne-b$ so it vanishes on $Z$. When
$l=-b$ the factor $Y_l$ vanishes there. Thus division by $y$ on
$T$ gives a member of $Y_0|_T$, whose pairing with $X_j$ vanishes
since $j\ne b$. Tightness of the support makes this annihilator of
the right columns precisely the restriction of $X_0$. Its dimension
is the left rank minus one and it contains that subspace of the same
dimension by the coordinate inclusion. The analogous assertion holds
for the right cross terms. Thus $M/y$ is $y$ plus a member of $X_0$
on the support and $N/v$ is $v$ plus a member of $Y_0$. Their pairing
is one by the interaction identity, a contradiction.

This excludes equality in (1) under the stated hypotheses and gives
the additional neuron. There is no claim that this new integer lower
bound is attained.

## 5. Controls and comparisons

The last column is an actual width from [E015](../E015-signed/PROOF.md),
$2p-1-\mathbf1_{3\mid p}-\mathbf1_{5\mid p}$. It gives an upper bound
on the unrestricted minimum. The middle column applies the extra
neuron only when both conditions hold.

| Modulus | Pairs | Bound (1) | With the extra case | Constructed width |
|---:|---:|---:|---:|---:|
| 3 | 1 | 4 | 4 | 4 |
| 5 | 2 | 8 | 8 | 8 |
| 7 | 3 | 12 | 12 | 13 |
| 9 | 4 | 15 | 15 | 16 |
| 11 | 5 | 19 | 19 | 21 |
| 13 | 6 | 22 | 23 | 25 |
| 15 | 7 | 25 | 25 | 27 |
| 25 | 12 | 43 | 43 | 48 |

At three, an order-three pair is fixed. An offset can cancel its
own doubled harmonic in the [four-unit example](../E003-seven/PROOF.md).
At five a two-cycle of doubling is present. The
[eight-unit example](../E002-eight/PROOF.md) has two readout pairs
sharing three rows, and doubling either pair stays inside the group.
The missing-frequency argument of Section 4 cannot be applied.
At seven (1) recovers [E016](../E016-deficit/PROOF.md) by a second
count. At nine and fifteen fixed pairs matter, and at twenty-five a
two-cycle survives even though most pairs are in a longer cycle.

For interpretation, a large connected group of frequency pairs in an
independent interaction basis leaves room to save at most one neuron
relative to four per pair. Some original rows may have disappeared
or received different readout coefficients during the change of basis.
A claim about actual neuron supports requires a separate independence
argument, as in the conditional [rank test at seven](../E020-ranks/PROOF.md).
