# One neuron must mix both inputs

**Paper theorem.** Suppose eight real neurons compute one-hot addition
modulo five exactly, with arbitrary lookup tables and real linear
readout, with no free bias. Then at least one active neuron has **both**
nonconstant Fourier pairs in **each** of its two tables. Equivalently,
zero such fits have disjoint sets of left-mixed and right-mixed neurons.
The activation is $(U_j(a)+W_j(b))^2$. An active neuron contributes
a nonzero term to some output coordinate on some input pair.

The [Lean theorem in E007](../E007-sides/BothSides.lean) provides
separate witnesses. To get a common index we will compare two different
kinds of interaction between frequencies. This note audits an exploratory
proof sketched before registration. The new implication is on paper.

## Fourier equations

Let $\omega$ be a primitive fifth root of unity. Write the preactivation
of neuron $j$ as
$$
t_j+2\Re(x_j\omega^a+y_j\omega^{2a}+u_j\omega^b+v_j\omega^{2b}).
$$
Here $t_j$ includes both means. The five characters form a basis by the
finite geometric sum, so this describes every real table. Let $V$ be
the readout from $\mathbb R^8$ to $\mathbb R^5$. All five standard
basis vectors occur as outputs, so $K=\ker V$ has dimension three.
By [width minimality](../E005-minimum/Minimum.lean) every neuron is
active. No two squared activations are proportional, since then we
could merge their output columns and delete one neuron.

Complex columns below stand for their two real component columns and
products are taken row by row. A tensor such as $x\otimes v$ denotes
the four real columns formed by multiplying one real component from
each factor. All dimensions are real.

The target at output coordinate $c$ is
$\frac15\sum_{k=0}^4\omega^{k(a+b-c)}$. Comparing coefficients gives
$$
V(xu)=\tfrac1{10}(\omega^{-c})_c,\qquad
V(yv)=\tfrac1{10}(\omega^{-2c})_c,\qquad
x\bar u,\ y\bar v,\ D=x\otimes v,\ E=y\otimes u\ \in K.
$$
In particular both desired products have two independent images.
For $D$, the signs $(1,2),(1,-2)$ give $xv,x\bar v$ in the complexified
kernel. Taking sums and differences of their real and imaginary parts
gives the four real columns. For $E$ use $(2,1),(2,-1)$. These equations
also account for the conjugate frequencies.

For $k\ne0$, let $L_k$ and $R_k$ be the frequency-$k$ columns of the
squared activations averaged over $b$ and over $a$, respectively. These
too lie in $K$ since the target averages are constant. Wherever the
left table has just frequency pair $k$ with coefficient $z$, the
entries at $k,2k$ are $2tz,z^2$. The corresponding identities hold
on the right. For a constant side every nonconstant marginal on that
side vanishes. We use these formulas only on rows where they apply.

## What disjoint mixing would force

Assume there is no common mixed neuron. Define
$$
A=\{j:x_j u_j\ne0\},\quad B=\{j:y_j v_j\ne0\},\quad
F=\{1,\ldots,8\}\setminus(A\cup B).
$$
Then $A,B$ are disjoint, and the supports of $D,E$ are disjoint.
Take real projections of $x\bar u,y\bar v$ giving kernel vectors
$r_A,r_B$ supported exactly on $A,B$ respectively. Such a projection
avoids finitely many forbidden directions. Both blocks are nonempty.
For an index set $I$, let $K|_I$ denote the **image** of $K$ under
coordinate restriction. The subspace of $K$ vanishing on $I$ has
dimension $3-\dim(K|_I)$.

**Direction count.** If $x\bar u=\delta r_A$ for some complex $\delta$,
then $x$ has at least three distinct real directions on $A$. Indeed
$$
x_j u_j/r_{A,j}=\bar\delta\,x_j/\bar x_j\quad(j\in A).
$$
If this ratio took at most two values, $r_A,\Re(xu),\Im(xu)$ would be
in the span of the two restrictions of $r_A$ to the corresponding
classes, extended by zero. Killing $r_A$ would leave image rank at most
one. The same count applies to $u$ by conjugation, and to $y,v$ under
the corresponding scalar condition on $B$. Three distinct directions
imply that the two real columns of the square are independent, since
at most two directions square into a single real line.

**Two-dimensional restrictions.** Since $r_B$ vanishes on $A$, we have
$\dim(K|_A)\le2$. If it were one, $x\bar u$ would be a scalar multiple
of $r_A$ globally by support. Any nonzero restriction of $D$ or $E$ to
$A$ would then have every coordinate column proportional to $r_A|_A$.
Its row tensors would be nonzero and proportional on all of $A$.
That fixes one direction for $x$ or $u$, contradicting the count. If
neither tensor occurs there, then $y=v=0$ on $A$, so $L_2=x^2$ on
$A$ already has rank two. This proves $\dim(K|_A)=2$. On $B$ use
$r_A$ and $L_4=y^2$ in the same argument to get $\dim(K|_B)=2$.

Thus the kernel vectors vanishing on $B$ are exactly the multiples of
$r_A$, and conversely. Both scalar conditions in the direction count
now hold. The restrictions to $A\cup F$ and $B\cup F$ still have
dimension two, since $r_B$ and $r_A$ respectively vanish there.

**Which interactions survive?** If $D$ is nonzero it occurs on both
$A$ and $B$. For example, if absent on $B$, all its coordinate columns
are globally multiples of $r_A$. Proportional nonzero tensors would
force one $x$ direction on $A$. Absence on $A$ likewise forces one $v$
direction on $B$. The same holds for $E$ with the other factors.

Both tensors cannot be nonzero. On $A$ their coordinate spans would
have disjoint supports and hence each have dimension one, together
spanning $K|_A$. Their supports then cover $A$, since $r_A$ never
vanishes there. On the $D$ rows the $x$ directions coincide. On the
$E$ rows the $u$ directions coincide, which also fixes the $x$ direction
by $x\bar u=\delta r_A$. This gives at most two directions on $A$.

Swap the inputs if necessary so $E=0$. Then $y=0$ on $A$ and $u=0$
on $B$. A row of $F$ with two nonconstant sides must have $x,v\ne0$
and $y=u=0$. Call such a row a mismatch.

## The cubic forces each block to have just three rows

On $A\cup F$ the real columns of $L_2$ form a basis of the restricted
kernel, because their restriction to $A$ is $x^2$ of rank two.
If $D\ne0$, choose a real functional $\ell$ nonzero on some $v_j$ in
$A$. The two columns of $x\ell(v)$ belong to $K$. Hence there is a
nonzero real-linear map $T:\mathbb C\to\mathbb C$ with
$$
x_j\ell(v_j)=T(x_j^2)
$$
on $A$ and on every mismatch, where $L_2=x^2$ in both cases.
If $D=0$ there are no mismatches. Use $L_1=2tx$ on $A$ instead.
This column cannot vanish throughout $A$, since its restriction to
$B$ is $\bar y^2$ of rank two (here $D=0$ forces $x=0$ on $B$), while
the kernel vanishing on $A$ is a line.

In each case $T(z^2)$ is parallel to $z$ on all the specified directions.
The homogeneous cubic $\Im(T(z^2)\bar z)$ cannot vanish on four distinct
real directions unless $T=0$, by [the cubic lemma](../E004-mixing/Cubic.lean).
Thus $A$ has exactly three directions. A mismatch would give a fourth.
Indeed $r_A$ is a fixed real-linear function of $L_2$ on $A\cup F$,
zero at a mismatch and nonzero throughout $A$. Equal directions of $x$
would give proportional $L_2$ there. This excludes every mismatch.

Repeated directions in $A$ are also impossible. If $x_j=s x_i$ for
real $s\ne0$, the basis $L_2$ forces every kernel entry at $j$ to be
$s^2$ times its entry at $i$. Applying this to $x\bar u$, $D$ and $2tx$
makes $u,v,t$ scale by $s$ as well. The two squared activations would be
proportional. Hence $|A|=3$.

On $B\cup F$ the basis is $R_4$, equal to $v^2$ on $B$. If $D\ne0$
contract $D$ against a real functional nonzero on some $x_j$ in $B$,
obtaining $v\ell(x)$. Otherwise use $R_2=2tv$ on $B$, nonzero there
because $R_2=u^2$ has rank two on $A$ when $D=0$. The same cubic bounds
the number of $v$ directions, and $y\bar v,D,2tv$ rule out repeats.
Hence $|B|=3$.

## The remaining two rows and the controls

Each of the two rows in $F$ has a constant side. If the left side is
constant then $L_2$ vanishes there. If the right is constant then $R_4$
vanishes there. Either basis forces every kernel column to vanish at
that row, including every nonconstant marginal. Its squared activation
is a function of at most one input, so this makes it constant. Two
constant squares can be merged, contradicting minimality.

For a positive control the [eight-unit circuit](../E002-eight/PROOF.md)
has three common mixed neurons. Their two input tables each have the
form $C_1-S_1+s(C_2-S_2)$ up to offsets, with $s=1,-2,1/2$.
Conversely [the nine-unit circuit](../E007-sides/Nine.lean) has zero
common mixed neurons. At each pair its first two squares sum to
$2+2C_k(a+b)$ and its second two to $2+2S_k(a+b)$. A single paid
constant completes Fourier inversion. These controls show that the
width restriction matters.

The theorem guarantees at least one common index. It does not establish
that a single such neuron suffices, or that all three in the example are
necessary.
