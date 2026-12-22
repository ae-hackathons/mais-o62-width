# The sharp cost of mixing at width eight

**Paper theorem.** Every exact width-eight quadratic adder modulo five
has at least three active neurons whose two input tables each contain
both nonconstant frequency pairs. Three are sufficient. The eight
neurons are real squared sums of two arbitrary real lookup tables,
one per input, with a real linear readout and no free bias. The output
must equal the full one-hot vector at every input pair.

The argument audits an exploratory sketch. It rederives the zero case
using the direction argument from [E009](../E009-common/PROOF.md)
without assuming its conclusion. The new count has no Lean verification.

## Four kinds of row

Fix a primitive fifth root $\omega$. The Fourier expansion of the
preactivation of neuron $j$ is
$$
t_j+2\Re(x_j\omega^a+y_j\omega^{2a}+u_j\omega^b+v_j\omega^{2b}).
$$
Both means are in $t_j$. An active neuron contributes a nonzero term at
some input and output coordinate. The [unrestricted minimum](../E005-minimum/Minimum.lean)
implies every neuron is active, and no two squared activations are
proportional, since then we could combine their readout columns.

Let $V:\mathbb R^8\to\mathbb R^5$ be the readout. The targets span
$\mathbb R^5$, so $K=\ker V$ has dimension three. A complex column
denotes its two real component columns. Products are rowwise. Write
$$
h=xu,\quad g=yv,\quad p=x\bar u,\quad q=y\bar v,\quad
D=x\otimes v,\quad E=y\otimes u.
$$
A tensor means the four real columns formed by taking one real
component of each factor. At output $c$, compare to
$\frac15\sum_{k=0}^4\omega^{k(a+b-c)}$. The coefficients at $(1,1)$
and $(2,2)$ give $Vh=(\omega^{-c}/10)_c$ and
$Vg=(\omega^{-2c}/10)_c$. The four real images are independent by
character orthogonality. The coefficients at $(1,-1),(2,-2)$ put
$p,q$ in $K$. The pairs $(1,\pm2)$ give $xv,x\bar v$ in the kernel,
hence all components of $D$ by addition and subtraction. The pairs
$(2,\pm1)$ give the same for $E$. Thus
$$
H=K+\operatorname{span}_{\mathbb R}(\Re h,\Im h,\Re g,\Im g)
\quad\text{has dimension seven}.
$$

Every nonconstant marginal coefficient of the squared activations lies
in $K$, by averaging the output over the other input. Denote the left
and right marginal columns by $L_k,R_k$. On a row with left pair $k$
alone, with coefficient $z$, the entries of $L_k,L_{2k}$ are $2tz,z^2$.
These formulas follow by squaring, and also hold on the right. With
a constant side its nonconstant marginal coefficients are all zero.

Define $A=\{h\ne0\}$, $B=\{g\ne0\}$, and partition the rows into
$$
S=A\cap B,\quad I=A\setminus B,\quad J=B\setminus A,\quad
F=(A\cup B)^c.
$$
The common mixed rows are exactly $S$. Both tensors are nonzero on
each row of $S$. Elsewhere their supports are disjoint. Take real
projections $r$ of $p$ and $s$ of $q$ with supports exactly $A$ and
$B$, possible by avoiding finitely many directions. Each support has
at least three rows because $r,\Re h,\Im h$ are independent by applying
$V$, and likewise for $s,\Re g,\Im g$.

Assume $|S|\le2$. Then $I,J$ are nonempty and $r,s$ are independent.
Write $K|_T$ for the image under restriction to coordinates in $T$.
Since $s$ vanishes on $I$, $r$ on $J$, and both on $F$,
$$
1\le\dim K|_I,\dim K|_J\le2,\qquad
\dim H|_F=\dim K|_F\le1. \tag{1}
$$
The supports of $r,s$ may overlap on $S$.

On any subset of $A$ where $x$ has a fixed real direction, the identity
$h=(x/\bar x)\bar p$ makes $h$ a fixed multiple of $\bar p$. A fixed
direction of $u$ gives $h=(u/\bar u)p$. Neither direction can be
fixed throughout $A$, since this would put $h$ in $K$. The analogous
statements hold for $y,v$ on $B$. Proportional nonzero real rank-one
tensors fix each factor's direction, by their row and column spaces.

## If there are one or two common rows

For this section $S$ is nonempty. We show that $\dim H|_I\le2$.

* If $\dim K|_I=1$, all its columns are multiples of $r|_I$. Any
  occurrence of $D$ on $I$ forces proportional nonzero row tensors
  throughout $I$, fixing the direction of $x$. An occurrence of $E$
  instead fixes the direction of $u$. In either case $h$ is in the
  restricted kernel in real components and $g=0$, giving $\dim H|_I=1$.
  If neither occurs, $y=v=0$ on $I$, so $L_2=x^2$ is a complex multiple
  of $r$ there. The $x$ lie in at most two real directions, since each
  ratio of their squares is real. On each direction class $h$ is a
  multiple of $r$, giving $\dim H|_I\le2$.
* If $\dim K|_I=2$, the kernel vectors vanishing on $I$ are precisely
  the multiples of $s$. Were $D$ absent there, every coordinate of $D$
  would be a global multiple of $s$. Since $D$ occurs on $S$, its row
  tensors would be nonzero and proportional throughout $B$, fixing the
  direction of $v$ on $B$. This is impossible. Absence of $E$ similarly
  fixes the direction of $y$ on $B$. Thus both occur on $I$. Their
  coordinate spans have disjoint supports, so each has dimension one
  and together they span $K|_I$. The two supports cover $I$ since $r$
  never vanishes there. On the $D$ part, $x$ has a fixed direction.
  On the $E$ part, $u$ has a fixed direction. Each part sees just one
  dimension of $K$ and the same is true of $H$ by the identities for
  $h$. Hence $\dim H|_I\le2$.

Interchange the frequency pairs and interchange $D,E$ for the proof on
$J$, using $L_4=y^2$ in the pure case. We obtain $\dim H|_J\le2$ with
the same case-specific conclusions. Restriction to all four parts
together is injective. Consequently
$$
7=\dim H\le |S|+\dim H|_I+\dim H|_J+\dim H|_F\le 2+2+2+1=7.
$$
This excludes one common row. With two, equality is necessary throughout.

Choose $f\in F$ with nonzero evaluation on $K$. The kernel of that
evaluation inside $K$ is exactly $\operatorname{span}(r,s)$. At least
one of $D,E$ vanishes at $f$. Call it $T$. Each of its coordinates
belongs to $\operatorname{span}(r,s)$. Thus on $I$ it is either absent
or nonzero everywhere, and likewise on $J$. This rules out rank two
of either restricted kernel, since there the tensors partition the
block into two nonempty parts.

So both restricted kernels have rank one, while both restrictions of
$H$ have rank two. The first case above forces both tensors to vanish on
both $I$ and $J$. A vector in $\operatorname{span}(r,s)$ vanishing on
both nonempty exclusive sets is zero. Thus $T$ is zero everywhere,
contradicting its presence on $S$.

## If there are zero common rows

Here $I=A,J=B$. The preceding use of nonempty $S$ needs a replacement.
First, if $p=\delta r$ globally, then $x,u$ each have at least three
real directions on $A$. Otherwise the fixed-direction identities split
$A$ into at most two classes on which $h$ is a multiple of $r$.
This contradicts independence of $r,\Re h,\Im h$. In particular $x^2$
and $u^2$ each have two independent real columns there. The corresponding
implication holds for $q$ on $B$.

Rank one of $K|_A$ would imply $p=\delta r$ globally by support.
An occurrence of either tensor on $A$ would fix one direction there.
In their absence $L_2=x^2$ would already give rank two. Hence the
restricted rank is two. The same proof uses $L_4$ on $B$. Since the
kernel vectors vanishing on $B$ are now exactly the multiples of $r$,
and conversely, $p=\delta r$ and $q=\epsilon s$ globally. The direction
counts apply on both blocks.

Any nonzero tensor must occur on both $A,B$. Absence on one makes all
its columns multiples of the supported kernel vector on the other and
fixes a direction there. If both occur they partition $A$ into two
nonempty supports as in the preceding rank-two case. They would give
$\dim H|_A\le2$, contradicting the three independent columns supported
on $A$. Swap inputs if needed so $E=0$, including the possibility that
both vanish. Thus $y=0$ on $A$ and $u=0$ on $B$.

The real components of $L_2$ form a basis of $K|_{A\cup F}$, since
they equal $x^2$ on $A$ and $s$ vanishes on $A\cup F$. If $D\ne0$,
choose a real functional $\ell$ nonzero on some $v_j$ in $A$. The
column $x\ell(v)$ is a real-linear function of $L_2$ on $A\cup F$,
nonzero somewhere on $A$. If $D=0$, use $L_1=2tx$ on $A$ instead.
It cannot vanish on $A$ since $L_1=\bar y^2$ has rank two on $B$
in that case and the kernel vanishing on $A$ has dimension one.

Thus for a nonzero real-linear map $T$ we have $T(x_j^2)$ parallel
to $x_j$ for all $j\in A$. There can be at most three directions by
[the cubic lemma](../E004-mixing/Cubic.lean), since
$\Im(T(z^2)\bar z)$ is a homogeneous cubic. A row in $F$ with both
tables nonconstant must have $x,v\ne0$ and $y=u=0$. It would obey the
same relation using $x\ell(v)$, since $L_2=x^2$ there. It supplies a
fourth direction, as $r$ is a real-linear function of $L_2$ on
$A\cup F$ and vanishes on $F$ alone within this set. This is impossible.

Repeated $x$ directions on $A$ are impossible too. If $x_j=b x_i$
for nonzero real $b$, the basis $L_2$ forces every kernel entry to
scale by $b^2$. Applying this to $p,D,L_1$ forces $u,v,t$ to scale
by $b$, so the squares would be proportional. Thus $|A|=3$. On
$B\cup F$ the corresponding basis is $R_4$, equal to $v^2$ on $B$.
Use $v\ell(x)$ when $D\ne0$, choosing the functional on $B$, or use
$R_2=2tv$ on $B$ when $D=0$ since then $R_2=u^2$ on $A$. The same
cubic and the scaling of $q,D,R_2$ give $|B|=3$.

Both remaining rows have a constant side. Its associated basis $L_2$
or $R_4$ vanishes on that row, so every kernel column does also. Since
the squared activation depends on at most one input and all nonconstant
marginals vanish there, it is constant. The two constant squares can
be merged, contradicting minimality. This excludes zero common rows.

## Attainment and boundary control

The [eight-unit circuit](../E002-eight/PROOF.md) has one paid constant,
four pure units and three mixed units. On each side of each mixed unit
the nonconstant part is $C_1-S_1+b(C_2-S_2)$ for $b=1,-2,1/2$.
All three are common mixed neurons, active by minimality. Its exact
fit is [verified in Lean](../E002-eight/Eight.lean). This attains the
lower bound.

The [nine-unit control](../E007-sides/Nine.lean) has a paid constant
and four pure squares at each frequency. All nine are pure, so the
common count is zero. This shows that the width condition matters.
The theorem determines a minimum count, leaving the possible counts
above three and the classification of optimal solutions open.
