# What every adder with both minima shares

**Paper theorem.** Let $G=\mathbb F_5^r$ with $r\ge1$ and $q=(5^r-1)/4$.
For all inputs $a,b\in G$ suppose that
$$
\sum_{j=1}^{1+7q} V_j Q_j(a,b)=e_{a+b},\qquad
Q_j(a,b)=(f_j(a)+g_j(b))^2 .
$$
The tables and output columns are real, with no free bias. A simultaneous
mixer is an active neuron whose two tables each contain at least two
nonconstant conjugate character pairs. Suppose there are at most $3q$
such neurons.

* Exactly one output column has nonzero coordinate sum. Its square is
  a positive constant. Its preactivation may change sign.
* The other neurons split by dual line. On each line there are three
  simultaneous mixers and four pure rows. For each of the two pairs,
  exactly two rows use just that pair on both sides, with nonzero
  coefficients on both sides and zero **sum** of table means. Their
  two directions are perpendicular on each side.
* On the three mixed rows the two orders of cross interaction have a
  common list of real multipliers. Each multiplier is nonzero. The
  precise factorization is in Section 3.

We use the [E024 paper theorem, Sections 2–4](../E024-vectors/PROOF.md)
as a premise, including independence of the projected interaction rows.
This is a retrospective audit of an equality argument suggested after E024.
The [scalar Lean theorem](../../../../proofs/Scope.lean) verifies the minimum
count. The necessity statements here are paper results. [Owen's earlier
examples](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6132277820)
also display the pure pairs and mixed triple.

## 1. What survives a projection

Let $w_j$ be the sum of the entries of $V_j$. Then
$\sum_j w_jQ_j=1$. Choose **any** $e$ with $w_e\ne0$. Subtract the
total output times $V_e/w_e$ from the output. This discards column $e$
and changes only the readout of each remaining neuron. By E024, the
remaining interactions are independent and split into seven original
rows per dual line. Their centered input tables and projected output
characters stay on that line. All rows are active by minimum width.
At least three rows per line are simultaneous mixers, so equality holds
on each line and $e$ is not a simultaneous mixer. We know nothing yet
about the square of $e$.

Fix a line, identify its two nonconstant pairs with $1,2$ modulo five,
and write $\zeta=\exp(2\pi i/5)$. With $s,t$ the scalar projections of
$a,b$, the seven preactivations take the form
$$
\tau_j+2\Re(x_j\zeta^s+y_j\zeta^{2s}+u_j\zeta^t+v_j\zeta^{2t}).
$$
Here $\tau_j$ is the sum of the means. Write $V$ for the real readout
to the two output planes on this line. It gives both characters of
$s+t$ up to constants. For complex vectors below we take both real
component columns. Let
$$
h=xu,\quad k=yv,\quad p=x\bar u,\quad z=y\bar v,\qquad
D=x\otimes v,\quad E=y\otimes u,
$$
where operations are rowwise and the tensors use the two real
components of each complex number. By Fourier comparison as in
[E011](../E011-count/PROOF.md), the four columns of $h,k$ have independent
images. The columns of $p,z,D,E$ and all nonconstant one-input
coefficients of the squares lie in $K=\ker V$. Consequently
$$
\dim K=3,\qquad H=K+\operatorname{span}_{\mathbb R}(h,k)=\mathbb R^7 .
$$
In particular **every** restriction $H|_T$ has dimension $|T|$.
The projected output has just four real coordinates, so there is no
extra constraint from its constant part.

Let $A,B$ be the supports of $h,k$. Partition the seven indices into
$$
S=A\cap B,\quad I=A\setminus B,\quad J=B\setminus A,\quad
F=(A\cup B)^c .
$$
Precisely the three mixers are in $S$. Choose real component
combinations $r_A,r_B$ of $p,z$ with supports exactly $A,B$,
respectively, by avoiding finitely many forbidden directions.

We will use two elementary observations.

1. On any rows of $A$ with $x$ of fixed real direction,
   $h=(x/\bar x)\bar p$ with the factor constant. For $u$ of fixed
   direction use $h=(u/\bar u)p$. Thus neither direction can be
   fixed on all of $A$, **or even on all but one row of $A$**.
   Indeed subtract the indicated kernel column globally. The residual
   would be supported on at most one row, so its real components could
   have image rank at most one, whereas $Vh$ has rank two.
   The same holds for $y,v$ on $B$.
2. Nonzero proportional real rank-one tensors fix both factors'
   directions. In particular a nonzero tensor among $D,E$ cannot
   have all its columns in $\mathbb Rr_A$ or all in $\mathbb Rr_B$.
   That would fix one of the forbidden directions throughout the
   corresponding support. Both tensors are nonzero at every row in $S$.

## 2. The four remaining rows

We first bound the size of a nonempty $I$, allowing $J$ to be empty.
Since $r_B$ vanishes on $I$ and $r_A$ is nonzero there, $K|_I$ has
dimension one or two. On $I$, $x,u$ are nonzero and $yv=0$.

**Rank one.** If $D$ occurs anywhere on $I$, all its component
columns there are multiples of $r_A|_I$. Thus $x$ has fixed direction
throughout $I$. An occurrence of $E$ fixes $u$ instead. Either gives
$h|_I$ in the restricted kernel, while $k|_I=0$, so $|I|=1$.
Otherwise $y=v=0$ on $I$. The doubled left harmonic $x^2$ lies in
the restricted kernel, hence the $x_j$ lie in at most two real
directions, perpendicular if distinct. On each direction $h$ is a
complex multiple of $r_A$ by observation 1. Consequently $|I|\le2$.
If $|I|=2$, the $x$ directions are distinct since otherwise $H|_I$
would have rank one. The same argument with $u^2$ gives perpendicular
right directions. The left marginal at the original frequency is
$2\tau x$ there. It too is a complex multiple of the nowhere-zero
$r_A|_I$. Two distinct directions force that multiple to be zero.
Both offsets therefore vanish.

**Rank two.** The subspace of $K$ vanishing on $I$ is precisely
$\mathbb Rr_B$. Neither $D$ nor $E$ can vanish on $I$ by observation 2.
Their supports there are disjoint. Each has column rank one there,
and together they span $K|_I$. Their supports cover $I$ because
$r_A$ never vanishes there. On the $D$ part the $x$ direction is fixed,
and on the $E$ part the $u$ direction is fixed. On each part $K$
restricts to rank one and so does $H$, by observation 1. Each part
therefore consists of just one row.

The same analysis holds for $J$ upon swapping the pairs and exchanging
$D,E$. The doubled harmonic for the second pair is at $4=-1$,
so conjugation does not change the real ranks.

If both exclusive sets were empty then $|F|=4$, impossible since
$H|_F=K|_F$. Otherwise $r_A,r_B$ are independent, both vanish on $F$,
and $|F|\le1$. Since $|I|+|J|+|F|=4$ and each exclusive size is at
most two, both are nonempty and at least one has size two.

Suppose $F$ contains a row $f$. Evaluation there is nonzero on $K$
because $H|_F=K|_F$. Its kernel within $K$ is exactly
$\operatorname{span}(r_A,r_B)$. At least one of $D,E$ vanishes at $f$,
since simultaneous occurrence requires $f\in S$. Its columns belong
to that span. On an exclusive set of size two the tensor vanishes
somewhere in both rank cases above. One of the two coefficients in
the span must therefore vanish for every column. This contradicts
observation 2. Hence $F$ is empty and $|I|=|J|=2$.

Finally, suppose the restriction on $I$ has rank two. Choose $i\in I$
and $j\in J$ with $D_i=D_j=0$, possible by the two cases above.
Evaluation at these indices has rank two on $K$, as witnessed by
$r_A,r_B$. Thus all columns of $D$ lie in a common one-dimensional
subspace. This fixes the $x$ direction on $S$ and the one row of $I$
where $D$ occurs. That is all but one row of $A$, contradicting
observation 1. Exchanging pairs gives the same contradiction for
rank two on $J$. Both restrictions have rank one. This proves all
the pure-row assertions, including the separate offset condition.

## 3. The common multipliers

All columns of $D,E$ now vanish on $I\cup J$. The restriction of $K$
there has rank at least two by $r_A,r_B$ and at most two by the
rank-one restrictions. Its kernel is a single line. Choose a generator
$d$ of that line. Hence for fixed nonzero real tensors $D_0,E_0$,
$$
x_j\otimes v_j=d_j D_0,\qquad y_j\otimes u_j=d_j E_0
\qquad(j\in S).
$$
Every $d_j$ on $S$ is nonzero because both tensors are. Thus the
mixed rows use fixed directions for each of $x,y,u,v$. The list
$d$ is common to both orders on this line. It may vary across lines.

## 4. Why only one column can carry the sum

Let $T=\{j:w_j\ne0\}$. If $|T|\ge2$, every member survives some
allowed elimination and is itself eligible for elimination. It cannot
be a simultaneous mixer and must therefore be one of the pure rows
in Section 2, with zero combined mean. These are properties of its
original tables.

Write $P_j$ for the real tensor of its two centered tables.
Taking the interaction part of $\sum w_jQ_j=1$ gives
$\sum_{j\in T}w_jP_j=0$. Removing any one term leaves an independent
set by E024. Since different pairs occupy independent diagonal
blocks, this minimal dependence uses just one pair. Eliminating one
member leaves at most the two pure rows of this pair, so $|T|\le3$.
If there were three, eliminating each in turn would make their three
left directions pairwise perpendicular in a real plane, impossible.

For two members their nonzero tensors are proportional. Write the two
preactivations as $X(a)+Y(b)$ and $\alpha X(a)+\beta Y(b)$ with
nonconstant, centered, single-pair $X,Y$ and nonzero real scalars.
The doubled left and right marginal coefficients of the constant
sum give
$$
w_1+w_2\alpha^2=w_1+w_2\beta^2=0,
$$
since the pure squares have nonzero doubled harmonics. The interaction
also gives $w_1+w_2\alpha\beta=0$. The weighted sum of squares is
then identically zero, a contradiction. Hence $T=\{e\}$, and
$Q_e=1/w_e>0$.

## 5. Attainment and a sign control

In [E002](../E002-eight/PROOF.md) the pure rows use sine and cosine
on each pair with zero combined offsets. In its three mixed rows
$x=u=(1+i)/2$ and $y=v=b_j(1+i)/2$ in the convention of Section 1,
with $b=(1,-2,1/2)$. Both tensors use the same list $b$. The Fourier
readout of each nonconstant row has sum zero. The constant has sum
one. For $r=1$ this is already the whole circuit. Pulling back along
the $q$ surjective forms in [E024](../E024-vectors/PROOF.md) preserves
each coefficient and each mean. Inverse Fourier synthesis combines
all constants in one paid row. This gives $3q$ mixers, $4q$ pure
nonconstant rows and one constant square, including $18,24,1$ at
dimension two.

Replace the constant row's preactivation by $-1$ at $a=0$ and $+1$
otherwise, independent of $b$. Its square, readout, activity and
simultaneous mixer count are unchanged. This refutes the stronger
claim that the preactivation must be constant. Individual means on
a pure row are also free to shift by opposite amounts. No classification
is asserted for larger simultaneous mixer counts.
