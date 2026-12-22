# When can a cycle save an affine square?

This paper audit checks the exploratory proof in `.proof-cache/cyclic-rank.md`,
which was available before E010 was registered. It restates the rank
bound from [E008](../E008-cycle-three/PROOF.md) and expands the two-cycle
identity from [E002](../E002-eight/PROOF.md). The argument below is
self-contained. No formal verification or priority claim is made.

## Theorem

For $d\ge2$ index coordinates cyclically, so $u_{d+1}=u_1$. Fix real
weights $\lambda_1,\ldots,\lambda_d$, all nonzero. Let $r$ be the
least number of real affine squares whose real linear span together
with the constant function $1$ contains all the polynomials
$$
f_i(u)=u_i^2+\lambda_i u_{i+1},\qquad u\in\mathbb R^d.
$$
Then
$$
r=\begin{cases}
3 & d=2,\\
2d & d\ge3.
\end{cases}
$$
Every affine form may use every input. Each output has its own linear
readout and constant. The conclusion concerns how many squares are
needed, leaving the shape of optimal representations open.

## A construction and a lower bound

For each coordinate take $p_i^\pm=(u_i\pm1)^2$. Expanding gives
$$
u_i^2=\tfrac12(p_i^++p_i^-)-1,\qquad
u_i=\tfrac14(p_i^+-p_i^-).
$$
Thus $2d$ squares suffice, whatever the signs of the weights.

Write a representation with $n$ squares as
$$
f(u)=q+\sum_{a=1}^n c_a(x_a u+t_a/2)^2.
$$
Here $u,q,c_a$ are columns of length $d$. Put the slope rows $x_a$ in
an $n\times d$ matrix $X$, the readout columns $c_a$ in a $d\times n$
matrix $C$, and the doubled offsets in a column $t$. Write $D_v$ for
the diagonal matrix with entries $v$, and $(Lu)_i=\lambda_i u_{i+1}$.
Taking the Jacobian with respect to $u$ and evaluating at $u=y/2$ gives
$$
C D_{Xy+t}X=D_y+L \quad\text{for every } y\in\mathbb R^d. \tag{1}
$$
At $y=0$, $C D_t X=L$ is invertible because the shift permutes the
coordinates and multiplies each by a nonzero number. In particular
$X$ has rank $d$.

Choose **any** basis $B$ of $d$ rows of $X$ and take its complementary
index set $U$. Subscripts select rows of $X$, columns of $C$, or entries
of a vector in the same order. Setting $y_B=-X_B^{-1}t_B$ makes the
$B$ terms vanish in (1), leaving
$$
M_B:=D_{y_B}+L=C_U D_{X_U y_B+t_U} X_U. \tag{2}
$$
Its rank is at most $n-d$. For any $y$, a vector $v$ in the kernel of
$D_y+L$ satisfies
$$
\lambda_i v_{i+1}=-y_i v_i.
$$
A single coordinate determines the rest by going around the cycle.
Hence the kernel has dimension at most one, and every nonzero member
has all coordinates nonzero. This uses division only by $\lambda_i$.
In particular $\operatorname{rank}M_B\ge d-1$ and $n\ge2d-1$.

## What equality forces on the rows

Suppose $n=2d-1$. The lower bound already excludes smaller $n$. The
argument below also covers any shorter list padded with zero slopes and
zero readout columns, since padding preserves (1). We assume no
independence beyond our chosen basis.

Since $|U|=d-1$, both bounds in (2) are equalities. Each of $X_U,C_U$
has rank $d-1$. The inclusion $\ker X_U\subseteq\ker M_B$ is an equality
because both have dimension one. Choose a nonzero generator $r_B$ of
this kernel. All its coordinates are nonzero.

Subtract (1) at zero from (1) at $z$ and apply to $r_B$. For every $z$,
$$
D_{r_B}z=D_z r_B=C D_{Xz}X r_B
             =C_B D_{X_B r_B} X_B z.
$$
The $U$ terms vanish because $X_U r_B=0$. Thus
$$
C_B D_{X_B r_B} X_B=D_{r_B}. \tag{3}
$$
Since the right side is invertible, $C_B$ is invertible and $x_b r_B$
is nonzero for each $b\in B$.

Two applications of the same argument give the required exchange.

1. Every row in $U$ annihilates $r_B$. Those $d-1$ rows are independent,
   so adjoining any $b\in B$ gives a basis $B'=U\cup\{b\}$.
2. Fix any $a\in U$. Use the first conclusion **with $B'$ as the starting
   basis**. Its complement is $B\setminus\{b\}$ and $a$ is in $B'$.
   Adjoining $a$ to this complement gives the basis
   $(B\setminus\{b\})\cup\{a\}$. This application uses the generator
   for $B'$, which need not equal $r_B$.

For any desired $d$-element subset, successively remove an index outside
it and insert a missing index. Each exchange increases the intersection
by one. Therefore every $d$ rows of $X$ are a basis. Applying (3) to
each such set also gives independence of every $d$ columns of $C$.
In particular zero, repeated or proportional rows and zero readout
columns cannot occur at equality, including any introduced by padding.

## One common diagonal rescaling

Inverting the factors in (3) yields
$$
X_B D_{r_B}^{-1} C_B = D_{X_B r_B}^{-1}. \tag{4}
$$
Thus entries with distinct row and column indices on the left vanish.
To compare any two distinct indices $j,k$, choose a set $H$ of $d-1$
indices avoiding both. This is possible because $2d-3\ge d-1$.
For $a\in\{j,k\}$ write $B_a=H\cup\{a\}$ and $s_a=r_{B_a}$.
Using the row and the column indexed by $a$ in (4) gives both
$$
(x_aD_{s_a}^{-1})C_H=0,\qquad
X_H(D_{s_a}^{-1}c_a)=0. \tag{5}
$$

Here is a check on the two kernels in (5). The complement $H^c$ is a
basis by the exchange argument. Use (2) with $B=H^c$ and $U=H$. Then
$X_H$ and $C_H$ each have rank $d-1$. The right kernel of $X_H$ equals
that of $M_{H^c}$, and the left kernel of $C_H$ equals that of $M_{H^c}$.
In each case the factorization gives inclusion and both dimensions are
one. The right kernel has a generator with all coordinates nonzero by
the forward recurrence. A row $w$ in the left kernel satisfies
$$
\lambda_{i-1}w_{i-1}=-(y_{H^c})_i w_i.
$$
The backward recurrence gives the same property for the left kernel.

Both vectors in (5) are nonzero because $x_a,c_a$ are nonzero and
$D_{s_a}$ is invertible. The kernel check now shows that every coordinate
of $x_a$ and $c_a$ is nonzero. One can also check the slope assertion
directly from (5). The two rows there are proportional for any $j,k$,
so their original slopes have identical sets of zero coordinates.
A common zero coordinate would contradict $\operatorname{rank}X=d$.

By one-dimensionality, there are nonzero real numbers $\alpha,\beta$
such that, coordinatewise,
$$
\frac{x_j^\top}{s_j}=\alpha\frac{x_k^\top}{s_k},\qquad
\frac{c_j}{s_j}=\beta\frac{c_k}{s_k}.
$$
Dividing the second identity by the first cancels both generators.
We obtain $c_j/x_j^\top=(\beta/\alpha)c_k/x_k^\top$. Fix $k$ once
and put $\delta=c_k/x_k^\top$. It has no zero coordinate. For every
$j$ there is a nonzero scalar $\omega_j$ with
$c_j=\omega_j D_\delta x_j^\top$, taking $\omega_k=1$. Hence
$$
C=D_\delta X^\top D_\omega,\qquad
D_\delta^{-1}L=X^\top D_\omega D_t X. \tag{6}
$$
The last equality uses (1) at zero. Its right side is symmetric because
the middle product is diagonal, even when some entries are negative
or zero. For $d\ge3$ the left side has entry $\lambda_1/\delta_1\ne0$
at $(1,2)$ and zero at $(2,1)$. This contradiction rules out $2d-1$.
The paired construction gives $r=2d$, so the saving $2d-r$ is zero.

## Controls at the boundaries

**Two nonzero weights.** At $d=2$ the reverse edge exists. Indeed,
$D_{(\lambda_1,\lambda_2)}^{-1}L$ is the symmetric swap matrix. To see
that three squares suffice, let $h_1$ be the real cube root of
$\lambda_2\lambda_1^2$ and take $h_2=-h_1^2/\lambda_1$. Both are real
and nonzero for either sign of either weight. They obey
$\lambda_1 h_2=-h_1^2$ and $h_2^2=\lambda_2 h_1$. Set $u_i=h_i v_i$.
The two desired outputs are
$$
f_1=h_1^2(v_1^2-v_2),\qquad f_2=h_2^2(v_2^2+v_1).
$$
For $s\in\{1,-2,1/2\}$ set $b_s=s^2/2+s/4$ and
$q_s=(v_1+s v_2+b_s)^2$. Expansion gives
$$
q_s-b_s^2=(v_1^2-v_2)+s(2v_1v_2+v_1/2+5v_2/2)+s^2(v_2^2+v_1).
$$
The coefficient of $v_2$ agrees because
$s^3+s^2/2-5s/2+1=(s-1)(s+2)(s-1/2)$ vanishes at each chosen $s$.
A quadratic polynomial in $s$ is determined linearly by its values at
these three distinct points. Extract its constant and quadratic
coefficients, then multiply the former by $h_1^2$ and the latter by
$h_2^2$. Substitution of $v_i=u_i/h_i$ gives $u_1^2+\lambda_1u_2$
and $u_2^2+\lambda_2u_1$ respectively. The three $q_s$ are affine
squares of the original variables. The lower bound gives $r=3$.

**Deleted edge.** For $d\ge3$ change just $\lambda_d$ to zero. The
linear term in $u_1$ disappears and $f_d=u_d^2$. Use the single
square $u_1^2$ together with both $p_i^\pm$ for $2\le i\le d$.
These give every square and every remaining linear term, saving one
square relative to the paired construction. This proves only an upper
bound of $1+2(d-1)=2d-1$ in this case. The matrix $L$ is now singular
and the cyclic recurrence cannot divide by the deleted weight.

## Interpretation

In a layer whose squared affine units must supply these polynomials
on all of $\mathbb R^d$, arbitrary mixing cannot save even one unit for
a longer cycle. Applying this obstruction to a finite set of inputs
would require a separate argument forcing the polynomial identities.
The theorem gives no unrestricted neural network width bound.
