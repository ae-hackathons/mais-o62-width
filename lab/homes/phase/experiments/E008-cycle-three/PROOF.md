# A limit on sharing shifted squares

This is a paper audit of exploratory arguments. The algebraic proof and
the finite-grid application were proposed before registration. All ranks
and spans are over the reals. There is no claim of priority or Lean
verification of this note.

## Polynomial question

Let $d\ge 2$, with indices taken cyclically. For arbitrary nonzero real
$\lambda_i$, let $r_d$ be the fewest squares of affine forms in
$u\in\mathbb R^d$ whose span together with the constant contains all
$f_i(u)=u_i^2+\lambda_i u_{i+1}$. Then
$$
2d-1\le r_d\le 2d,\qquad r_3=6.
$$

Write the squares as $(x_a u+t_a/2)^2$, with $x_a$ the rows of a matrix
$X$ and $a=1,\ldots,r$. Let $C$ be the $d$-by-$r$ readout and $L$ the
weighted cyclic shift, $(Lu)_i=\lambda_i u_{i+1}$. Differentiating the
identities at $u=y/2$ gives
$$
C\operatorname{diag}(Xy+t)X=\operatorname{diag}(y)+L. \tag{1}
$$
At zero the right side is invertible, so $X$ has rank $d$. Choose any
$d$ independent rows and solve for $y$ making those entries of $Xy+t$
zero. On the left at most $r-d$ rank-one summands remain. On the right
a vector $v$ in the kernel satisfies
$\lambda_i v_{i+1}=-y_i v_i$, so one component determines all others.
This proves the lower bound, with no assumption on the remaining rows.
For the upper bound take $h_i^\pm=(u_i\pm1)^2$. Then
$$
u_i^2=(h_i^++h_i^-)/2-1,\qquad u_i=(h_i^+-h_i^-)/4.
$$
This supplies six squares when $d=3$.

As a control, for $d=2$ and signs $(-1,+1)$ write $u,v$ for the variables.
For $s=1,-2,1/2$ put $q_s=(u+sv+s^2/2+s/4)^2$. Expanding gives
$$
q_s-(s^2/2+s/4)^2
=(u^2-v)+s(2uv+u/2+5v/2)+s^2(v^2+u).
$$
The only coefficient requiring a restriction on $s$ is the coefficient
of $v$, since $s^3+s^2/2-5s/2+1=(s-1)(s+2)(s-1/2)$. Invert the
Vandermonde matrix at those distinct parameters. Both requested outputs
are available with three squares, attaining the lower bound as in
[E002](../E002-eight/PROOF.md).

## Why five squares fail for three variables

Suppose there are five squares. Use $a,b,c$ as the three columns of $X$,
also denoting the coordinates of a particular row by $(a,b,c)$. Products
of columns are entrywise. The columns $a^2,b^2,c^2$ map under $C$ to the
three standard basis vectors. The six residual columns
$$
ab,\ bc,\ ca,\ ta-\lambda_3 c^2,\ tb-\lambda_1 a^2,\ tc-\lambda_2 b^2
\tag{2}
$$
lie in $\ker C$ by coefficient comparison. Their rank is at most two.
In particular the three diagonal columns are independent modulo the
residual columns. Let $q$ be the rank of the first three columns of (2).

### Two independent mixed columns

If $q=2$, the quadratic evaluations $(a^2,b^2,c^2,ab,bc,ca)$ have
row rank five. Thus all five slopes are nonzero and projectively distinct,
and they satisfy a nonzero homogeneous relation
$$
Aab+Bac+C_0bc=0.
$$
Since the mixed columns span the residual space, every row satisfies
$t x=F(x)$ for $x=(a,b,c)$, where $F$ is a fixed triple of quadratics
equal to $(\lambda_3 c^2,\lambda_1 a^2,\lambda_2 b^2)$ plus combinations
of $ab,bc,ca$. The three axes are excluded because $F(e_i)$ is a nonzero
multiple of $e_{i+1}$.

If any coefficient of the relation vanishes, rotate indices to write
$a(Ab+Bc)=0$. On $a=0$, both $b,c$ must be nonzero and the first
coordinate gives $0=\lambda_3 c^2+\rho bc$ for fixed $\rho$. There is
at most one projective solution. On $Ab+Bc=0$ the evaluations have
rank at most three because they are binary quadratics. Thus the total
rank is at most four, including when a second coefficient vanishes.

Otherwise use the homogeneous parametrization
$$
x(s,v)=(-C_0sv,\ s(As+Bv),\ v(As+Bv)).
$$
It is everywhere nonzero on the real projective line. For each of our
five points the parameter is $[b:c]$, since $Ab+Bc=0$ on the conic
would force an axis. These parameters are distinct. The three axes
occur at $As+Bv=0$, $v=0$, $s=0$ respectively.

Triples $w(s,v)$ of binary linear forms with $w\cdot x=0$ identically
form a space of dimension at least two, since six coefficients satisfy
at most four cubic coefficient equations. The binary quintics
$w\cdot F(x)$ vanish at the same five parameters, by $tx=F(x)$ and
homogeneity. Such quintics form a space of dimension at most one, since
each is divisible by all five distinct linear factors. Therefore some
nonzero $w$ annihilates both $x$ and $F(x)$ identically. At the parameter
for $e_i$ we have $w_i=w_{i+1}=0$. Each linear form has two distinct
projective zeros, so all vanish identically. This contradiction finishes
the case.

### At most one independent mixed column

If $q=1$ and some slope has three nonzero coordinates, every nonaxis
nonzero slope is proportional to it. Indeed its triple of pair products
must be proportional to the first triple, which determines all coordinate
ratios. Two distinct axis directions would give independent residual rows
in (2). For an axis $i$ the last three entries have support within
$\{i,i+1\}$ and the successor entry is nonzero. For two distinct axes
in a three-cycle one of these mandatory entries lies outside the other's
support. The two rows and any full-support row then give rank at least
three. Thus at most one axis is available, making the rank of the
diagonal evaluations at most two.

In all remaining cases the mixed products use at most one pair of
variables. Choose an isolated index $i$. Only pure $i$ slopes contribute
to $u_i$ and $u_i^2$. The required coefficients are independent output
vectors $\lambda_{i-1} e_{i-1}$ and $e_i$. Thus there must be two pure
$i$ rows with different ratios $t/x_i$. After division by $x_i^2$ their
residual rows have entries $t/x_i,-\lambda_i$ at $i,i+1$ in the last
three positions, hence are independent. A row with any mixed product
would push the rank above two. With no mixed products every index needs
two pure rows, requiring six. Zero slopes never contribute to either
coefficient. These cases cover repeated and proportional slopes and all
nonzero choices of correction signs.

## Application to a fixed dictionary at seven

Take $k_i=1,2,4$ in cyclic order. Write $C_i(x)+\mathrm{i} S_i(x)
=\exp(2\pi\mathrm{i} k_i x/7)$ and $D_i=C_i-S_i$. The prescribed
projections and six fixed helpers are
$$
Z_i=D_i(a)+D_i(b),\qquad A_i=(S_i(a)+S_i(b))^2,\qquad
B_i=(C_i(a)-C_i(b))^2.
$$
The architecture pays for these six squares, a constant neuron, and
squares of arbitrary affine forms of the three $Z_i$. The linear readout
is unrestricted. The exact minimum **in this dictionary** is thirteen.

Indeed, for $x=a+b$ one has
$$
2C_i(x)=2-A_i-B_i,\qquad
2S_i(x)=2+A_i-B_i-(Z_i^2-Z_{i+1}). \tag{3}
$$
In $Z_i^2-A_i+B_i$ the cross terms contribute $-2S_i(x)$, and each
marginal contributes $1+C_{i+1}-S_{i+1}$ by double-angle identities.
The last doubling is $2\cdot4=1\bmod 7$, with no sign reversal.

An exact one-hot readout yields every $S_i(x)$ by taking a linear
combination with weights $S_i(c)$ over output coordinates $c$. By (3)
the corrected squares therefore belong on the grid to the span of
the adjustable squares, the helpers and the constant. We must still
exclude relations on this grid that do not hold as polynomials.

Suppose a polynomial $Z^\top H Z+\ell^\top Z+h$ with $H$ symmetric
agrees on the grid with a combination of helpers and a constant.
Take the part centered in both arguments, subtracting both marginal
means and adding back the grand mean. The polynomial yields
$2D(a)^\top H D(b)$. The helpers yield a combination only of
$S_i(a)S_i(b)$ and $C_i(a)C_i(b)$. The six functions $C_i,S_i$ are
independent, centered and mutually orthogonal by the finite geometric
series, so their tensor products are independent. Comparing
$C_j(a) S_k(b)$ for every $j,k$ gives $-2H_{jk}=0$. The diagonal products
now force all helper coefficients to vanish. Varying $a$ with $b$
fixed then gives $\ell=0$. Hence the polynomial was constant.

Apply this argument to the difference between each corrected square and
its adjustable readout. The polynomial problem with $\lambda_i=-1$
follows, requiring six adjustable squares. There are zero fits of width
twelve with these helpers. Conversely, use $(Z_i\pm1)^2$ and the paid
constant to extract the corrections, then use (3). The linear output
$$
\frac{1+2\sum_i(C_i(x)C_i(c)+S_i(x)S_i(c))}{7}
=\mathbf1_{\{x=c\}}
$$
is exact by Fourier inversion. This gives thirteen neurons in all.

Arbitrary lookup tables need not use these helpers or projections.
The [unrestricted lower bound](../E003-seven/PROOF.md) at seven is
eleven. A different construction at eleven or twelve remains possible.
