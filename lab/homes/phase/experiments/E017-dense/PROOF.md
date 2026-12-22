# What a dense readout requires of the two inputs

**Paper theorem.** Let $p\ge5$ be odd. Take any exact one-hot quadratic
adder modulo $p$ of width $2p-2$, with arbitrary real lookup tables
and no free output bias. Remove any one output column of nonzero sum
by the projection below. Suppose every remaining output column after
projection has a nonzero component at every nonconstant frequency pair.
Center the remaining left and right input tables separately in each row.
Then the two column spaces of these tables, **before squaring**, intersect
in at most **two real dimensions**.

At seven this means two six-dimensional subspaces in eleven dimensions
can share only one or two dimensions. We do not prove attainability or
exclude all dense readouts. Sparse readouts are outside the theorem.
This paper audit followed an exploratory argument. Its original attempt
to exclude even the last two cases overestimated how many interpolation
nodes were available. There is no Lean verification.

## The projected identities

Write $d=p-1$, $n=2d-1$, and index the nonzero residues by $i,j,k$.
Let $\omega=\exp(2\pi i/p)$, $F_i(w)=\sum_s w_s\omega^{is}$ and
$S(w)=\sum_s w_s$. If the removed column is $v$ with $S(v)\ne0$, use
$F_i-F_i(v)S/S(v)$ as in [E003](../E003-seven/PROOF.md). Such a column
exists by summing the one-hot target. Write $C_i$ for twice the resulting
row of projected readout coefficients on the other $n$ units. The target
is $\omega^{i(a+b)}$ less a constant before this factor of two is
incorporated into the coefficients. By hypothesis every entry of
every $C_i$ is nonzero.

Expand the remaining preactivations in the Fourier basis as
$$
t+\sum_j X_j\omega^{ja}+\sum_j Y_j\omega^{jb}.
$$
Here $t$ collects offsets and $X_j,Y_j$ are columns of length $n$.
The complex spans of the $X_j$ and $Y_j$ are the complexifications
of the two centered table column spaces by Fourier inversion.
Intersection dimensions are therefore the desired real dimensions,
as follows also by subtracting the rank of the combined matrix from
the sum of the two ranks.

Use entrywise products and bilinear pairings without conjugation.
Comparing the two-input coefficients gives
$$
C_i(X_j Y_k)=\mathbf 1_{i=j=k}. \tag{1}
$$
Thus all three matrices have rank $d$. Put $K=\ker C$, of dimension
$d-1$. Comparing the left single-input coefficients gives
$$
2t X_k+\sum_{u+v=k}X_u X_v\in K. \tag{2}
$$
Only nonzero indices occur. We will need just this one set of
marginals. The corresponding right identities hold as well.

## Why the coefficients must come from interpolation

Write $D_i=\operatorname{diag}(C_i)$ and use $X,Y$ also for the two
column spans. Write $X_{\ne i}$ for the span omitting $X_i$, and
similarly for $Y$. Equation (1) and dimension give
$$
D_i X_{\ne i}=Y^\perp,\qquad D_i Y_{\ne i}=X^\perp.
$$
Indeed each left side has dimension $d-1=n-d$ by invertibility.

For $i\ne j$, the diagonal matrix $T=D_j^{-1}D_i$ sends $X_{\ne i}$
onto $X_{\ne j}$ and likewise on the other side. For $k\ne i$ and
$l\ne i,j$,
$$
(TX_k)^\top D_l Y_l=X_k^\top D_l(TY_l).
$$
The right side is zero for $l\ne k$ by (1). Since $TX_k$ lies in
$X_{\ne j}$ the left side reads its coefficient at $X_l$.
Thus $TX_j$ is a nonzero multiple of $X_i$. For $k\ne i,j$,
$TX_k$ belongs to the span of $X_i,X_k$. The two conclusions also
hold on exchanging the sides.

Consequently $X_i$ is a nonzero scalar times the entrywise product
of $C_i^\top$ and a fixed column $x$, by fixing $j$ in the first
conclusion. No entry of $x$ vanishes. Otherwise deleting that row
would leave (1) with $n-1$ rows and still invertible diagonals.
The remaining spans would still have rank $d$ by (1), yet the
annihilator of the right span would have to contain $d-1$ dimensions
in ambient dimension $2d-2$, which is impossible. The same gives
a nowhere-zero column for $Y$.

Substitute this description into the second conclusion and divide
entrywise by $C_i C_k$. For three distinct indices we get
$$
1/C_j\in\operatorname{span}(1/C_k,1/C_i).
$$
No two reciprocals are proportional, since the corresponding rows of
$C$ are independent. The reciprocals therefore span a plane. Choose
a basis $a,b$ of this plane with every entry of $b$ nonzero and $b$
proportional to none of the reciprocals. This avoids only finitely
many proper subspaces over $\mathbb C$. Putting $s_r=a_r/b_r$ gives
$1/C_{ir}$ proportional as a row to $b_r(s_r-p_i)$ for distinct
complex numbers $p_i$. No node $s_r$ equals a pole $p_i$. Absorbing
the common factors into the row scalings, we have
$$
X_{ri}=\xi_r A_i/(s_r-p_i),\qquad
Y_{ri}=\eta_r B_i/(s_r-p_i),\qquad
C_{ir}=\zeta_r E_i/(s_r-p_i) \tag{3}
$$
with all displayed scalings nonzero.

The $n$ nodes are distinct. If two coincide, their contributions
to (1) are proportional tensors, since each of their three factors
is proportional. Merge the two into one by scaling the readout,
deleting both if the sum vanishes. This leaves a shorter identity (1)
with every surviving $D_i$ invertible, already ruled out by dimension.
This step uses only (1) and need not preserve any marginal.

## A large intersection would give low degrees

Put $D(s)=\prod_i(s-p_i)$. The polynomials $D(s)/(s-p_i)$ form a
basis of the polynomials of degree at most $d-1$ by evaluation at
the poles. Thus each intersection vector corresponds uniquely to a
pair of polynomials $f,g$ of degree at most $d-1$ satisfying
$$
\xi_r f(s_r)=\eta_r g(s_r)\qquad(1\le r\le n). \tag{4}
$$
The common values are the vector entries multiplied by $D(s_r)$.
Evaluation is injective since there are $2d-1$ distinct nodes.

Suppose the intersection has dimension at least three. We claim
there is a nonzero solution of (4) with **both** degrees at most
$d-3$. For any two solutions $f,g$ and $f',g'$ the polynomial
$fg'-f'g$ has degree at most $2d-2$ and vanishes at all $2d-1$
nodes, so it vanishes identically. Reduce any nonzero pair to a
coprime pair $f_0,g_0$ by cancelling its polynomial gcd. Neither
component is zero by (4) and injective evaluation. Every solution
is $(hf_0,hg_0)$ for a polynomial $h$ by coprimality.

At the nodes where the reduced pair fails (4), $h$ must vanish.
Let $L$ be the product of the distinct linear factors for these
nodes, with the empty product equal to one. The possible multipliers
are exactly the multiples of $L$ of degree at most
$d-1-\max(\deg f_0,\deg g_0)$. For dimension at least three,
$\deg L+\max(\deg f_0,\deg g_0)\le d-3$. Taking $h=L$ proves
the claim, even when the original pairs vanish on some nodes.

## A doubled frequency leaves an uncancellable pole

For any $k$, the $d-1$ vectors $X_k Y_j$ with $j\ne k$ span $K$.
They lie there by (1) and are independent because $X_k$ has no zero
entry. Divide (2) entrywise by $X_k$. With
$U_j(s)=A_j/(s-p_j)$ this gives
$$
2t_r+\xi_r F_k(s_r)=\eta_r G_k(s_r),\qquad
F_k=\frac{\sum_{u+v=k}U_u U_v}{U_k},
\qquad
G_k\in\operatorname{span}\{1/(s-p_j):j\ne k\}.
$$
Each $DG_k$ is a polynomial of degree at most $d-1$.
The function $DF_k$ is a polynomial of degree at most $d-1$
plus a single simple pole at $p_i$ for $2i=k$. Indeed the terms
with distinct indices have their denominators cancelled by $D$.
Only $U_i^2$ has a repeated denominator since $p$ is odd. Its residue
after multiplication by $D/U_k$ is
$D'(p_i) A_i^2(p_i-p_k)/A_k\ne0$ because $i\ne k$.

Take the low-degree pair from (4). Multiplying the marginal relation
by $D(s_r)g(s_r)/\xi_r$ shows that
$$
R_k(s)=g(s)D(s)F_k(s)-f(s)D(s)G_k(s)
$$
takes the values $-2t_rD(s_r)g(s_r)/\xi_r$ independently of $k$.
No division by $f$ or $g$ is needed. Each $R_k$ is a polynomial
of degree at most $2d-4$ plus at most one simple pole.

Choose $i$ with $g(p_i)\ne0$, possible since $\deg g\le d-3$.
For any $j\ne i$, the function $R_{2i}-R_{2j}$ has a genuine pole
at $p_i$. Yet multiplication by $(s-p_i)(s-p_j)$ produces a polynomial
of degree at most $2d-2$ vanishing on all $2d-1$ nodes. This forces
it to be zero, a contradiction. The intersection has dimension at
most two, and at least one by the dimension formula.

For intersection dimension two the same degree estimate would allow
$2d-1$, exactly the number of nodes. The argument cannot simply be
repeated at that boundary. This is why the theorem leaves both small
dimensions open.

## Controls

* **Interaction only.** Choose $d$ distinct nonreal poles in conjugate
  pairs corresponding to the signed frequencies, and $2d-1$ distinct
  real nodes. Interpolate a polynomial of degree at most $d-1$ from
  each input's values on the poles. Conjugate input data give real
  polynomials by uniqueness. Multiply their values at corresponding
  real nodes. The product polynomial has degree at most $2d-2$, so
  interpolation from those nodes recovers its values at the poles.
  This realizes (1). Every readout entry is nonzero because a Lagrange
  basis polynomial for the real nodes has zeros only at the other
  real nodes. Both input spaces are identical with dimension $d$.
  Thus at seven six shared dimensions work for the interactions.
  The marginal condition is essential.
* **Order three.** The [four-unit construction](../E003-seven/PROOF.md)
  has three translated cosine squares with a common offset and one
  constant. Removing the constant leaves a dense readout, since the
  complex coefficients are proportional to cube roots of unity. The
  two centered tables agree and have rank two by the two independent
  cosine and sine columns. Their intersection is exactly two. This
  checks the small endpoint outside the stated range.
* **Sparse readout at five.** Remove the constant in the
  [eight-unit witness](../E002-eight/PROOF.md). All other readout
  columns have zero sum by Fourier synthesis, so the projection
  leaves their nonconstant coefficients unchanged up to the chosen
  normalization. Units one and two serve only the first pair and
  units three and four only the second. At least four of the seven
  remaining columns are sparse. The hypothesis fails here.
