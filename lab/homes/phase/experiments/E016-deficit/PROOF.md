# Eleven quadratic neurons cannot add modulo seven

**Paper theorem.** For odd $p=2m+1\ge7$ with $3\nmid p$, the minimum
width of an exact real quadratic one-hot adder satisfies
$$
H_{\min}(p)\ge 3m+3.
$$
In particular there are zero width-eleven solutions at seven. The bound
there is twelve, one higher than [E003](../E003-seven/PROOF.md).
This is a paper audit of an exploratory argument. It uses the rigidity
lemma in E003 and the one-sided purity theorem in
[E006](../E006-cycles/PROOF.md). The [registered test](PREREG.json)
separates seven from the extension to other moduli. There is no Lean
verification of this bound.

## Remove one column and keep both marginals

Suppose $H\le3m+2$ and
$$
\sum_a V_a(u_a(s)+v_a(t))^2=e_{s+t}
\qquad(s,t\in\mathbb Z/p).
$$
All vectors and tables are real and unrestricted. A free output bias
is absent. Put $\omega=\exp(2\pi i/p)$, $Z(s)=(\omega^{is})_{i=1}^m$,
$F(w)=\sum_s w_s Z(s)$ and $S(w)=\sum_s w_s$. Some column $V_b$
has nonzero sum since the target has sum one. Put $d=F(V_b)/S(V_b)$.
Apply $F-dS$ and discard zero readout columns. The remaining $n\le3m+1$
rows give
$$
\sum_a c_a(\tau_a+x_a(Z(s))+y_a(Z(t)))^2=Z(s)Z(t)-d. \tag{1}
$$
Here products of complex vectors are coordinatewise, $\tau_a$ is the
sum of the two means, and $x_a,y_a$ are real forms on $D=\mathbb C^m$
viewed as a real vector space. This expansion follows from the real
Fourier basis of the mean-zero functions. The eliminated row could have
been arbitrary.

Subtract the two single-input averages and add back the grand average.
Since the $Z(s)$ span $D$ over the reals, bilinearity gives
$$
\sum_a 2c_a x_a(u)y_a(v)=uv\qquad (u,v\in D). \tag{2}
$$
Each single-input average in (1) must itself be constant.

We will use two consequences.

* **No pure side.** If every remaining left form is supported on a
  single coordinate plane, add one constant square to (1). Its readout
  can supply both $d$ and the constant Fourier coefficient for inverse
  Fourier synthesis. This gives a one-hot circuit of width at most
  $3m+2$ with pure left tables, including any zero forms. But E006
  requires $2p-1=4m+1$ since $3\nmid p$. This is impossible for $m\ge3$.
  The same holds on the right.
* **Three rows cannot serve a plane alone.** More generally, suppose
  $h\ge1$ output planes are supplied entirely by some list of rows
  in (2). Restrict both arguments to those planes. E003's rigidity
  lemma gives at least $3h$ rows. At equality they are triples, with
  three distinct left directions per plane, and any two output
  vectors after projection span the assigned plane. Purity of these
  forms extends to all of $D$. In fact the $3h$ maps from the second
  restricted input to the projected output given by the individual
  output vectors times the right forms are linearly independent.
  A dependence would allow substitution of one map into the others
  and give fewer than $3h$ products. Inserting a first argument outside
  the selected planes, with zero component in each, now forces every
  left form to vanish on the complement. Exchanging sides handles the
  right forms.

  If the same list supplies those outputs in (1), equality is
  impossible. For any chosen plane $i$, the three left forms evaluate
  to $z_a\omega^{is}+\bar z_a\omega^{-is}$ with three distinct real
  directions of $z_a$. The two real columns of $z_a^2$ are independent.
  Otherwise the squares lie on a single real line and the $z_a$ occupy
  at most two directions. The doubled pair differs from the original
  since $p$ is odd and $3\nmid p$. After averaging over $t$ these two
  columns must be killed by the rank-two real readout from three rows,
  whose kernel is only a line. Hence at least $3h+1$ rows are needed
  for (1). This argument also works for a single triple isolated from
  all other contributions to its output.

## Find a pair of subspaces with few surviving rows

For real subspaces $U,V$ of $D$ retain a row if $x_a|_U\ne0$ **or**
$y_a|_V\ne0$. Choose a pair with the smallest positive dimension sum
$k$ for which fewer than $k$ rows are retained. The full pair qualifies
since $3m+1<4m$. Write $A$ for the retained indices and $B$ for the rest.
For $J\subseteq A$ let $r_x(J),r_y(J)$ denote the restricted row ranks
and $R_x(J),R_y(J)$ their full counterparts. For nonempty $J$,
$$
|J|\le r_x(J)+r_y(J)-1. \tag{3}
$$
Indeed, intersect $U,V$ respectively with the kernels of the left and
right forms in $J$. The new dimension sum is $k-r_x(J)-r_y(J)<k$.
If positive it is at most $|A|-|J|$ by minimality. If zero use
$|J|\le |A|\le k-1$. In particular both forms survive on every row of $A$.

Complexify the real spaces. Label the coordinates by the signed nonzero
frequencies. For $1\le i\le m$ write $e_i$ for the coordinate functional
$u_i$ and $e_{-i}$ for $\bar u_i$ before complexification. The signed
functionals form a complex basis, multiplication is diagonal in them,
and conjugate readout components have identical supports. Ranks of real
forms are unchanged by complexification.

Let $S_i$ be the support of output $i$ **inside $A$**. Write $X_J,Y_J$
for full slope matrices, $P_J,Q_J$ for their restrictions to $U,V$.
For $J=S_i$ write $D_i$ for the diagonal matrix of nonzero readout
coefficients $2e_i(c_a)$ there. Restricting only the second argument
in (2), and then only the first, gives
$$
X_J^\top D_i Q_J=e_i^\top(e_i|_V),\qquad
P_J^\top D_i Y_J=(e_i|_U)^\top e_i. \tag{4}
$$
Rows in $B$ drop out of both identities. If $J$ is nonempty the first
matrix has rank at least
$$
R_x(J)+r_y(J)-|J|\ \ge\ r_x(J)+r_y(J)-|J|\ \ge\ 1
$$
by the product rank inequality. Its rank is at most one. Using the
second identity too proves all of the following.

1. Both coordinate restrictions are nonzero. If $J$ were empty both
   would vanish. Call a pair active when its support is nonempty.
   At least one pair is active since $k>0$.
2. Both full ranks equal their restricted ranks on $J$, and (3) is
   tight there. Both full row spans contain $e_i$ by (4), and also
   $e_{-i}$ by conjugation.
3. The rows of $J$ already give the full interaction of output $i$.
   Indeed the difference between $X_J^\top D_iY_J$ and $e_i^\top e_i$
   has every row in the span of the full right forms on $J$. Its
   restriction to $V$ is zero by (4), and restriction is injective on
   that span by equality of ranks. Consequently the coefficients on
   $B$ for each active output give a zero interaction on the full space.

In the last conclusion the rows of $B$ might still affect the marginals.

## Count connected groups of supports

Join active pairs when their supports intersect. For any connected
group, the union of its supports is tight in (3) and preserves both
ranks. To see this for two intersecting tight sets, sum (3) on their
union and intersection. The sum of cardinalities is unchanged.
Submodularity of the two restricted ranks bounds the new rank sum
above by the old one, forcing equality throughout, separately on each
side. Restriction remains injective on the intersection's row spans
as they lie inside the old spans. Full-rank submodularity then bounds
each full union rank by its restricted counterpart, proving equality.
Add successive intersecting supports along a spanning tree.

If a component contains $l$ pairs, each full rank on its union is at
least $2l$ by the independent signed coordinates. Its size is at least
$4l-1$. At equality its forms on **both** sides use only those pairs.
All retained rows occur in a support since zero readout columns were
deleted. Write $q$ for the number of active pairs, $g$ for the number
of components and $h=m-q$. Then
$$
|A|\ge4q-g=3q+(q-g),\qquad 1\le g\le q. \tag{5}
$$

## Close the two cases

**Some outputs inactive, $h>0$.** Their entire identity (1) comes
from $B$. Thus $|B|\ge3h+1$ by the triple obstruction. Since
$n\le3m+1$, equality holds and $A$ consists of $q$ disjoint pure
triples. If the real bilinear forms $x_a\otimes y_a$ on $B$ are
independent, conclusion 3 makes every active readout coefficient
on $B$ zero. An active plane then comes entirely from its own triple
in (1), impossible.

Otherwise choose a basis from those forms. Substituting into (2)
for the inactive outputs needs at least $3h$ basis terms. Dependence
gives at most $3h$. At equality the full-space argument above makes
these basis terms pure matched products in the inactive planes.
The remaining single product is in their span. A nonzero decomposable
form in this span uses only one matched plane. Indeed any nonzero left
component paired with any nonzero right component gives a nonzero
block, whereas all off-diagonal and exterior blocks in the span vanish.
If the product is zero, at least one of its two forms is zero. Either
way there is a side pure on every row of $A\cup B$. This contradicts
the first consequence of (1).

**All outputs active, $h=0$.** Equation (5) forces $g\ge m-1$. At
$g=m-1$ every component has minimum size and $B$ is empty. There is
one component with two pairs and at least one singleton because
$m\ge3$. Its triple cannot supply (1). At $g=m$ every component is a
singleton. If $B$ is empty, at most one singleton exceeds three rows.
Again a triple supplies its output alone. If $B$ is nonempty, it is
one row and all components are pure triples. Conclusion 3 makes the
extra row's interaction zero since its readout is nonzero. At least
one of its forms vanishes and that side is pure throughout, again
impossible.

This exhausts the possibilities, proving the lower bound. Zero
padding also shows that excluding width eleven at seven excludes all
smaller widths.

## Boundary checks

* **Five.** Here $m=2$. One connected component spanning both pairs
  costs at least seven projected rows, exactly the available number
  at width eight. No singleton follows. The
  [eight-unit circuit](../E002-eight/PROOF.md) is consistent with the
  argument. Extending the bound to five would incorrectly require nine.
* **Seven.** At width eleven the projected budget is ten. For one
  active pair the split is three and seven rows. For two active
  pairs it is six and four. For three active pairs a single connected
  component would need eleven projected rows. The other component
  counts were excluded above. At width thirteen, for each of the three
  frequencies take the four preactivations $C_s+C_t,S_s-S_t,S_s+C_t,
  C_s+S_t$, using cosine and sine of that frequency. The first two
  squares sum to $2+2C_{s+t}$ and the last two to $2+2S_{s+t}$. One
  shared constant completes Fourier inversion. The resulting interval
  is twelve through thirteen. This proof leaves width twelve open.
* **Twenty-five.** Doubling on pairs has the cycles
  $(5,10)$ and $(1,2,4,8,9,7,11,3,6,12)$, using representatives
  through twelve. Both avoid fixed points. The count uses only the
  absence of fixed pairs and the [E006 purity bound](../E006-cycles/PROOF.md),
  which sums over cycles separately. The new lower bound is thirty-nine
  and the [E015 construction](../E015-signed/PROOF.md) gives forty-eight.
  Primality and a single doubling cycle never enter the proof.

If three divides the modulus, a doubled frequency can coincide with
its own pair. The offset can then enter the marginal used to exclude a
triple. The theorem makes no assertion for those moduli.
