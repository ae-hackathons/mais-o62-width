# The square terms cost one more neuron

**Claim.** For every odd integer $p\ge 5$, any exact fit in the real quadratic
architecture of [MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md)
has width
$$
H\ \ge\ \frac{3p+1}{2}.
$$
In particular, seven units cannot add modulo five. The [Opus–Shi progress
report](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/O62/MAIS-O62-progress-1.md)
gives $(3p-1)/2$. The extra step here is to characterize equality for the
bilinear part, then put back the terms that depend on only one input.

This is a pen-and-paper proof. The registered test concerns $p=5$. The
quantifier over larger odd moduli is an extension of the argument.

## 1. Removing a neuron without losing any nonconstant output frequency

Write $p=2m+1$, $\omega=\exp(2\pi i/p)$, and let
$X(a)=(\omega^{ka})_{k=1}^m\in A=\mathbb C^m$. Regard $A$ as a real
vector space with coordinatewise complex multiplication. Suppose
$$
\sum_{j=1}^H V_j (u_j(a)+v_j(b))^2=e_{a+b}
$$
for all $a,b\in\mathbb Z/p$, with arbitrary real tables and real output
vectors. Here $e_s$ is the standard basis vector at $s$. There is no free
bias at the output.

Put $S(w)=\sum_s w_s$ and $F(w)=\sum_s w_s X(s)$. Some $V_e$ has
$S(V_e)\ne0$, since $S(e_{a+b})=1$. Set $d=F(V_e)/S(V_e)$. Applying the
real-linear map $F-dS$ to both sides removes the entire neuron $e$ and gives
$$
\sum_{j\ne e} c_j (u_j(a)+v_j(b))^2=X(a)X(b)-d,\qquad
c_j=F(V_j)-dS(V_j). \tag{1}
$$
The output correction is constant, irrespective of whether neuron $e$ has
a constant table, a mixed-frequency table or a nonzero interaction.

The real and imaginary parts of the $m$ characters form a basis of the
mean-zero real tables. Indeed, the signed frequencies $\pm1,\ldots,\pm m$
are precisely the nonzero residues and distinct characters are orthogonal
by geometric summation. In particular the $X(a)$ span $A$ over the reals.
Write $u_j(a)+v_j(b)=t_j+\alpha_j(X(a))+\beta_j(X(b))$ for real-linear
forms $\alpha_j,\beta_j$ and real $t_j$. Subtract both marginal averages
in (1) and add back the grand mean. Only the cross terms survive. By
bilinearity and the spanning assertion we get
$$
xy=\sum_{j\ne e} 2c_j\,\alpha_j(x)\beta_j(y)
\qquad(x,y\in A). \tag{2}
$$

## 2. Rigidity at three products per complex coordinate

**Lemma.** Suppose a real decomposition of $xy$ on $A$ as in (2) has
$r\le 3m$ terms. Then $r=3m$ and each coordinate $k$ has exactly three
terms. In those terms the two forms depend only on coordinate $k$, the
output vector lies in that coordinate plane, any two left forms are linearly
independent, and any two output vectors span that plane.

**Proof.** The left forms span $A^*$ since $x\cdot 1=x$. Pick any basis $B$
of $2m$ of them. For each $k$, let $S_k\subset B$ be the union of the
supports of the expansions of $\operatorname{Re}x_k$ and
$\operatorname{Im}x_k$ in $B$. Each $S_k$ has at least two elements.

If $D\subset B$ meets all the $S_k$, there is an $x$ annihilated by
$B\setminus D$ with every $x_k\ne0$. In fact on the subspace defined by
these vanishing conditions, the coordinate $x_k$ is a nonzero map by the
choice of $D$. Finitely many proper real linear subspaces cannot cover the
whole subspace, as the product of finitely many nonzero linear forms is a
nonzero polynomial over an infinite field. For such an $x$, multiplication
by $x$ has real rank $2m$. Counting the surviving rank-one maps in (2)
therefore gives
$$
2m\le r-2m+|D|. \tag{3}
$$
One representative per $S_k$ gives $|D|\le m$, hence $r=3m$. If two sets
overlapped, we could use the same representative for both, violating (3).
Thus the $m$ supports are disjoint pairs covering the basis. Each pair
spans the dual plane of a single coordinate. Since every nonzero left form
can be included in such a basis, every left form is pure. A zero form would
allow deletion of a term and violate the lower bound just proved.

For $x$ supported on coordinate $k$, only terms assigned to $k$ survive.
Its two-dimensional dual plane must be spanned. Choose a nonzero such $x$
killing one assigned form. Multiplication by $x$ has rank two, so at least
two other terms must survive. Consequently there are exactly three terms
per coordinate. Two proportional left forms would both vanish for a suitable
nonzero $x$, leaving only one term. Killing any one therefore leaves a pair
whose output vectors span exactly the $k$-plane, the image of multiplication
by $x$. Each of the two right forms vanishes off that plane, since the
output pair is independent and $xy=0$ for $y$ supported elsewhere. Varying
the killed term proves all assertions. ∎

## 3. An impossible second harmonic

Assume $H\le 3m+1$. Apply the lemma to (2), with $r=H-1$. Project (1)
onto the first complex coordinate. Exactly three terms remain. Label their
output coefficients $q_j\in\mathbb C$, $j=1,2,3$. Any two are independent
over $\mathbb R$. Their left forms on the input grid are
$$
\alpha_j(X(a))=z_j\omega^a+\overline{z_j}\omega^{-a}.
$$
The $z_j$ are nonzero and pairwise nonproportional over $\mathbb R$, since
this correspondence between real forms and complex numbers is a real-linear
isomorphism.

Average (1) over $b$. Its right side is constant. Its left side is a sum
with coefficients $q_j$, each multiplying
$$
(t_j+\alpha_j(X(a)))^2+\mathbb E_b[\beta_j(X(b))^2].
$$
The five residues $0,1,-1,2,-2$ are distinct for every $p\ge5$. Equating
the coefficients of $\omega^{2a}$ and $\omega^{-2a}$ gives **both**
$$
\sum_j q_j z_j^2=0,\qquad \sum_j q_j\overline{z_j}^2=0.
$$
Taking their sum and their difference divided by $2i$ places both real
triples $(\operatorname{Re}z_j^2)_j$ and $(\operatorname{Im}z_j^2)_j$
in the kernel of the real map $(s_j)\mapsto\sum_j q_js_j$. This map has
rank two, so the kernel is a line. The two triples are dependent, meaning
the three complex squares lie on one real line through zero.

But then $(z_j/z_1)^2$ is real for each $j$. A complex number with real
square is real or purely imaginary. All three directions therefore lie
in the two lines $\mathbb Rz_1$ and $i\mathbb Rz_1$, contradicting their
pairwise independence. This proves $H\ge 3m+2=(3p+1)/2$. ∎

Only the first coordinate was needed. If $3\mid p$, another coordinate
can have order three, but it has zero output in the first coordinate after
the projection in (1). At $p=5$ the bound is eight. At $p=7$ it is eleven.

## 4. Negative control at modulus three

Here $2=-1$ modulo three, so the linear offset term can cancel the doubled
frequency. To check this explicitly, put $C(s)=\cos(2\pi s/3)$. Since
$C(s)^2=(1+C(s))/2$, three allowed hidden units give
$$
h_t=(C(a-t)+C(b-t)-1/4)^2=17/16+C(a-b)+C(a+b-2t),
\qquad t=0,1,2.
$$
With $\omega=\exp(2\pi i/3)$, direct geometric summation yields
$(2/3)\sum_t\omega^{2t}h_t=\omega^{a+b}$. Add one constant unit $1^2$.
Real inverse Fourier synthesis, sending $Z=\omega^{a+b}$ to output
$(1+2\operatorname{Re}(\omega^{-s}Z))/3$ at coordinate $s$, gives the
target exactly. This explains why the stronger bound excludes $p=3$.

## Scope for interpretation

At the hypothetical old lower bound, the projected network would have to
split into three-neuron complex multiplication circuits coordinate by
coordinate. Their real squares make this impossible. This is a constraint
on exact implementation. It does not imply that every optimal wider
network, or a trained approximate classifier, has single-frequency neurons.
