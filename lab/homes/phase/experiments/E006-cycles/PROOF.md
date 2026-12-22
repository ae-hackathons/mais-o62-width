# How much width does a single-frequency input cost?

**Paper theorem.** Let $p=2m+1\ge3$ be odd, including composite moduli.
Consider exact one-hot addition in the real quadratic architecture of
[MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/f5f8b929714a117397be5d38b2777107733b8e3f/open-problems/MAIS-O62.md).
Suppose that for every active neuron the **left** lookup table is a
constant plus a linear combination of cosine and sine at one frequency,
which may vary by neuron. The right tables are unrestricted. The least
width is
$$
H_{\rm left}(p)=2p-1-\mathbf{1}_{3\mid p}.
$$

The same minimum holds if we exchange the inputs, if we require pure
tables on both sides, or if each neuron must use a common frequency for
both tables as in [MAIS-O6](https://github.com/Math-for-AI-Safety/MAIS/blob/f5f8b929714a117397be5d38b2777107733b8e3f/open-problems/MAIS-O6.md).
The lower bound only needs one side. The construction meets the strongest
restriction.

Consequently, below this threshold an exact network must have an active
mixed table on the left **and** an active mixed table on the right.
The two existential statements say nothing about whether their witnesses
are the same neuron. This is a constraint on exact fits. It makes no
prediction about training, approximate outputs or local learning coefficients.

## A block for each frequency pair

Let $\omega=\exp(2\pi i/p)$. Delete inactive neurons, keeping the name
$H$ for the remaining width. Group neurons by the left frequency pair
$[k]=\{k,-k\}$, represented by $1\le k\le m$. Assign constant left tables
arbitrarily. For a neuron in block $k$ the preactivation is
$$
t_j+z_j\omega^{ka}+\overline{z_j}\omega^{-ka}+r_j(b),
$$
where $t_j$ includes both means and $r_j$ is any centered real table.
Let $w_j$ denote just the coefficient of $\omega^{kb}$ in $r_j$.
All products of vectors within a block are entrywise. A real matrix on
a complex input acts on its real and imaginary parts separately. All
dimensions in the proof are **real**.

Write $V_k:\mathbb R^{n_k}\to\mathbb R^p$ for each block's output
matrix, $L_k=\operatorname{im}V_k$, $K_k=\ker V_k$ and $c_k=\dim K_k$.
The full readout $V$ has rank $p$ since the targets include every basis
vector. Let $P_k$ be the real plane of sine and cosine at $k$ on the output
index. The planes are independent by character orthogonality, which
uses only the geometric series identity and holds at composite moduli.

In coordinate $s$ the target is $p^{-1}\sum_{\ell=0}^{p-1}
\omega^{\ell(a+b-s)}$. Compare the coefficients at $(k,k)$ and $(k,-k)$.
Only the indicated left block contributes there, regardless of the other
frequencies present on the right. Thus
$$
V_k(zw)=\frac1{2p}(\omega^{-ks})_s,\qquad V_k(z\bar w)=0. \tag{1}
$$
The first image spans $P_k$ through its two real components. In particular
$zw$ is nonzero. Since $z\bar w$ has the same support, $c_k\ge1$.

Define $S_k$ as the real span of $\Re z^2,\Im z^2$, and let $D_k=V_k S_k$.
If $c_k=1$ then $\dim S_k=2$ and $D_k\ne0$. To see this, write
$z\bar w=\delta r$ with $r$ a real generator of $K_k$. If the columns
of $z^2$ were dependent, all entries $z_j^2$ would lie on a single
real line through the origin. For $z_j\ne0$,
$$
z_jw_j=\frac{z_j^2}{|z_j|^2}\,\overline{z_j\bar w_j}.
$$
Then all $z_jw_j$ would lie on one real line as well, including the zero
entries. A real readout could not produce both independent components
in (1). This proves the assertion.

## Counting the cost of cancellation

Doubling permutes the pairs since $p$ is odd. Write $\sigma(k)=h$ if
$2k=\pm h$ modulo $p$. A fixed pair satisfies $3k=0$ modulo $p$, hence
there is exactly one when $3\mid p$ and none otherwise.

Average the network over $b$. The target becomes constant in $a$.
Within each block the only nonconstant coefficients are $2tz$ at $k$
and $z^2$ at $2k$ and their conjugates, with coincident frequencies added.
For a nonfixed edge $k\to h$ this gives
$$
V_k(z^2)+2V_h(tz)=0\quad(2k=h),\qquad
V_k(z^2)+2V_h(\overline{tz})=0\quad(2k=-h), \tag{2}
$$
where each expression uses the data of its own block. In particular
$D_k$ is also the image under $V_h$ of the span of $\Re(tz),\Im(tz)$
in block $h$. No other block can contribute at that pair.

Separate dependence inside each block from dependence between blocks.
Let $\mathcal R$ be the kernel of the summation map
$\bigoplus_k L_k\to\mathbb R^p$, using an **external** direct sum.
Rank-nullity gives
$$
H-p=\sum_k c_k+\dim\mathcal R. \tag{3}
$$
By (2), for each nonfixed edge and $v\in D_k$, the tuple with $v$ at
$k$, $-v$ at $h$ and zeros elsewhere is in $\mathcal R$. Distinct
cycles use disjoint slots, even if their images in $\mathbb R^p$ overlap.

Fix a nontrivial cycle of length $d$. Use only edges whose tail has
$c_k=1$, calling their number $g$. They have nonzero $D_k$. The map
from the direct sum of these edge spaces to the relation tuples has
component $v_k-v_{\sigma^{-1}(k)}$ at $k$, taking an omitted edge's
value to be zero. Its kernel consists exactly of assignments constant
around the cycle. If $g<d$ the map is injective, giving at least $g$
relations, while the block kernels already cost at least $2d-g$.

If $g=d$, the rank is
$\sum_k\dim D_k-\dim\bigcap_k D_k$ on this cycle. It is at least $d$
unless all the spaces are the same line. Indeed, if any dimension is
at least two, remove a term of minimum dimension to bound the rank
below by the sum of the remaining dimensions, at least $d$. If all
are lines, only a common line can give nonzero intersection.
This computation includes the two opposite edges of a two-cycle.

## Why a common line cannot save a dimension

Assume a nontrivial cycle has $c_k=1$ throughout and $D_k=D$ a common
line. For every block its preimage $V_k^{-1}(D)$ has dimension two,
so it is exactly $S_k$. It contains $K_k$ and, by the incoming edge
in (2), both columns of $tz$. Thus there are real-linear maps $T,U$
on the complex plane, fixed within the block, with
$$
t_j z_j=T(z_j^2),\qquad z_j\bar w_j=U(z_j^2).
$$

If the nonzero $z_j$ give four distinct real directions then the
homogeneous cubic $\Im(T(z^2)\bar z)$ vanishes on all four lines.
Each line supplies a different linear factor, so the cubic vanishes
identically. Evaluating at $1,i$ forces $T(1)=0$ and at $1+i,1-i$
forces $T(i)=0$. This is the [cubic lemma](../E004-mixing/Cubic.lean).
But $tz=0$ contradicts the nonzero incoming image in (2).

Otherwise, for each nonzero direction choose a representative entry
$z_i$. If $z_j=\lambda z_i$ with $\lambda$ real and nonzero, the
identity for $U$ implies $w_j=\lambda w_i$. All three pairs of columns
from $z^2,z\bar w,zw$ scale by $\lambda^2$ within each direction.
They vanish on rows with $z_j=0$. Their joint real span therefore has
dimension at most three, since a vector in that span is determined by
one entry per direction. It contains a nonzero kernel vector from
$z\bar w$. Its image has dimension at most two and already contains
$P_k$ by (1). Hence $D\subseteq P_k$. Applying this at every vertex
puts the same nonzero line in distinct independent Fourier planes, a
contradiction. This argument never requires the entire opposite tables
to be proportional.

Each nontrivial cycle therefore contributes at least $2d$ to (3).
A fixed pair contributes at least one by (1). Summing gives
$H-p\ge2m-\mathbf 1_{3\mid p}$, the desired lower bound.

## Matching real construction

Pay for a single constant square. For each nonfixed pair use four
squares with preactivations
$$
c_a+c_b,\quad s_a-s_b,\quad s_a+c_b,\quad c_a+s_b,
$$
where $c_x+i s_x=\omega^{kx}$. The first two squares sum to
$2+2c_{a+b}$, the other two to $2+2s_{a+b}$. Subtracting a multiple of
the shared constant and rescaling reconstructs this character. This is
the [ordinary Fourier construction](https://www.cslib.io/cslib-frontier/CslibFrontier/MachineLearning/SingularLearning/ModularAddition/Fourier.html).

For the fixed pair $k=p/3$, let $\eta=\omega^k$ and $C(x)=\Re\eta^x$.
Use the three squares
$$
h_j=(C(a-j)+C(b-j)-1/4)^2,\qquad j=0,1,2.
$$
Since $C(x)^2=(1+C(x))/2$, expansion gives
$h_j=17/16+C(a-b)+C(a+b-2j)$. Thus
$(2/3)\sum_j\eta^{2j}h_j=\eta^{a+b}$. The two real components are
ordinary real linear readouts. The argument works on all residues
because this character factors through reduction modulo three.

Finally reconstruct output $s$ as
$(1+2\sum_k\Re(\omega^{-ks}\omega^{k(a+b)}))/p$. Fourier inversion
gives the required one-hot vector with no free bias. The count is one
constant plus four per nonfixed pair and three per fixed pair.

## Boundary cases and scope

| Modulus | Doubling cycles on pair representatives | Restricted minimum |
|---|---|---|
| 3 | (1) | 4 |
| 5 | (1 2) | 9 |
| 7 | (1 2 3) | 13 |
| 9 | (1 2 4), (3) | 16 |

At five the [unrestricted width-eight solution](../E002-eight/Eight.lean)
fits, so removing the left-table restriction genuinely changes the minimum.
At three every real table is pure and the apparent extra cost disappears.
The theorem determines a restricted minimum at every odd modulus. In
particular it does **not** settle unrestricted width at seven.

The proof sketches preceded E006 registration. This paper calculation
audits them. The general formula is the exploratory hypothesis. A
separate Lean verification at five belongs to E007. The [original
width question](https://github.com/Math-for-AI-Safety/MAIS/blob/f5f8b929714a117397be5d38b2777107733b8e3f/open-problems/MAIS-O62.md)
and [progress report](https://github.com/Math-for-AI-Safety/MAIS/blob/f5f8b929714a117397be5d38b2777107733b8e3f/open-problems/O62/MAIS-O62-progress-1.md)
concern unrestricted width. We do not claim priority.

