# Exact addition modulo five needs nine single-frequency neurons

**Theorem.** In the [MAIS-O62 architecture](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md),
the least width computing one-hot addition modulo five with every active
neuron of [MAIS-O6 single-frequency form](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md)
is nine. Thus **every exact width-eight fit must mix frequencies**. Section 4
strengthens this to mixing within at least one individual lookup table.

This is a paper proof. The outline preceded the audit registration. It uses
neither the general lower bound from E003 nor a particular width-eight fit.
It makes no claim about training, learning coefficients or approximate
classification.

## 1. Frequency blocks

The target is $e_{a+b}\in\mathbb R^5$ for every $a,b\in\mathbb Z/5$,
with $e_s$ the coordinate vector indexed by $s$. Each unit contributes
$B_j(u_j(a)+v_j(b))^2$ for unrestricted real output column $B_j$ and real
input tables. There is no free output bias. Delete all units contributing
identically zero. For a contradiction suppose the remaining $H\le8$
units are single-frequency. This means that for each unit there is one
$k\in\{1,2\}$ such that both tables are constants plus real combinations
of the sine and cosine at $k$. Assign constant-only units to either block.

Write $\omega=\exp(2\pi i/5)$. In block $k$ each preactivation is
$$
t_j+z_j X+\bar z_j X^{-1}+w_j Y+\bar w_j Y^{-1},
\qquad X=\omega^{ka},\quad Y=\omega^{kb},
$$
where $t_j$ is the sum of the two arbitrary real offsets and $z_j,w_j$
can be zero. Denote the block size by $n_k$, its real readout by
$V_k:\mathbb R^{n_k}\to\mathbb R^5$ with columns $B_j$, and its image and kernel by
$L_k,K_k$. Set $\ell_k=\dim L_k$. Since the target vectors span
$\mathbb R^5$, $L_1+L_2=\mathbb R^5$.

Use componentwise products for block vectors. For a complex vector,
applying $V_k$ means applying the same real matrix to the real and
imaginary parts separately. **All dimensions and spans below are real.**

In target coordinate $s$ the Fourier expansion is
$5^{-1}\sum_{r=0}^4\omega^{r(a+b-s)}$. Comparing the coefficients of
$XY$ and $XY^{-1}$ gives
$$
V_k(zw)=\tfrac1{10}(\omega^{-ks})_{s=0}^4,\qquad
V_k(z\bar w)=0. \tag{1}
$$
The other block has no terms at either mixed frequency. The desired
coefficient has independent real and imaginary parts spanning the target
plane $P_k$ of frequency $k$, by character orthogonality. In particular
$P_k\subset L_k$. The unwanted coefficient vector $z\bar w$ is nonzero
since it has the same support as $zw$. Thus
$$
2\le\ell_k\le n_k-1,\qquad n_k\ge3. \tag{2}
$$

The terms depending on just one input have coefficient vectors proportional
to $tz,tw,z^2,w^2$ or their conjugates. For example, the $X$ and $X^2$
coefficients are $2tz$ and $z^2$. The four exponents $\pm k,\pm2k$ are
distinct modulo five. Let $A_k$ be the real span of the real and imaginary
parts of these four vectors. There are no nonconstant one-input terms
in the target. We allow arbitrary cancellation with the other block $h$.
Consequently $V_k A_k\subseteq L_k\cap L_h$, and
$$
\dim A_k\le\dim K_k+\dim(L_k\cap L_h)
=n_k+\ell_h-5\le H-6. \tag{3}
$$

## 2. The dimensions force distinct directions

If $\dim K_k=1$, the two columns $\operatorname{Re} z^2$ and
$\operatorname{Im} z^2$ are independent. Indeed, write
$z\bar w=\delta r$ for a real kernel generator $r$ and complex scalar
$\delta$, using (1). If the two columns were dependent, all $z_j^2$
would lie on a single real line in $\mathbb C$. Then
$$
z_jw_j=\frac{z_j^2}{|z_j|^2}\overline{z_j\bar w_j}
\quad (z_j\ne0)
$$
would also lie on a single real line as $j$ varies. Zero entries do not
change this. That contradicts the two independent output columns in (1).
The same argument applies to $w^2$ by exchanging the two inputs.

At least one kernel is a line, since both are nonzero and
$\dim K_1+\dim K_2=H-\ell_1-\ell_2\le3$. For that block the preceding
argument and (3) force $H=8$, $\dim A_k=2$, and $\ell_h=n_h-1$.
In particular no smaller single-frequency fit exists. The other kernel is
therefore also a line, so equality holds throughout (3) for both blocks.
Equality in the first inequality requires $K_k\subseteq A_k$, by
rank-nullity on $V_k|_{A_k}$. Hence in each block
$$
K_k\subseteq A_k
=\operatorname{span}\{\operatorname{Re} z^2,\operatorname{Im}z^2\}
=\operatorname{span}\{\operatorname{Re} w^2,\operatorname{Im}w^2\}.
\tag{4}
$$

Equation (4) implies $z_j=0$ exactly when $w_j=0$, excluding one-sided
units. It also expresses $t_jz_j$ and $z_j\bar w_j$ as real-linear
functions of $z_j^2$ uniform across the block. For the second expression
use (1) and $K_k\subseteq A_k$.

If $z_j=\lambda z_i\ne0$ for a real scalar $\lambda$, both expressions
scale by $\lambda^2$. Thus $t_j=\lambda t_i$ and $w_j=\lambda w_i$.
The two preactivations are proportional and their squares can be combined
by replacing $B_i$ with $B_i+\lambda^2B_j$ and deleting unit $j$.
This would give a smaller single-frequency fit, already excluded.
Two constant units could likewise
be merged. Therefore at least seven units are nonconstant, and some block
contains at least four distinct real lines $\mathbb Rz_j$.

## 3. Four directions leave no linear term

In this block there is a real-linear $T:\mathbb C\to\mathbb C$ with
$t_jz_j=T(z_j^2)$ by (4). Thus
$$
Q(z)=\operatorname{Im}\big(T(z^2)\bar z\big)
$$
is a homogeneous real cubic in the two coordinates of $z$ vanishing on
at least four distinct lines through the origin. It must be identically
zero, since each line contributes a distinct linear factor. Evaluating
at $1$ and $i$ makes $T(1)$ both real and purely imaginary. Evaluating
at $1+i$ and $1-i$ puts $T(i)$ on two distinct lines as well.
Hence $T=0$.

This block has zero $X$ coefficient. At that same one-input frequency,
the other block contributes its doubled harmonic or conjugate, because
$2\cdot 1=2$ and $2\cdot 2=-1$ modulo five. Its readout must therefore
kill both real columns of its $z^2$. By (4) these are independent and
its kernel is a line. This contradiction excludes $H\le8$. ∎

### Boundary check

The [standard nine-unit fit](https://www.cslib.io/cslib-frontier/CslibFrontier/MachineLearning/SingularLearning/ModularAddition/Fourier.html)
works directly. For each $k=1,2$, abbreviate the sine and cosine at angle
$2\pi k a/5$ by $s_a,c_a$, and likewise for other arguments. Four squares give
$$
(c_a+c_b)^2+(s_a-s_b)^2=2+2c_{a+b},\qquad
(s_a+c_b)^2+(c_a+s_b)^2=2+2s_{a+b}.
$$
A ninth constant square lets the readout subtract the offsets and supply
the constant Fourier term. With the sum below over $k=1,2$, output coordinate $r$ is
$(1+2\sum_k(c_{a+b}c_r+s_{a+b}s_r))/5$, using the values at each $k$.
This equals $1$ at $r=a+b$ and $0$ elsewhere by the finite geometric sum.

## 4. Stronger consequence for the individual input tables

This additional deduction goes beyond the registered hypothesis.
Suppose each individual table still has at most one nonzero frequency pair,
but the two tables of a unit may use different pairs. Call a unit mismatched
if both tables are nonconstant and their frequency pairs differ. Put every
other unit in a block as in Section 1. Delete inactive units as before.

The mismatches cannot affect (1), since their mixed terms have distinct
absolute input frequencies. Thus (2) still requires at least three units
in each block. If $H\le8$, at most two mismatches remain. At least one
must be present by Sections 1–3. For a mismatch with ordered frequencies
$(k,h)$, the coefficient at $(k,h)$ is a nonzero complex scalar times
its nonzero real output column. The target coefficient vanishes there.
Only another mismatch with the same ordered frequency pairs can cancel
it. Hence there are exactly two such units and their output columns are
real-proportional.

Now $n_1=n_2=3$, so (2) forces $L_k=P_k$ and $\dim K_k=1$. The mismatch
outputs span a line $D$. Since all outputs together span $\mathbb R^5$,
the sum $P_1\oplus P_2\oplus D$ is direct. Consequently each block must
annihilate its own nonconstant one-input coefficients, even where the other
units share that frequency. But Section 2 showed directly from (1) that
a one-dimensional kernel forces the two columns of $z^2$ to be independent.
They cannot both belong to the kernel.

Thus every exact width-eight fit has an active unit in which **at least one**
of its two tables contains both nonzero frequency pairs. The argument says
nothing about whether both tables of that unit must mix.
