# Eight real neurons suffice

Let $C(x)+iS(x)=\exp(2\pi i x/5)$ and use subscripts to multiply the argument, as in $C_2(a)=C(2a)$. All weights below are real. We want the standard basis vector $e_{a+b}$, with indices taken modulo five. The imaginary part matters because it distinguishes a sum from its negative. Squaring a real projection introduces a second harmonic that we will use to recover that imaginary part.

## Construction

Write $Z_k=C_k(a)-S_k(a)+C_k(b)-S_k(b)$ for $k=1,2$.
Use these eight squared preactivations, indexed from zero to agree with [Eight.lean](Eight.lean).

| Unit | Before squaring | Nonconstant frequency pairs |
|---|---|---|
| 0 | $1$ | none |
| 1 | $S(a)+S(b)$ | 1 |
| 2 | $C(a)-C(b)$ | 1 |
| 3 | $C_2(a)+C_2(b)$ | 2 |
| 4 | $S_2(a)-S_2(b)$ | 2 |
| 5 | $Z_1+Z_2+3/4$ | 1 and 2 |
| 6 | $Z_1-2Z_2+3/2$ | 1 and 2 |
| 7 | $Z_1+Z_2/2+1/4$ | 1 and 2 |

Each row has the form $u_j(a)+v_j(b)$. Put its offset in the first table. Let $h_j$ be its square. Two linear combinations are

$$
\begin{aligned}
M &= -\tfrac23h_5+\tfrac1{15}h_6+\tfrac85h_7+\tfrac18h_0=Z_1^2-Z_2,\\
N &= \tfrac23h_5+\tfrac2{15}h_6-\tfrac45h_7-\tfrac58h_0=Z_2^2+Z_1.
\end{aligned}
$$

Both follow by expansion. For $x=a+b$ the four quantities below are the real and imaginary parts of the two characters, scaled by two.

$$
\begin{aligned}
2C(x)&=2h_0-h_1-h_2, & 2S(x)&=2h_0-M+h_1-h_2,\\
2C_2(x)&=h_3+h_4-2h_0, & 2S_2(x)&=2h_0-N+h_3-h_4.
\end{aligned}
$$

For example, in $Z_1^2-h_1+h_2$ the two cross terms give $-2S(a+b)$ and the two single-input parts sum to $2+Z_2$. In $Z_2^2-h_3+h_4$, the single-input parts give $2-Z_1$ because $4=-1$ modulo five. This is exactly the correction supplied by $M,N$.

For output coordinate $c$, sum $h_0$ and the four expressions above weighted respectively by $C(c),S(c),C_2(c),S_2(c)$, then divide by five. This is a linear function of the eight activations. Its value is

$$
\frac{1+2C(x-c)+2C(2(x-c))}{5}=\mathbf 1_{\{x=c\}}
$$

by the sum of fifth roots of unity. The constant costs one of the eight units.

## How to find the three mixed squares

The [public numerical candidates](https://github.com/Math-for-AI-Safety/MAIS/tree/f5f8b929714a117397be5d38b2777107733b8e3f/open-problems/O62/code/solutions) suggested grouping neurons by the Fourier support of their input tables. Their values are unnecessary for checking this construction.

We need $u^2-v$ and $v^2+u$ where $u=Z_1,v=Z_2$. Try $(u+rv+d)^2$. To recover both corrections modulo a constant and a common nuisance term, impose
$2d=r^2+r/2$ and $2rd=-1+5r/2$. Then
$$
(u+rv+d)^2=(u^2-v)+r^2(v^2+u)+r(2uv+u/2+5v/2)+d^2.
$$
The compatibility cubic is $(r-1)(r+2)(r-1/2)=0$. The three distinct roots give an invertible Vandermonde system. Extracting the constant and quadratic coefficients gives $M$ and $N$ above. This explains why three shifted squares replace the four remaining single-frequency squares.

## Scope of the formal check

The Lean proof constructs real tables via $t=\sqrt{(5+\sqrt5)/2}$ and the relation $t^4=5t^2-5$. It checks the addition and inversion identities algebraically, without assuming any trigonometric table is correct. Its theorem `width_eight` quantifies over the two residues and every output coordinate in `Fin 5`. The summation is over `Fin 8`. The output columns come from evaluating the decoder on each coordinate basis vector, and `readout` proves the weighted sum equals that decoder. The network contains no uncounted bias or postprocessing. The theorem `remove_constant` proves a shift of $-1/5$ in coordinate zero on every pair after one specified ablation. Other choices of seven neurons require a [separate lower bound](../E003-seven/PROOF.md).
