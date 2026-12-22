# Exact cost of a signed Fourier construction

**Paper result.** For every odd $p\ge3$, the dictionary below computes
exact one-hot addition modulo $p$ with minimum width
$$
H_D(p)=2p-1-\mathbf 1_{3\mid p}-\mathbf 1_{5\mid p}.
\tag{1}
$$
This gives an upper bound for unrestricted real quadratic adders.
Only the lower bound uses the dictionary restriction. The application
was sketched before registration. Its global rank argument uses the
[reviewed E014 proof](../E014-graphs/PROOF.md) for several simultaneous
cycles. There is no inference that separate rank lower bounds add.

## The model and the signs

We prove the formula first in terms of characters. Let $G$ be a finite
abelian group of odd order $n\ge3$ with additive notation. Choose one
character from each nontrivial conjugate pair, writing
$\chi_k=C_k+\mathrm i S_k$. There are $m=(n-1)/2$ pairs. For a cyclic
group one may take $\chi_k(a)=\exp(2\pi\mathrm i k a/p)$ and
$1\le k\le (p-1)/2$. Squaring is a permutation of the characters,
since doubling is invertible on $G$. Write
$\chi_k^2=\chi_{\sigma(k)}^{\epsilon_k}$, $\epsilon_k\in\{1,-1\}$.

We need exactly the vector $e_{a+b}$ in $\mathbb R^G$ on every input.
A unit squares the sum of a real table of $a$ and a real table of $b$.
A paid constant $1^2$ and the following $2m$ squares are always present.
Subscripts on $C,S$ in this table are all $k$.

| $\epsilon_k$ | $A_k$ | $B_k$ |
|---|---|---|
| $+1$ | $(S(a)+S(b))^2$ | $(C(a)-C(b))^2$ |
| $-1$ | $(C(a)+C(b))^2$ | $(S(a)-S(b))^2$ |

Write $D_k=C_k-S_k$ and $Z_k=D_k(a)+D_k(b)$. Any additional units are
squares of arbitrary real affine forms of the full vector $Z$.
Each is a legitimate neuron since its offset may be placed in its first
table. The real linear readout is arbitrary. There is no free output bias.

For $x=a+b$, the exact relations are
$$
\begin{aligned}
2C_k(x)&=\epsilon_k(2-A_k-B_k),\\
2S_k(x)&=2+A_k-B_k-(Z_k^2-\epsilon_k Z_{\sigma(k)}).
\end{aligned}
\tag{2}
$$
Indeed $A_k+B_k$ has constant single-input terms summing to two, with
interaction $-2\epsilon_k(C_k(a)C_k(b)-S_k(a)S_k(b))$.
In $Z_k^2-A_k+B_k$ the interaction is always $-2S_k(x)$. At either
single input $t$ the remaining term is
$$
1-2C_k(t)S_k(t)+\epsilon_k(C_k(t)^2-S_k(t)^2)
=1+\epsilon_k D_{\sigma(k)}(t).
$$
Here the imaginary part of $\chi_k^2$ is $\epsilon_k S_{\sigma(k)}$.
This verifies both signs even when the pair maps to itself.

## A finite input grid that forces polynomial extraction

The functions $1,C_k,S_k$ form a real basis. For completeness, write
$G$ as a product of cyclic groups by the finite abelian structure
theorem. Every character is specified by choosing a root of unity at
each factor's generator. Distinct characters are orthogonal by summing
geometric series in each factor. Passing to the two real components
within each conjugate pair gives the claimed basis. The nonconstant
functions are centered, and their products across the two inputs are
independent.

If a network fits, read out each $S_k(x)$ using the weights $S_k(c)$
on its one-hot output coordinates. By (2), every corrected square
$Z_k^2-\epsilon_k Z_{\sigma(k)}$ then lies in the span of the adjustable
squares, the fixed helpers and the constant on the grid.

Suppose a degree-at-most-two polynomial
$Z^\top H Z+\ell^\top Z+h$, with $H$ symmetric, agrees on that grid
with some linear combination of the helpers and a constant. Subtract
both one-input means and add the grand mean. On the polynomial side
this gives $2D(a)^\top H D(b)$. On the other side each helper supplies
only a nonzero multiple of a single product $C_k(a)C_k(b)$ or
$S_k(a)S_k(b)$, with one helper for each such product.

Comparing **every** $C_j(a)S_k(b)$ coefficient yields $-2H_{jk}=0$.
This includes entries between different orbits and entries with $j=k$.
The remaining same-component products force all helper coefficients to
vanish. Varying just $a$ then forces $\ell=0$ by independence. Thus the
polynomial itself is constant.

Subtracting the adjustable readout for each corrected square in turn,
we conclude that the adjustable squares must realize the polynomials
$$
u_k^2-\epsilon_k u_{\sigma(k)},\qquad u\in\mathbb R^m,
\tag{3}
$$
modulo constants on the entire real space. This implication uses the
specific helpers and projections, and does not assume that the finite
set of $Z$ values contains an open set.

## Matching construction and global lower bound

Conversely a joint realization of (3) suffices. Feed it $Z$ and use the
paid constant for every offset in the readout. Formula (2) gives all
character components and the output at $c$ is
$$
\frac{1+2\sum_k(C_k(x)C_k(c)+S_k(x)S_k(c))}{n}
=\mathbf 1_{\{x=c\}}
$$
by the same character sum. This defines real output vectors.

Let $f$ and $s$ count fixed points and two-cycles of the permutation
$\sigma$. Apply the permutation case of [E014](../E014-graphs/PROOF.md)
once to (3), with nonzero weights $-\epsilon_k$. The exact number of
adjustable squares is $2m-f-s$. The result permits arbitrary mixing
between distinct cycles. To see attainment directly, use the following
lists with the one common constant.

* At a fixed pair, complete the square
  $(u_k-\epsilon_k/2)^2$ and subtract $1/4$.
* For a two-cycle with weights $\lambda_1,\lambda_2$, rescale the
  variables by $u_i=h_i v_i$ with $h_1^3=\lambda_2\lambda_1^2$ and
  $h_2=-h_1^2/\lambda_1$. This gives $h_1^2(v_1^2-v_2)$ and
  $h_2^2(v_2^2+v_1)$. The [three E002 squares](../E002-eight/PROOF.md)
  realize both. This rescaling allows either choice of representative.
* On longer cycles use $(u_k\pm1)^2$ for each coordinate. Half the sum
  minus one gives the square and a quarter of the difference gives the
  linear term.

Counting all units gives $1+2m+2m-f-s=2n-1-f-s$.

## Counting short cycles

A nontrivial pair is fixed just when $\chi^2=\bar\chi$, or $\chi^3=1$.
A pair of period dividing two satisfies $\chi^4=\chi$ or
$\chi^4=\bar\chi$. The first case is already fixed. The second gives
a nontrivial character of order five, hence exact period two on pairs.
There are two characters per fixed pair and four per two-cycle.

For a positive integer $q$ let $G[q]=\{x\in G:qx=0\}$. Each cyclic
factor of order $d$ contributes $\gcd(d,q)$ choices of character killed
by $q$ and equally many elements killed by $q$. Multiplying over the
factors proves the equality of torsion counts without identifying
individual elements with characters. The resulting exploratory formula is
$$
H_D(G)=2n-1-\frac{|G[3]|-1}{2}-\frac{|G[5]|-1}{4}.
\tag{4}
$$
For the cyclic group, each of the two subtracted terms is exactly the
corresponding divisibility indicator, proving (1).

## Boundary checks

| Group | Cycle lengths on pairs | Fixed | Swaps | Exact dictionary width |
|---|---|---:|---:|---:|
| $C_3$ | 1 | 1 | 0 | 4 |
| $C_5$ | 2 | 0 | 1 | 8 |
| $C_7$ | 3 | 0 | 0 | 13 |
| $C_9$ | 3, 1 | 1 | 0 | 16 |
| $C_3\times C_3$ | four of length 1 | 4 | 0 | 13 |
| $C_{15}$ | 4, 2, 1 | 1 | 1 | 27 |
| $C_{17}$ | 4, 4 | 0 | 0 | 33 |
| $C_{25}$ | 10, 2 | 0 | 1 | 48 |
| $C_5\times C_5$ | six of length 2 | 0 | 6 | 43 |

At three the fixed sign is negative. At five choose $1,2$ to recover
the E002 signs and all eight units. At seven choose $1,2,4$ for three
positive signs, recovering [E008](../E008-cycle-three/PROOF.md). At
nine the nonfixed representatives run $1,2,4$ and pair $3$ is fixed.
At fifteen the orbits are $(1,2,4,7),(3,6),(5)$. At seventeen they
are $(1,2,4,8),(3,6,5,7)$ with representatives reduced up to sign.
At twenty-five the order-five pairs are $5,10$ and the other orbit
runs $1,2,4,8,9,7,11,3,6,12$. In the two repeated-factor examples
all nonidentity characters have order three or five, respectively.

Compared with [one-side purity](../E006-cycles/PROOF.md), the cyclic
dictionary saves one further neuron precisely when five divides the
modulus. In these cases every unrestricted minimum must have a mixed
table on each side, because it is at most this constructed width. The
two witnesses need not be identified by that inequality. At five the
separate count argument goes further. At seven (1) leaves unrestricted
widths eleven and twelve open. Neither (1) nor (4) is a universal
lower bound on arbitrary lookup tables.
