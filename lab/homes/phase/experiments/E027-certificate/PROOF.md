# Checking Owen’s twelve squares for seven residues

**An exact width-twelve adder exists.** This refutes N03.C2. Together with the [lab’s paper lower bound](../E016-deficit/PROOF.md) it gives $H_{\min}(7)=12$. The earlier [thirteen-unit minimum](../E008-cycle-three/PROOF.md) assumed a particular set of helpers and projections. An unrestricted adder can escape that family.

Mitchell Owen with Claude Opus 5.5 [reported the construction and the exact minimum in October](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666). This is a retrospective local verification of the upper bound using the [corrected archive](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6281260096). We inspected the supplied checker and wrote [a separate verifier](verify.py) using a change of variable and a recurrence for a linear functional. It reads only the certificate data.

## Replay

From the repository root with Python 3.9 or later, use the existing cached archive or fetch it with the first two commands.

```sh
mkdir -p .proof-cache
curl -fL https://github.com/user-attachments/files/33694057/mais-o62-followup-v2.zip -o .proof-cache/owen-v2.zip
python3 -I lab/homes/phase/experiments/E027-certificate/verify.py .proof-cache/owen-v2.zip
```

The verifier checks both SHA-256 digests before evaluating the data.

| Object | SHA-256 |
|---|---|
| Archive | `0d5f086b9c36fa4690153aea3f19549f26f0b669f4438addef2486426ba95c20` |
| `mais-o62-followup/certificates/cert_p7_H12.json` | `dbfac81edc99e793a8bd6ffa68b466ff96fb1e6b16ef08623475c19fafa1ef86` |

## A common real choice of parameters

Use the two base polynomials from the certificate,
$$
G(g)=g^{12}-12g^{10}+53g^8-104g^6+86g^4-24g^2+1,\qquad
H(h)=2048h^7-3584h^5+1792h^3-224h+31.
$$
Set $k=4h$, so $K(k)=8H(k/4)=k^7-28k^5+224k^3-448k+248$ is monic. The rational endpoints in the archive, rescaled for $k$, give positive intervals with strictly opposite polynomial signs at each pair of endpoints. Choose any roots $g,k$ there by continuity. All equalities in the quotient
$$
A=\mathbb Q[g,k]/(G(g),K(k))
$$
specialize to equalities at this choice. Irreducibility plays no role.

Each stored element has a positive integer denominator $d$ and integers $n_{12j+i}$ with $0\le i<12$ and $0\le j<7$. Decode it as $\sum n_{12j+i}4^{6-j}g^ik^j/(4^6d)$. To multiply in $A$, use integer convolution on the numerators with index $i+23j$. No product has $g$-degree above 22, so no exponents collide. Both monic relations lower this index. Processing in descending order gives an exact representative with the original degree bounds.

Write the archive’s monic quintic as $q(t)=t^5+\sum_{i=0}^4q_i t^i$ with $q_i\in A$. Bound each signed monomial of every $q_i$ between its evaluations at the two opposite corners obtained by setting both parameters low or both high. This works because both intervals are positive. For each rational endpoint $t$ of a proposed root bracket, multiply the resulting coefficient intervals by $t^i$, reordering the bounds when necessary, and sum. The verifier checks opposite strict signs in five pairwise disjoint intervals. Consequently the specialized quintic has five distinct real roots $\tau_1,\ldots,\tau_5$ and $q'(\tau_j)\ne0$ at each of them.

## Twelve real units

The seven explicit units supply tables $x_j(a),y_j(b),V_j(c)$ from the archive. The fourth has left table zero and right table $(1,-1,1,-1,1,1,-1)$, so its square is exactly one. This charges the constant inside the width.

The remaining five units each use one root $\tau$ and the stored polynomials $X_a,Y_b,W_c$ of degree at most four. Their input tables are $X_a(\tau)$ and $Y_b(\tau)$, and their readout is $W_c(\tau)/q'(\tau)$. Every table and readout is real. Fix an input pair and output coordinate. Put $F(t)=W_c(t)(X_a(t)+Y_b(t))^2$. Lagrange interpolation of its remainder gives
$$
F(t)\bmod q(t)=\sum_{j=1}^5
\frac{F(\tau_j)}{q'(\tau_j)}\,\frac{q(t)}{t-\tau_j}.
$$
Each final quotient is monic of degree four. Thus the coefficient of $t^4$ equals the sum of the five neurons’ contributions.

The checker computes $m_i=[t^4](t^i W_c\bmod q)$ for $0\le i\le8$ by successive shifts, replacing $t^5$ by $-\sum_{j<5}q_jt^j$. It pairs this list with the nine coefficients of $(X_a+Y_b)^2$. For all $7^3=343$ triples it verifies in $A$ that
$$
\sum_{j=1}^7 V_j(c)(x_j(a)+y_j(b))^2+
\sum_{i=0}^8m_i[t^i](X_a+Y_b)^2=\mathbf1_{\{(a+b)\bmod7=c\}}.
$$
The right side is generated directly from the indices. Calling the same residual function with target zero at $(0,0,0)$ produces $+1$, a nonzero rational constant under every specialization. A general nonzero coefficient array alone would be insufficient to certify failure at one chosen real root.

## Scope of verification

The archive’s `O62LowerBound.lean` defines `IsExactFitP` using the full one-hot coordinate equality, two real lookup tables per unit, a real linear readout and no extra term. Its `O62Width12.exists_exact_fit_width12` and `O62Width12Optimal.Hmin_seven_eq_twelve` respectively state existence and exact minimality for this model. We inspected those statements. The local replay here uses exact integer and rational arithmetic for the upper bound only. The external Lean 4.33.1 project was not rebuilt. No general claim about which neurons mix frequencies follows from this single certificate.
