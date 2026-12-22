# Adding vectors over the five-element field

**Paper theorem.** Let $G=\mathbb F_5^r$ for $r\ge1$, let $N=5^r$
and put $q=(N-1)/4$. Require the **whole one-hot vector** $e_{s+t}$
for every $s,t\in G$:
$$
\sum_{j=1}^H V_j\big(u_j(s)+v_j(t)\big)^2=e_{s+t}.
$$
The real tables can depend on every coordinate, the readout vectors
are real, and there is no free bias.

| Quantity | Exact value |
|---|---:|
| Minimum width | $1+7q$ |
| Least number of active neurons mixing both input tables at that width | $3q$ |
| Minimum width with every active table on a specified side pure | $1+8q$ |

A table is pure if its nonconstant Fourier support lies in at most
one conjugate pair. It may have any offset. A simultaneous mixer has
at least two such pairs in each input table. The readout column of
an active neuron is nonzero. At minimum width the preactivation cannot
vanish identically either, since that would allow deletion.

There is also a structural conclusion. In **any** optimal circuit
remove any one readout column of nonzero sum by the projection below.
The remaining $7q$ actual neurons split into groups of seven, one
per line in the dual vector space. Each group's centered tables on
both sides and its projected output frequencies use only its own line.
At least three neurons there mix both tables. The matching construction
uses exactly three per group. We do not classify larger counts.

This is a retrospective paper audit of exploratory arguments. The
[scalar statements](../../../../proofs/Scope.lean) for $r=1$ are verified
in Lean. The transfer, rigidity and theorems for arbitrary $r$ are
paper results. Vector addition here is a different problem from cyclic
addition modulo $5^r$ when $r>1$.

## 1. Characters and the upper bounds

Write $\omega=\exp(2\pi i/5)$. The characters are
$\chi_a(s)=\omega^{a\cdot s}$, with $a\in G$ using standard coordinates
to label the dual. Orthogonality follows by multiplying $r$ geometric
sums. The $N$ characters thus form a basis. In particular every
nonconstant pair $[a]=\{a,-a\}$ gives two real basis functions.
There are $m=2q$ pairs. Each dual line has four nonzero elements
$a,2a,-a,-2a$, giving exactly two pairs interchanged by doubling.

Choose one nonzero $a$ per line. Apply the
[eight-neuron construction at five](../E002-eight/PROOF.md) to the
scalar inputs $a\cdot s,a\cdot t$. It supplies both
$\chi_a(s+t)$ and $\chi_{2a}(s+t)$ by real and imaginary parts.
Use the same constant square for every line, paying just once.
Inverse Fourier synthesis gives coordinate $h$ as
$$
\frac{1+2\Re\sum_{[j]}\overline{\chi_j(h)}\chi_j(s+t)}{N},
$$
with $j=a,2a$ on each line. This costs $1+7q$. Every line supplies
four single-pair squares and three squares with both pairs on both
sides. These mixed rows have nonzero readout by the nonzero sine
coefficients of the construction and independence of the output
characters. Thus $3q$ simultaneous mixers suffice.

Using instead the [four pure squares per pair](../E006-cycles/PROOF.md)
and one shared constant gives $1+8q$. Each square is pure on both sides.

## 2. Unrestricted width and its equality conditions

Fix any column $V_e$ of nonzero sum. Such a column exists since the
target has sum one. Put $S(w)=\sum_h w_h$ and write $Z(s)$ for the
$m$ character representatives above, viewed in the real space
$D=\mathbb C^m$. For $F(w)=\sum_h w_hZ(h)$ apply
$F-F(V_e)S/S(V_e)$ to the identity. This removes that column, leaving
$n=H-1$ neurons with output $Z(s)Z(t)-d$ for a constant vector $d$.

Center the tables separately and write the preactivation as
$\tau_j+x_j(Z(s))+y_j(Z(t))$ for real forms $x_j,y_j$ on $D$.
Subtracting both marginal averages and restoring the grand average
gives the interaction identity on all of $D$ by bilinearity and
Fourier spanning. With $C$ twice the projected readout, the row
tensors $x_j\otimes y_j$ under $C$ give coordinatewise complex
multiplication. Also
$$
CL=CR=0,
$$
where $L,R$ are the matrices of nonconstant single-input coefficients
of the squared preactivations, including the offsets.

**Pass to an independent interaction basis.** Let $\rho$ be the
rank of the $n$ interaction tensors. Choose a basis from them and
express the multiplication outputs in it, padding with zero columns
off the chosen basis. Denote this new readout by $C'$. Since each
row of $C'-C$ is a dependence of the tensors,
$$
\operatorname{rank}[C'L\ \ C'R]\le n-\rho. \tag{1}
$$
Group the output pairs by connectivity of overlapping supports in
$C'$. By [E021, Section 2](../E021-growth/PROOF.md), a component
on $h$ pairs needs at least $4h-1$ basis terms. At equality its
slopes use only the $h$ planes and the tight-support conclusions of
that lemma hold. This lemma applies verbatim to the vector group.
Its input is the multiplication identity on $\mathbb C^m$ as a real
algebra with independent terms, and its proof uses only the two
signed coordinates per complex plane. It does not use cyclic indexing
of the input group.

Call a component saving if it uses $4h-1$ terms. Let $s$ count saving
singletons, $b$ saving components on two or more pairs, and $k$ lines
on which both pairs are saving singletons. Then
$$
\rho\ge4m-s-b,\qquad s+2b\le m,\qquad 2k\le s. \tag{2}
$$
A saving singleton uses three pure terms. Its left error in $C'L$ has
a nonzero block at the doubled pair. Indeed the three left directions
are distinct by the rank-two multiplication slice after annihilating
any one of them. Their squared Fourier coefficients span two real
columns since complex squaring pulls a line back to at most two lines.
The readout to this plane has rank two and kernel dimension one.
Offsets affect only the original pair since no pair is fixed.
The same holds on the right.

Select one singleton from each of the $k$ complete lines of singletons,
and every other saving singleton. Their $s-k$ doubled blocks lie on
distinct lines, and each selected output's possible error lies within
its own line. Thus **separately on each side**
$$
\operatorname{rank}(C'L),\ \operatorname{rank}(C'R)\ \ge s-k.
$$
Equations (1) and (2) imply
$$
n\ge\rho+s-k\ge4m-b-k\ge4m-m/2=7q.
$$
The construction attains this. The argument allows arbitrary mixing
between different dual lines.

At equality every inequality above is tight. Thus $2k=s$ and
$s+2b=m$. All components are saving, each has one or two pairs, and
every saving singleton belongs to a complete line of singletons.
There are no unused independent terms, since any such term would
increase $\rho$ above $4m-s-b$. We have
$$
n-\rho=k,\qquad
\operatorname{rank}(C'L)=\operatorname{rank}(C'R)=k. \tag{3}
$$

## 3. A two-pair group must stay inside a line

The selected singleton error rows span the entire row space of
$C'L$ by (3), and likewise on the right. All their frequencies are
confined to the $k$ singleton lines. Thus any other component has
zero errors at both of its doubled pairs, since those pairs lie
outside the singleton lines.

Suppose a saving two-pair component uses pairs $[a],[b]$ on different
lines. The local obstruction in [E022](../E022-leakage/PROOF.md)
excludes this. Here are the inputs needed to apply it in this setting.

* The seven independent rows use only the two planes. All subsets
  obey the rank inequality of E021 and each readout support is tight.
  Both pairs are nonfixed and both doubles lie outside these two pairs.
* The signed labels are elements of the dual group and multiplying
  characters adds their labels. Doubling is injective. As $a,b$ are
  independent vectors, neither double can arise from a cross term
  between the planes. The two doubled marginal columns on either side
  are precisely the two squared coefficients. They must be killed in
  both outputs by the preceding paragraph.
* The proof of the [two-pair obstruction in E021, Section 4](../E021-growth/PROOF.md)
  uses only these interaction, rank and doubled marginal hypotheses.
  Its case of right rank two on the nonzero set invokes the pure
  doubled marginal at one of the two pairs. Rank three first forces
  equal zero sets using interaction independence. Three common zeros
  are excluded by the other doubled marginal. With two common zeros
  or none, division on the common nonzero set makes the two quotients
  pair to zero. Here the quotients are just the two original
  coefficients at $b$ because the cross terms are absent, so the
  interaction identity pairs them to one. None of these steps uses
  an ordering or generator of the group.

Thus every seven-row component uses both pairs of one line. So far
this concerns $C'$ and the basis terms only.

## 4. From the basis back to the actual network

Let $P$ be the matrix of row tensors in Section 2. Its left kernel $A$
has dimension $k$. Each of the two maps
$$
A\longrightarrow\{\text{nonconstant coefficients}\},\qquad
w\longmapsto wL\quad\text{or}\quad w\longmapsto wR
$$
is injective. Indeed their images contain the respective row spaces
in (3) since $(C'-C)P=0$ and $CL=CR=0$. In particular **no row
tensor is zero**. If one slope were zero, the row selector would
belong to $A$ and map to zero under the map for that side.

By Sections 2 and 3 the basis tensors are supported in diagonal
blocks, one per component. The same holds for their span. A nonzero
decomposable tensor in that span has both factors confined to a
single common block. Otherwise a pair of nonzero projections of
its two factors would give a nonzero off-diagonal block. This
puts **every** row in one component, including all $k$ dependent
rows. On a line of singletons this even confines a row to one pair.
The two single-input errors of any such row are confined to its line,
since a line is closed under addition of labels.

Each line of singletons needs a dependent row. Otherwise its six
basis tensors are the only ones on that line. Restricting the
interaction equations to those diagonal blocks forces all six actual
readout columns in $C$ to equal those in $C'$ by independence.
The doubled error of a singleton would survive, because no rows
from other lines can contribute a marginal there. This contradicts
$CL=0$. There are exactly $k$ dependent rows in total, so there is
one per line of singletons and none elsewhere.

**Recover a scalar adder.** Take the two complex outputs on a line
with representative $a$. Average the projected network separately on
the fibers of $a\cdot s$ and $a\cdot t$. A row on this line depends
only on those two scalars. A row on a different line becomes a
constant, since the other linear functional is uniform on each fiber
and the two inputs are averaged independently. Thus the seven rows
of the chosen line alone give the two characters of the scalar sum
up to additive constants. One extra square of the constant $1$
supplies both corrections and the scalar DC term for Fourier inversion.
This is an eight-unit one-hot adder on all of $\mathbb F_5$, since
the linear functional is onto.

If $k>0$, apply this to a line of singletons. All seven rows there
are pure on both sides, as is the added constant. This contradicts
the [verified scalar pure minimum](../../../../proofs/Scope.lean)
of nine (the theorem PhaseAudit.pure_width). Hence $k=0$.

Consequently $n=\rho$, $C=C'$ and the actual projected readout
respects the partition into seven rows per line. The eliminated
column was arbitrary among those with nonzero sum. This proves the
projection assertion without assuming anything about the eliminated
neuron's tables.

Apply the [verified scalar count](../../../../proofs/Scope.lean)
(PhaseAudit.sharp) to each recovered eight-unit circuit. At least
three active rows in each must mix on both sides. The added constant
cannot count. Pullback by the surjective linear functional preserves
the two distinct conjugate pairs and their coefficients. The mixed
rows remain active in the original circuit, since a nonzero local
readout requires a nonzero projected column and hence a nonzero
original column. The groups are disjoint. This proves the universal
lower bound of $3q$ even ignoring the eliminated neuron. Section 1
attains it.

## 5. The separate one-sided restriction

Here is the transfer of the [E006 argument](../E006-cycles/PROOF.md).
No optimal-width decomposition is assumed. Drop rows with zero
readout and group the rest by the pure left pair $i$, placing left
constants arbitrarily. Use $H$ for the retained count. Write $z,w$
for the columns of coefficients of the chosen character in the left
and right tables of this block, and $t$ for the sum of the two means.
Other right coefficients are unrestricted. For the block readout
$V_i$, coefficient comparison at $(i,i)$ and $(i,-i)$ gives
$$
V_i(zw)=(\overline{\chi_i(h)})_{h\in G}/(2N),\qquad V_i(z\bar w)=0.
$$
Only this left block can contribute, by orthogonality. Thus its image
contains the real output plane $P_i$ and $c_i=\dim_{\mathbb R}\ker V_i
\ge1$. For $c_i=1$ the two real columns of $z^2$ are independent.
Otherwise $z\bar w$ lies on a fixed complex line entrywise and so
would $zw=(z^2/|z|^2)\overline{z\bar w}$ on nonzero entries,
contradicting the plane image. In particular the real span $D_i$ of
the images of the two columns of $z^2$ is nonzero in this case.

Let $j$ be the other pair on this line. On the left marginal the
double of $i$ can only come from $z^2$ in block $i$ and the offset
term $2tz$ in block $j$, up to conjugation. These must cancel, so
$D_i$ is also the real span of the latter images. Write $\mathcal R$
for the kernel of addition from the external direct sum of the
block images to $\mathbb R^N$. The target spans $\mathbb R^N$, hence
$$
H-N=\sum_i c_i+\dim\mathcal R.
$$
Each swap contributes $c_i+c_j$ and at least $\dim(D_i+D_j)$ more
through relations with opposite entries in its two slots. Different
swaps have disjoint slots. This pays at least four per swap unless
$c_i=c_j=1$ and $D_i=D_j$ is a single line.

In that exceptional case the preimage of the common line in each
block has dimension two. It equals the span of the two columns of
$z^2$ and contains those of $tz$ and $z\bar w$. The common-line
argument of E006 now applies within each block. For clarity, write
$tz=T(z^2),\ z\bar w=U(z^2)$ entrywise with real-linear maps.
Four distinct nonzero directions of $z$ force the homogeneous cubic
$\Im(T(z^2)\bar z)$ to vanish identically and hence $T=0$ by testing
$1,i,1+i,1-i$. This contradicts the nonzero incoming image. With
at most three directions, $w$ scales by the same real factor as $z$
on each nonzero direction by the identity for $U$. The real columns
from $z^2,z\bar w,zw$ have joint rank at most three, vanishing on
zeros of $z$ and scaling quadratically within each direction. Their
image has rank at most two since they include a nonzero kernel vector.
It contains $P_i$ and hence equals $P_i$. This puts the common line
in both independent planes $P_i,P_j$, impossible.

Therefore $H\ge N+4q=1+8q$. Exchanging the inputs gives the other
one-sided version. The construction in Section 1 meets both at once.

## 6. Checks and limits

On deleting the shared constant **from the displayed construction**,
the shift in output coordinate zero is $-1/N$ for every input pair.
Indeed all sine weights vanish there. On each line the coefficients
of the constant square in the two doubled cosines in E002 are $+2$
and $-2$, which cancel. Only the leading $1/N$ remains. This checks
the bias accounting independently of the lower bound.

| Dimension | Size | Lines | Minimum width | Least simultaneous mixers there | Pure-side minimum | Shift at zero |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 5 | 1 | 8 | 3 | 9 | $-1/5$ |
| 2 | 25 | 6 | 43 | 18 | 49 | $-1/25$ |
| 3 | 125 | 31 | 218 | 93 | 249 | $-1/125$ |

The [cyclic comparison](../E023-minor/PROOF.md) gives $45\le
H_{\min}(\mathbb Z/25)\le48$. The two groups of size 25 therefore
have different minimum widths. The exact cyclic value remains
open here. These statements concern exact representation and supply
no evidence about training or approximate fits.
