# Sharing a correction across frequency pairs

**Paper theorem.** Let $p=2m+1\ge3$ be odd, $f=\mathbf1_{3\mid p}$ and
$g=\mathbf1_{5\mid p}$. In the arbitrary real quadratic lookup-table
architecture with exact one-hot addition and no free output bias,
$$
\boxed{H_{\min}(p)\ge 1+4m-\left\lfloor\frac{2m+3f+g}{5}\right\rfloor.} \tag{1}
$$
The leading term in the lower bound is $18m/5$, or $9p/5$ in terms
of the modulus. This is a retrospective paper audit of a proposed
extension to [E021](../E021-growth/PROOF.md). It has no Lean verification.

## The error whose rank must be paid for

Take any nonzero-sum column projection in E021. It leaves $n=H-1$
rows and recovers the nonconstant output characters up to constants.
The projected readout $C$ in real coordinates, scaled by two, must
implement the two-input interactions and kill all the nonconstant
single-input terms. Let $P$ be the matrix of row tensors of left and
right centered slopes. Write $r=\operatorname{rank}P$. Choose any
basis among these tensors, write the required interaction outputs
in that basis, and pad the resulting readout $C'$ by zero columns
on the other rows. Let $L,R$ be the matrices of left and right
nonconstant single-input Fourier coefficients of the squared
preactivations, including the contribution of the offsets. Then
$$
C'P=CP,\qquad C[L\ R]=0,\qquad
E=C'[L\ R]=(C'-C)[L\ R],\qquad \operatorname{rank}E\le n-r. \tag{2}
$$
Indeed all rows of $C'-C$ lie in the left kernel of $P$. We always
count **joint** rank over the reals. Each marginal frequency pair
indexes one column block containing cosine and sine for both inputs.
A block is present when at least one entry is nonzero.

All components below are defined by $C'$. Join output pairs whose
supports there intersect. Different components use disjoint basis
terms. An independent basis term with zero column in $C'$ contributes
to $r$ but is unnecessary in the component count. By E021 a component
on $h$ pairs uses at least $4h-1$ rows. Call a component saving if it
uses exactly that many. Its slopes on both sides are confined to
those pairs, each individual readout support is tight in the rank
inequality, and its rows alone implement those outputs' interactions.
Only (2) transfers the cost of the errors back to the actual circuit.

## A local test for seven rows

Write $[j]=\{j,-j\}$, $\sigma[j]=[2j]$. Doubling permutes all pairs.
Call a saving two-pair component eligible if neither pair is fixed and
the two do not form a complete doubling cycle. Denote them $[a],[b]$,
choosing the names so $[2b]$ is outside both pairs.

**At least one of the blocks $[2a]$ and $[2b]$ is present in the
component's rows of $E$.** We check exactly which marginal hypotheses
are used in [E021, Section 4](../E021-growth/PROOF.md).
Assume both blocks vanish for these four real output coordinates.

* The component's seven interaction tensors are independent, tight
  as a whole and on individual readout supports, by E021, Section 2.
  The kernel of the restricted readout has dimension three. With
  $x,y$ the left coefficients at $a,b$ and $u,v$ the corresponding
  right ones, the left marginal at $2b$ is $y^2$ plus products of
  $\bar y$ with $x$ or $\bar x$, if the signed labels add to $2b$.
  The same formula holds on the right. These two columns are in the
  kernel. No coefficient of an offset occurs at this frequency.
* If $y$ vanishes on a nonempty set, the rank of the right slopes
  on its complement is two or three as proved there. In the rank-two
  case one readout support of size at most four has one pure side.
  If that output is $b$, the proof needs just the vanishing of its
  pure right marginal at $2b$. If that output is $a$, it needs just
  the pure left marginal at $2a$. The latter holds even when $[2a]=[b]$,
  because the input slope on that support uses only $[a]$, and
  $[2a]\ne[a]$. This is precisely the
  [local four-row obstruction](../E019-split/PROOF.md).
* At rank three the two zero sets must agree by interaction
  independence and the one-dimensional restriction of the kernel.
  Three common zeros force output $a$ to use those three pure rows
  alone. Its doubled marginal at $2a$ rules that out. With two common
  zeros the output at $b$ vanishes there. In this last case and in
  the case without zeros, E021 divides the two marginals at $2b$ on
  the common nonzero set. Their pairing under the $b$ readout equals
  both zero and one by tightness and the matched product. It uses
  only the two columns at $2b$ and the interaction equations.
  Starting with zeros of $v$ exchanges the input sides.

Thus the contradiction in that proof requires only the two specified
doubled blocks. No marginal from another frequency is needed. Nor
does the proof require the whole modulus to be coprime to fifteen.
That hypothesis in E021 ensured a suitable choice of $b$ and no
fixed pairs. Here both properties are imposed locally. In particular
the test permits signed cross terms when $[3b]=[a]$.

**Choose one marker per eligible component** at a doubled block where
it has a nonzero error. Distinct components mark distinct blocks since
doubling is a permutation. Neither of the two doubles of a given
component can be marked by a different one. A row of $E$ in this
component is supported among at most the six pairs
$$
[a],\ [b],\ [2a],\ [2b],\ [a+b],\ [a-b]. \tag{3}
$$
Indeed each square has slopes confined to $[a],[b]$. The first two
entries allow offsets. The two doubled entries are distinct and just
one of them is marked, so this row touches at most **five marked
pairs**. Coincidences among entries in (3) can only reduce the count.
This test does not assign markers to the original readout $C$.

## Count paths and cycles of saving singletons

On the nonfixed pairs having a saving singleton, let $S$ be the set
of such pairs and $s=|S|$. The directed graph on $S$ retaining the
edges of $\sigma$ within $S$ consists of paths, including isolated
vertices, and cycles. Let $P_0$ count paths, $c$ count cycles of
length at least three and $k$ count two-cycles. Then
$$
s\ge P_0+3c+2k,\qquad |S\setminus\sigma S|=P_0.
$$
The rows of $E$ for these singleton outputs vanish outside the column
blocks $S\cup\sigma S$. As proved in E021, each such triple has a
nonzero block at its doubled pair on the left. Deleting one vertex
per complete cycle and using the remaining vertices in topological
order gives a triangular minor of size $s-c-k$ on those rows.
In particular their joint rank is at least $s-c-k$.

There are $t$ eligible two-pair components. None of their markers
lies in $\sigma S$, since their source pairs are disjoint from $S$.
Consequently deleting all column blocks in $S\cup\sigma S$ loses at
most $P_0$ markers. Project the row space onto just the remaining
marked columns. All singleton rows under discussion now vanish.
The eligible output rows still cover at least $t-P_0$ different
markers, since each surviving marker has a nonzero entry in one of
its own rows. Choose a basis **from those projected eligible rows**.
The union of its supports contains every surviving marker. Otherwise
that coordinate block would be zero throughout their span. Each
chosen row touches at most five markers by (3). Thus the projection
has rank at least $(t-P_0)/5$, a valid lower bound even when negative.

Rank-nullity on the row space now gives
$$
n-r\ge\operatorname{rank}E\ge s-c-k+(t-P_0)/5. \tag{4}
$$
The singleton minor lies in the kernel of projection in the sense
that its independent rows vanish there. The other rank comes from
the image. This accounts for overlap of the original errors without
adding ranks of two arbitrary restrictions.

## Total savings

Let $x$ count saving fixed singletons, $a_0$ count saving two-pair
components containing a fixed pair, $b_0$ count those that are complete
swaps, and $v$ count saving groups of at least three pairs. Then
$$
x+a_0\le f,\qquad k+b_0\le g.
$$
Indeed the only nonzero fixed labels have order three. A pair in
a genuine two-cycle has order five since $4j=\pm j$ and it is not
fixed. A cyclic group has just two order-five pairs when five divides
its order, and these form a single swap.

The component count and (4) give
$$
\begin{aligned}
r&\ge4m-(x+s+t+a_0+b_0+v),\\
4m-n&\le x+a_0+b_0+v+\tfrac45 t+c+k+\tfrac15 P_0.
\end{aligned}
$$
Now $c+k+P_0/5\le 2s/5+k/5$ by the path and cycle counts, and
$$
m\ge x+s+2(t+a_0+b_0)+3v.
$$
Paying $2/5$ for each pair in the latter inequality leaves at most
$3x/5+a_0/5+(k+b_0)/5$ unaccounted for on the savings side. This is
at most $(3f+g)/5$. Therefore $4m-n\le(2m+3f+g)/5$.
The savings are integral, and $H=1+n$, proving (1).

## Comparison and controls

There are $f$ order-three pairs and $2g$ order-five pairs, disjoint,
so $m\ge f+2g$. Equivalently $(2m+3f+g)/5\le(m+f)/2$, proving that
(1) implies the E021 base bound at every odd order. When $m$ is
even and $p$ coprime to fifteen, $2m/5<m/2$ with the latter integral.
The floor therefore gives at least the extra unit from E021 as well.

| Modulus | Pairs | E021 including extra case | Bound (1) | E015 construction |
|---:|---:|---:|---:|---:|
| 3 | 1 | 4 | 4 | 4 |
| 5 | 2 | 8 | 8 | 8 |
| 7 | 3 | 12 | 12 | 13 |
| 9 | 4 | 15 | 15 | 16 |
| 11 | 5 | 19 | 19 | 21 |
| 13 | 6 | 23 | 23 | 25 |
| 15 | 7 | 25 | 26 | 27 |
| 17 | 8 | 30 | 30 | 33 |
| 25 | 12 | 43 | 44 | 48 |
| 31 | 15 | 54 | 55 | 61 |

The construction column uses [E015](../E015-signed/PROOF.md). At three
the fixed singleton costs one exception. At five a saving swap is
possible, so requiring an error there would incorrectly exclude the
known eight-unit solution. At fifteen the two exceptional orbits are
disjoint, and the bound gives twenty-six against a construction of
twenty-seven. At twenty-five the one swap accounts for two of the
twelve pairs. All other pairs are outside short cycles. No row of
this table settles unrestricted width at a modulus larger than five.
