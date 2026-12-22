# E014 step 0 — predictions for the paper audit

The [registered formula](PREREG.json) predicts a zero residual
$2d-r-p-s_0$ for every graph. An edge goes from the output to the
coordinate it requests in its linear correction. Count as $p$ every
coordinate never requested. Count as $s_0$ each loop or two-cycle
with no outside predecessor. A single cycle of length at least three
has neither kind of saving, so its predicted saving $2d-r$ is zero.

The prespecified [boundary controls](README.md#boundary-controls)
specialize the formula as follows.

| Graph | $p$ | $s_0$ | Predicted $r$ |
|---|---:|---:|---:|
| Isolated vertex | 1 | 0 | 1 |
| Single loop | 0 | 1 | 1 |
| Isolated two-cycle | 0 | 1 | 3 |
| Directed path, $d\ge2$ | 1 | 0 | $2d-1$ |
| $1\to3,\ 2\to3$ | 2 | 0 | 4 |
| $1\to1,\ 2\to1$ | 1 | 0 | 3 |
| $1\leftrightarrow2,\ 3\to1$ | 1 | 0 | 5 |
| Two disjoint pairs, one loop, one isolated vertex | 1 | 3 | 8 |
| Directed triangle | 0 | 0 | 6 |
| Two disjoint directed triangles | 0 | 0 | 12 |

An upper bound must serve each requested linear coordinate and all
quadratic terms together. For the lower bound, adding the predicted
number of savings as unused squares should leave any shorter candidate
below $2d$. The critical implications to check are that minimal
deficiency forces tight supports, activity propagates to all predecessors,
and only isolated long cycles could then be active. Equal supports
along such a cycle should contradict independence of three coordinates.
The last row requires a single argument allowing slopes to mix both
triangles. Jacobian rank alone may fall under diagonal changes.
