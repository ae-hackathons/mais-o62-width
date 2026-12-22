"""Check the E028 Section 4 upper-bound construction numerically.

For G = prod Z/n_i, build: one shared constant unit; for each subgroup of order 3,5,7 of the dual,
the non-constant units of the base circuit for Z/ell pulled back along pi: G -> Z/ell; for every
remaining character pair, the four Fourier squares. Then solve for the readout by least squares and
report the residual of the one-hot target. Width should equal U - h.
"""
import itertools
import sys
from math import gcd

import numpy as np

owen = np.load(sys.argv[1])

def base_units(ell):
    """Return list of (left table, right table) on Z/ell for the non-constant units of the base circuit."""
    a = np.arange(ell)
    if ell == 3:
        C = lambda x: np.cos(2 * np.pi * x / 3)
        return [(C(a - t) - 1 / 8, C(a - t) - 1 / 8) for t in range(3)]  # offsets split; sum -1/4
    if ell == 5:
        C = lambda k, x: np.cos(2 * np.pi * k * x / 5)
        S = lambda k, x: np.sin(2 * np.pi * k * x / 5)
        Z = lambda k, x: C(k, x) - S(k, x)
        return [(S(1, a), S(1, a)), (C(1, a), -C(1, a)), (C(2, a), C(2, a)), (S(2, a), -S(2, a)),
                (Z(1, a) + Z(2, a) + 3 / 4, Z(1, a) + Z(2, a)),
                (Z(1, a) - 2 * Z(2, a) + 3 / 2, Z(1, a) - 2 * Z(2, a)),
                (Z(1, a) + Z(2, a) / 2 + 1 / 4, Z(1, a) + Z(2, a) / 2)]
    if ell == 7:
        L, R = owen["L"], owen["R"]
        return [(L[j], R[j]) for j in range(12) if j != 3]  # unit index 3 has square identically 1
    raise ValueError

def build(ns, drop=None):
    ns = tuple(ns)
    N = int(np.prod(ns))
    elems = list(itertools.product(*[range(n) for n in ns]))
    idx = {e: i for i, e in enumerate(elems)}
    E = np.array(elems)  # N x r
    def order(w):
        o = 1
        for wi, n in zip(w, ns):
            o = o * (n // gcd(wi, n)) // gcd(o, n // gcd(wi, n))
        return o
    def neg(w):
        return tuple((-wi) % n for wi, n in zip(w, ns))
    def mul(k, w):
        return tuple((k * wi) % n for wi, n in zip(w, ns))
    def phase(w):  # returns real array over G of sum w_i a_i / n_i (mod 1)
        return (E @ np.array([wi / n for wi, n in zip(w, ns)])) % 1.0
    covered = set()
    units = []  # list of (left table over G, right table over G)
    counts = {3: 0, 5: 0, 7: 0}
    zero = tuple(0 for _ in ns)
    for ell in (3, 5, 7):
        for w in elems:
            if w == zero or order(w) != ell or w in covered:
                continue
            sub = [mul(k, w) for k in range(1, ell)]
            covered.update(sub)
            counts[ell] += 1
            pi = np.rint(phase(w) * ell).astype(int) % ell  # chi_w(a) = exp(2 pi i pi(a)/ell)
            for (lt, rt) in base_units(ell):
                units.append((lt[pi], rt[pi]))
    npairs_rest = 0
    for w in elems:
        if w == zero or w in covered:
            continue
        covered.update({w, neg(w)})
        npairs_rest += 1
        th = 2 * np.pi * phase(w)
        Cw, Sw = np.cos(th), np.sin(th)
        units += [(Cw, Cw), (Sw, -Sw), (Sw, Cw), (Cw, Sw)]  # (C(a)+C(b)),(S(a)-S(b)),(S(a)+C(b)),(C(a)+S(b))
    units.append((np.ones(N), np.zeros(N)))  # the shared constant
    if drop is not None:
        units.pop(drop)
    H = len(units)
    # activation matrix over (a,b)
    A = np.empty((N * N, H))
    for j, (lt, rt) in enumerate(units):
        A[:, j] = ((lt[:, None] + rt[None, :]) ** 2).ravel()
    # target: one-hot of a+b
    sums = (E[:, None, :] + E[None, :, :]) % np.array(ns)
    tgt_idx = np.array([idx[tuple(s)] for s in sums.reshape(-1, len(ns))])
    T = np.zeros((N * N, N)); T[np.arange(N * N), tgt_idx] = 1.0
    Vh, res, rank, sv = np.linalg.lstsq(A, T, rcond=None)
    resid = np.abs(A @ Vh - T).max()
    m = (N - 1) // 2
    return N, m, counts, npairs_rest, H, resid

def fgh(ns):
    c = lambda ell: (int(np.prod([gcd(n, ell) for n in ns])) - 1) // (ell - 1)
    return c(3), c(5), c(7)

groups = [(3,), (5,), (7,), (9,), (3, 3), (15,), (21,), (7, 7), (5, 5), (35,), (3, 3, 3), (11,), (13,), (25,), (49,), (3, 7), (105,)]
for ns in groups:
    N, m, counts, rest, H, resid = build(ns)
    f, g, h = fgh(ns)
    U = 1 + 4 * m - f - g
    print(f"G={ns}: N={N} m={m} (f,g,h)={(f,g,h)} subgroups found={counts} rest pairs={rest} "
          f"width={H} U-h={U-h} max residual={resid:.2e}")
# negative control: drop one unit
for ns, j in (((7, 7), 0), ((15,), 5), ((3, 3), 2)):
    N, m, counts, rest, H, resid = build(ns, drop=j)
    print(f"negative control G={ns} drop unit {j}: width={H} max residual={resid:.2e}")
