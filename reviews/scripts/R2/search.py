"""Falsification search: try to find exact quadratic adders below the claimed lower bounds.
Levenberg-Marquardt on full parameters from random starts. A tiny residual with bounded
parameters would contradict a lower bound; failure proves nothing.
Usage: python3 -I search.py n1[,n2] H restarts seed
"""
import sys
import time

import numpy as np
from scipy.optimize import least_squares

ns = tuple(int(x) for x in sys.argv[1].split(","))
H = int(sys.argv[2]); restarts = int(sys.argv[3]); seed = int(sys.argv[4])
rng = np.random.default_rng(seed)
import itertools
elems = list(itertools.product(*[range(n) for n in ns]))
idx = {e: i for i, e in enumerate(elems)}
N = len(elems)
E = np.array(elems)
sums = (E[:, None, :] + E[None, :, :]) % np.array(ns)
tgt = np.array([idx[tuple(s)] for s in sums.reshape(-1, len(ns))]).reshape(N, N)
T = np.zeros((N, N, N));
for a in range(N):
    for b in range(N):
        T[a, b, tgt[a, b]] = 1.0

def unpack(th):
    L = th[:H * N].reshape(H, N); R = th[H * N:2 * H * N].reshape(H, N); V = th[2 * H * N:].reshape(H, N)
    return L, R, V

def resid(th):
    L, R, V = unpack(th)
    S = L[:, :, None] + R[:, None, :]  # H,a,b
    out = np.einsum('jab,jc->abc', S ** 2, V)
    return (out - T).ravel()

def jac(th):
    L, R, V = unpack(th)
    S = L[:, :, None] + R[:, None, :]
    J = np.zeros((N, N, N, 3 * H * N))
    # d/dL_j[a'] : 2 S_j[a,b] V_j[c] * [a==a']
    for j in range(H):
        g = 2 * S[j][:, :, None] * V[j][None, None, :]  # a,b,c
        for a in range(N):
            J[a, :, :, j * N + a] = g[a]
        for b in range(N):
            J[:, b, :, H * N + j * N + b] = g[:, b]
        sq = S[j] ** 2
        for c in range(N):
            J[:, :, c, 2 * H * N + j * N + c] = sq
    return J.reshape(N * N * N, -1)

best = None
t0 = time.time()
for r in range(restarts):
    th0 = rng.normal(size=3 * H * N) * rng.choice([0.3, 1.0])
    sol = least_squares(resid, th0, jac=jac, method='lm', max_nfev=4000, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    cost = np.sqrt(2 * sol.cost)
    mx = np.abs(sol.x).max()
    if best is None or cost < best[0]:
        best = (cost, mx, r)
print(f"G={ns} H={H} restarts={restarts}: best residual norm {best[0]:.3e} (max |param| {best[1]:.1f}) time {time.time()-t0:.0f}s")
