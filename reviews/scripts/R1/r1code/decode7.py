"""Decode Owen's exact p=7 width-12 certificate to floats (treated as data only)."""
import json, sys
from fractions import Fraction as Fr
import numpy as np
cert = json.load(open(sys.argv[1]))
mg = cert['mg']; ph = cert['ph']; DG, DH = len(mg)-1, len(ph)-1
g0 = (Fr(cert['g_lo']) + Fr(cert['g_hi'])) / 2
h0 = (Fr(cert['h_lo']) + Fr(cert['h_hi'])) / 2
gp = [g0**i for i in range(DG)]; hp = [h0**j for j in range(DH)]
def ev(e):
    d = int(e['den']); v = e['num']; s = Fr(0)
    for idx, x in enumerate(v):
        x = int(x)
        if x:
            j, i = divmod(idx, DG); s += x * gp[i] * hp[j]
    return s / d
P = 7
ex = [{k: [ev(v) for v in u[k]] for k in ('x', 'y', 'V')} for u in cert['explicit']]
q = [ev(e) for e in cert['quintic']]  # q0..q4, monic
roots = []
for lo, hi in cert['roots']:
    lo, hi = Fr(lo), Fr(hi)
    f = lambda t: t**5 + q[4]*t**4 + q[3]*t**3 + q[2]*t**2 + q[1]*t + q[0]
    for _ in range(60):
        mid = (lo + hi) / 2
        if (f(lo) < 0) == (f(mid) < 0): lo = mid
        else: hi = mid
    roots.append((lo + hi) / 2)
def poly(co, t): return sum(c * t**i for i, c in enumerate(co))
def dq(t): return 5*t**4 + 4*q[4]*t**3 + 3*q[3]*t**2 + 2*q[2]*t + q[1]
X = [[ev(v) for v in cert['X'][a]] for a in range(P)]
Y = [[ev(v) for v in cert['Y'][a]] for a in range(P)]
W = [[ev(v) for v in cert['W'][c]] for c in range(P)]
units = []
for u in ex:
    units.append((np.array([float(v) for v in u['x']]), np.array([float(v) for v in u['y']]), np.array([float(v) for v in u['V']])))
for t in roots:
    units.append((np.array([float(poly(X[a], t)) for a in range(P)]),
                  np.array([float(poly(Y[b], t)) for b in range(P)]),
                  np.array([float(poly(W[c], t) / dq(t)) for c in range(P)])))
xs = np.array([u[0] for u in units]); ys = np.array([u[1] for u in units]); Vs = np.array([u[2] for u in units])
err = 0
for a in range(P):
    for b in range(P):
        out = (Vs * ((xs[:, a] + ys[:, b])**2)[:, None]).sum(0)
        tgt = np.zeros(P); tgt[(a+b) % P] = 1
        err = max(err, np.abs(out - tgt).max())
print('H =', len(units), ' max fit error =', err)
np.savez(sys.argv[2], x=xs, y=ys, V=Vs)
