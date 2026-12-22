# 6.1 Falsification search for OB4, no ambient network.
# 4 rows; pure side z_j (P_j = z e_i + zbar e_-i); other side Q_j = (q, qbar, r, rbar) on (i, -i, o, -o); weights d_j.
# O-exp + O-kill are 10 complex equations LINEAR in d:  M d = e1 with rows
#   z q (=1), z qbar, z r, z rbar, zbar q, zbar qbar, zbar r, zbar rbar, z^2, zbar^2 (=0)   [conj(sum dbar z^2)=sum d zbar^2]
# d is eliminated by (annealed Tikhonov) least squares. Rows (z,q,r) are normalized (the joint real row scaling).
# O-mix: penalty  max(0, 0.2 - sum|r|^2).  |z_j| >= 0.05 by penalty.  WITH O-ind: penalty max(0, 0.05 - smin(T)).
# usage: ob4_search.py starts seed withind(0/1)
import sys, numpy as np
from scipy.optimize import least_squares
def unpack(w):
    W = w.reshape(4, 6); W = W / np.linalg.norm(W, axis=1, keepdims=True)
    z = W[:, 0] + 1j*W[:, 1]; q = W[:, 2] + 1j*W[:, 3]; r = W[:, 4] + 1j*W[:, 5]; return z, q, r
def Mmat(z, q, r):
    zb, qb, rb = z.conj(), q.conj(), r.conj()
    return np.stack([z*q, z*qb, z*r, z*rb, zb*q, zb*qb, zb*r, zb*rb, z*z, zb*zb])
E = np.zeros(10, complex); E[0] = 1
def tens(z, q, r):
    P = np.stack([z, z.conj()], 1); Q = np.stack([q, q.conj(), r, r.conj()], 1)
    T = np.stack([np.outer(P[j], Q[j]).ravel() for j in range(4)])
    T = T / np.linalg.norm(T, axis=1, keepdims=True); return np.linalg.svd(T, compute_uv=False)[-1]
def make(lam, withind):
    sl = np.sqrt(lam)
    def res(w):
        z, q, r = unpack(w); M = Mmat(z, q, r)
        A = np.vstack([M, sl*np.eye(4)]); b = np.concatenate([E, np.zeros(4)])
        d = np.linalg.lstsq(A, b, rcond=None)[0]; rr = A @ d - b
        pen = [max(0, 0.2 - np.sum(np.abs(r)**2))] + list(np.maximum(0, 0.05 - np.abs(z)))
        if withind: pen.append(max(0, 0.05 - tens(z, q, r)))
        return np.concatenate([rr.real, rr.imag, pen])
    return res
def solve(w, withind):
    for lam in (1e-2, 1e-4, 1e-6, 1e-8, 0.0):
        w = least_squares(make(lam, withind), w, method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=400).x
    return w
starts, seed, withind = map(int, sys.argv[1:4]); rng = np.random.default_rng(seed); out = []
for s in range(starts):
    w = solve(rng.normal(size=24), withind); z, q, r = unpack(w); M = Mmat(z, q, r)
    d = np.linalg.lstsq(M, E, rcond=None)[0]; res = np.linalg.norm(M @ d - E)
    out.append((res, np.abs(d).max(), np.abs(d).min() / np.abs(d).max(), np.abs(z).min(), np.sum(np.abs(r)**2), tens(z, q, r), w))
out.sort(key=lambda t: t[0])
exact = [o for o in out if o[0] < 1e-12 and o[1] < 1e3 and o[2] > 1e-3 and o[3] >= 0.05 - 1e-9 and o[4] >= 0.2 - 1e-9 and (not withind or o[5] >= 0.05 - 1e-9)]
print(f'OB4 search: starts={starts} seed={seed} O-ind imposed={bool(withind)}  exact={len(exact)}')
for o in out[:6]: print('  res=%.2e max|d|=%.2e min|d|/max=%.1e min|z|=%.3f sum|r|^2=%.3f smin(T)=%.2e' % o[:6])
res = np.array([o[0] for o in out]); vmax = np.array([o[1] for o in out])
print('  residual quantiles (min, 10%%, 50%%): %.1e %.1e %.1e' % (res.min(), np.quantile(res, .1), np.median(res)))
lo = res < 1e-6
print(f'  starts with residual < 1e-6: {lo.sum()}, their max|d| range: {vmax[lo].min() if lo.any() else 0:.1e} .. {vmax[lo].max() if lo.any() else 0:.1e}')
if exact:
    np.set_printoptions(precision=17); print('EXACT SOLUTION w =', repr(exact[0][6]))
