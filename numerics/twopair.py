"""Numerical test of E022's local claim.

A group of R quadratic rows whose slopes use only frequency pairs [a],[b] of Z/p
must (i) reproduce the two complex products exactly (the doubly centred part of its
four outputs) and (ii) leave zero single-input error at the doubled frequencies
listed in `zero_at`. E022 says R=7 with zero_at={2a,2b} is impossible when the pair
set is "eligible" (no fixed pair, not a full doubling swap).

Usage: python3 twopair.py p a b R zero_at(comma list or 'all'|'none') trials seed
"""
import sys, time
import numpy as np
from scipy.optimize import least_squares

p, a, b, R = map(int, sys.argv[1:5])
zspec, trials, seed = sys.argv[5], int(sys.argv[6]), int(sys.argv[7])
s = np.arange(p)
w = 2 * np.pi / p
Phi = np.stack([np.cos(a * w * s), np.sin(a * w * s), np.cos(b * w * s), np.sin(b * w * s)], 1)  # p x 4

if zspec == "all":
    freqs = sorted({f % p for f in range(1, p)})          # every nonconstant marginal
elif zspec == "none":
    freqs = []
else:
    freqs = sorted({int(x) % p for x in zspec.split(",")})
E = np.exp(-1j * w * np.outer(freqs, s)) / p if freqs else np.zeros((0, p))  # DFT rows

# target bilinear forms in the (cos a, sin a, cos b, sin b) basis
T = np.zeros((4, 4, 4))
T[0][:2, :2] = [[1, 0], [0, -1]]
T[1][:2, :2] = [[0, 1], [1, 0]]
T[2][2:, 2:] = [[1, 0], [0, -1]]
T[3][2:, 2:] = [[0, 1], [1, 0]]
# a basis function is cos/sin of one frequency; the product of left and right basis
# functions averaged over the grid gives 1/2 normalisation, so centred interaction of
# 2*x_r(s)*y_r(t) equals sum_ij 2 x_ri y_rj phi_i(s) phi_j(t). Target: phi-products as T.


def unpack(z):
    tau = z[:R]
    X = z[R:5 * R].reshape(R, 4)
    Y = z[5 * R:9 * R].reshape(R, 4)
    W = z[9 * R:].reshape(4, R)
    return tau, X, Y, W


def resid(z):
    tau, X, Y, W = unpack(z)
    inter = np.einsum("kr,ri,rj->kij", 2 * W, X, Y) - T            # 64
    out = [inter.ravel()]
    if freqs:
        l = tau[:, None] + X @ Phi.T                                 # R x p
        r = Y @ Phi.T
        Lm = (l ** 2) @ E.T                                          # R x F
        Rm = (2 * tau[:, None] * r + r ** 2) @ E.T
        for M in (W @ Lm, W @ Rm):
            out += [M.real.ravel(), M.imag.ravel()]
    norm = (tau ** 2 + (X ** 2).sum(1) + (Y ** 2).sum(1)) - 1.0     # fix each row's scale
    out.append(norm)
    return np.concatenate(out)


def jac(z):
    tau, X, Y, W = unpack(z)
    nv = 13 * R
    iT, iX, iY, iW = 0, R, 5 * R, 9 * R
    rows = []
    # interaction block: index (k,i,j)
    J1 = np.zeros((4, 4, 4, nv))
    for r in range(R):
        for k in range(4):
            J1[k, :, :, iW + k * R + r] = 2 * np.outer(X[r], Y[r])
            for i in range(4):
                J1[k, i, :, iX + 4 * r + i] = 2 * W[k, r] * Y[r]
            for j in range(4):
                J1[k, :, j, iY + 4 * r + j] = 2 * W[k, r] * X[r]
    rows.append(J1.reshape(64, nv))
    if freqs:
        F = len(freqs)
        l = tau[:, None] + X @ Phi.T
        rr = Y @ Phi.T
        Lm = (l ** 2) @ E.T
        Rm = (2 * tau[:, None] * rr + rr ** 2) @ E.T
        dLt = (2 * l) @ E.T                                   # R x F
        dLx = np.einsum("rs,si,fs->rif", 2 * l, Phi, E)        # R x 4 x F
        dRt = (2 * rr) @ E.T
        dRy = np.einsum("rs,si,fs->rif", 2 * tau[:, None] + 2 * rr, Phi, E)
        for (Mm, dT, dV, iV) in ((Lm, dLt, dLx, iX), (Rm, dRt, dRy, iY)):
            Jc = np.zeros((4, F, nv), dtype=complex)
            for k in range(4):
                Jc[k, :, iW + k * R:iW + (k + 1) * R] = Mm.T
                Jc[k, :, iT:iT + R] = (W[k][:, None] * dT).T
                for r in range(R):
                    Jc[k, :, iV + 4 * r:iV + 4 * r + 4] = W[k, r] * dV[r].T
            Jc = Jc.reshape(4 * F, nv)
            rows += [Jc.real, Jc.imag]
    Jn = np.zeros((R, nv))
    for r in range(R):
        Jn[r, iT + r] = 2 * tau[r]
        Jn[r, iX + 4 * r:iX + 4 * r + 4] = 2 * X[r]
        Jn[r, iY + 4 * r:iY + 4 * r + 4] = 2 * Y[r]
    rows.append(Jn)
    return np.vstack(rows)

if "--checkjac" in sys.argv:
    z = np.random.default_rng(0).normal(size=13 * R)
    J = jac(z); h = 1e-6
    Jf = np.stack([(resid(z + h * e) - resid(z - h * e)) / (2 * h) for e in np.eye(13 * R)], 1)
    print("jac max err", np.abs(J - Jf).max()); sys.exit()


rng = np.random.default_rng(seed)
best = []
t0 = time.time()
hits = 0
for t in range(trials):
    z0 = rng.normal(size=13 * R) * 0.7
    sol = least_squares(resid, z0, jac=jac, method=("lm" if len(resid(z0)) >= z0.size else "trf"), max_nfev=3000, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    rr = resid(sol.x)
    nrm = np.linalg.norm(rr)
    Wn = np.abs(unpack(sol.x)[3]).max()
    if nrm < 1e-9:
        hits += 1
    best.append((nrm, Wn, t))
best.sort()
print(f"p={p} pairs=[{a}],[{b}] R={R} zero_at={freqs} trials={trials} exact_hits(<1e-9)={hits} "
      f"best={best[0][0]:.2e} (max|W|={best[0][1]:.1f}) median={best[len(best)//2][0]:.2e} time={time.time()-t0:.0f}s")
