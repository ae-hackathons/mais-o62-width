"""Batched-Jacobian Levenberg-Marquardt for the E022 system (R3 review, own code).
Same equations as falsify.py (variable projection on c, Tikhonov lam annealed to 0, row-scale gauge,
soft H-ind floor). The Jacobian is a forward difference evaluated for all 70 perturbations at once.
Final verification uses falsify.verify (raw convolution over ZMod p)."""
import sys, json, time, numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from falsify import verify
from falsify2 import prep

def resid_batch(TH, P, lam, delta, wind):
    """TH: (B,70) -> residuals (B, n)."""
    Bn = TH.shape[0]
    th = TH.reshape(Bn, 7, 10)
    x = th[..., 0] + 1j * th[..., 1]; y = th[..., 2] + 1j * th[..., 3]
    u = th[..., 4] + 1j * th[..., 5]; v = th[..., 6] + 1j * th[..., 7]
    VX = np.stack([th[..., 8] + 0j, x, x.conj(), y, y.conj()], -1)   # B,7,5
    VY = np.stack([th[..., 9] + 0j, u, u.conj(), v, v.conj()], -1)
    L = VX[..., 1:]; R = VY[..., 1:]
    T = (L[..., :, None] * R[..., None, :]).reshape(Bn, 7, 16)        # B,7,16
    rows = [np.swapaxes(T, 1, 2)]                                     # B,16,7
    for side in P['sides']:
        A_, B_ = (VX, VY) if side == 'L' else (VY, VX)
        for pr, of in zip(P['pairs'], P['offs']):
            col = np.sum(A_[..., pr[:, 0]] * A_[..., pr[:, 1]], -1) if len(pr) else np.zeros((Bn, 7), complex)
            if of >= 0:
                col = col + 2 * B_[..., 0] * A_[..., of]
            rows.append(col[:, None, :])
    G = np.concatenate(rows, 1)                                       # B,n,7
    n = G.shape[1]
    t = np.zeros((n, 2), complex); t[0, 0] = 1; t[10, 1] = 1
    if lam > 0:
        Gs = np.concatenate([G, np.broadcast_to(lam * np.eye(7), (Bn, 7, 7))], 1)
        ts = np.concatenate([t, np.zeros((7, 2))], 0)
    else:
        Gs, ts = G, t
    Q, Rr = np.linalg.qr(Gs)                                          # B,(n+7),7 ; B,7,7
    rhs = np.conj(np.swapaxes(Q, 1, 2)) @ ts                          # B,7,2
    try:
        C = np.linalg.solve(Rr, rhs)
    except np.linalg.LinAlgError:
        C = np.einsum('bij,bjk->bik', np.linalg.pinv(Rr), rhs)
    r = Gs @ C - ts                                                   # B,m,2
    Tn = T / np.maximum(np.linalg.norm(T, axis=2, keepdims=True), 1e-300)
    smin = np.linalg.svd(Tn, compute_uv=False)[:, -1]
    gauge = np.concatenate([np.sum(th[..., :8] ** 2, -1) - 1.0, 1e-3 * (th[..., 8] - th[..., 9])], -1)  # row scale; X0-Y0 is pure gauge
    pen = wind * np.maximum(0.0, delta - smin)[:, None]
    return np.concatenate([r.real.reshape(Bn, -1), r.imag.reshape(Bn, -1), gauge, pen], 1)

def lm(th, P, lam, delta, wind, iters, h=1e-7, central=False):
    mu = 1e-3
    r = resid_batch(th[None], P, lam, delta, wind)[0]; f = r @ r
    for it in range(iters):
        if central:
            J = (resid_batch(th[None] + h * np.eye(70), P, lam, delta, wind)
                 - resid_batch(th[None] - h * np.eye(70), P, lam, delta, wind)).T / (2 * h)
        else:
            J = (resid_batch(th[None] + h * np.eye(70), P, lam, delta, wind) - r[None]).T / h
        g = J.T @ r; H = J.T @ J
        improved = False
        for _ in range(12):
            step = np.linalg.solve(H + mu * np.diag(np.diag(H) + 1e-12), -g)
            tn = th + step
            rn = resid_batch(tn[None], P, lam, delta, wind)[0]; fn = rn @ rn
            if fn < f:
                th, r, f = tn, rn, fn; mu = max(mu / 3, 1e-12); improved = True; break
            mu *= 4
        if not improved or f < 1e-30:
            break
    return th, f

def seeded_init(rng, kind):
    """Random start; 'kind' plants a zero pattern of the Case-B leaves (small noise added)."""
    th = rng.normal(size=(7, 10))
    perm = rng.permutation(7)
    if kind == 'Z2' or kind == 'Z3':           # l = 3 leaves: y = v = 0 on Z
        Z = perm[:2 if kind == 'Z2' else 3]
        th[Z, 2:4] = 0; th[Z, 6:8] = 0
    elif kind == 'L2a' or kind == 'L2b':       # l = 2 leaves: y = 0 on Z, u = 0 on T
        Z = perm[:3 if kind == 'L2a' else 4]; T = perm[3 if kind == 'L2a' else 4:]
        th[Z, 2:4] = 0; th[T, 4:6] = 0
    th += 1e-3 * rng.normal(size=(7, 10))
    return th.ravel()

KINDS = ['gen', 'Z2', 'Z3', 'L2a', 'L2b']

def run(p, a, b, mode, starts, seed, delta=0.05, log=None, kinds=None):
    P = prep(p, a, b, mode); rng = np.random.default_rng(seed); out = []
    kinds = kinds or KINDS
    for s in range(starts):
        kind = kinds[s % len(kinds)]
        th = seeded_init(rng, kind)
        for lam, it in ((1e-2, 150), (1e-3, 150), (1e-4, 150), (1e-6, 150), (0.0, 400)):
            th, f = lm(th, P, lam, delta, 1.0, it)
        th, f = lm(th, P, 0.0, delta, 1.0, 60, h=1e-6, central=True)
        d = verify(th, p, a, b, mode)
        d['genuine'] = bool(d['res'] < 1e-10 and d['cmax'] < 1e3 and d['smin'] > 1e-4 and d['tabmax'] < 1e3 and d['taumax'] < 1e3)
        d['init'] = kind
        out.append(d)
        if log:
            print(s, '%.2e' % d['res'], kind, round(d['cmax'], 1), round(d['smin'], 3), d['genuine'], file=log, flush=True)
    return out

if __name__ == '__main__':
    p, a, b = map(int, sys.argv[1:4]); mode = sys.argv[4]; starts = int(sys.argv[5]); seed = int(sys.argv[6])
    delta = float(sys.argv[7]) if len(sys.argv) > 7 else 0.05
    kinds = sys.argv[8].split(',') if len(sys.argv) > 8 else None
    t0 = time.time(); res = run(p, a, b, mode, starts, seed, delta=delta, log=sys.stderr, kinds=kinds)
    g = [r for r in res if r['genuine']]; best = min(res, key=lambda r: r['res'])
    near = sorted(res, key=lambda r: r['res'])[:3]
    print(json.dumps(dict(cfg=[p, a, b, mode, seed, delta], starts=starts, genuine=len(g), secs=round(time.time() - t0),
                          best_res=best['res'], near=near, genuine_examples=g[:3], all=res)))
