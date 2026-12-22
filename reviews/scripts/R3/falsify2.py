"""Faster driver for falsify.py: same equations, the doubled columns computed on the support
{0,±a,±b} only (exact when X_j vanishes off it). Final verification uses falsify.verify, which
recomputes everything from the raw convolution over all of ZMod p."""
import sys, json, time, numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from scipy.optimize import least_squares
from falsify import verify

def prep(p, a, b, mode):
    S = [0, a % p, (-a) % p, b % p, (-b) % p]      # V columns: X0, x, xb, y, yb
    pos = {s: i for i, s in enumerate(S)}
    ks = [(2 * a) % p, (-2 * a) % p, (2 * b) % p, (-2 * b) % p]
    pairs = []; offs = []
    for k in ks:
        pr = [(i, j) for i, s1 in enumerate(S) for j, s2 in enumerate(S) if (s1 + s2) % p == k]
        pairs.append(np.array(pr, int).reshape(-1, 2)); offs.append(pos.get(k, -1))
    sides = ('L', 'R') if mode == 'full' else (('L',) if mode == 'left' else ())
    return dict(pairs=pairs, offs=offs, sides=sides)

def build(theta, P):
    th = theta.reshape(7, 10)
    x = th[:, 0] + 1j * th[:, 1]; y = th[:, 2] + 1j * th[:, 3]
    u = th[:, 4] + 1j * th[:, 5]; v = th[:, 6] + 1j * th[:, 7]
    VX = np.stack([th[:, 8] + 0j, x, x.conj(), y, y.conj()], 1)
    VY = np.stack([th[:, 9] + 0j, u, u.conj(), v, v.conj()], 1)
    L = VX[:, 1:]; R = VY[:, 1:]
    W = (L[:, :, None] * R[:, None, :]).reshape(7, 16).T        # 16 x 7, index 4k+l
    cols = []
    for side in P['sides']:
        A_, B_ = (VX, VY) if side == 'L' else (VY, VX)
        for pr, of in zip(P['pairs'], P['offs']):
            col = np.sum(A_[:, pr[:, 0]] * A_[:, pr[:, 1]], 1) if len(pr) else np.zeros(7, complex)
            if of >= 0:
                col = col + 2 * B_[:, 0] * A_[:, of]
            cols.append(col)
    G = np.vstack([W] + [np.array(cols)]) if cols else W
    return G, L, R

def resid(theta, P, lam, delta):
    G, L, R = build(theta, P)
    n = G.shape[0]
    Tg = np.zeros((n, 2), complex); Tg[0, 0] = 1; Tg[10, 1] = 1
    Gs = np.vstack([G, lam * np.eye(7)]) if lam > 0 else G
    Ts = np.vstack([Tg, np.zeros((7, 2))]) if lam > 0 else Tg
    C, *_ = np.linalg.lstsq(Gs, Ts, rcond=None)
    r = Gs @ C - Ts
    T = (L[:, :, None] * R[:, None, :]).reshape(7, 16)
    T = T / np.maximum(np.linalg.norm(T, axis=1, keepdims=True), 1e-300)
    smin = np.linalg.svd(T, compute_uv=False)[-1]
    return np.concatenate([r.real.ravel(), r.imag.ravel(),
                           np.sum(theta.reshape(7, 10)[:, :8] ** 2, 1) - 1.0,
                           [max(0.0, delta - smin)]])

def run(p, a, b, mode, starts, seed, delta=0.05):
    P = prep(p, a, b, mode); rng = np.random.default_rng(seed); out = []
    for s in range(starts):
        th = rng.normal(size=70)
        for lam, nf in ((1e-2, 1500), (1e-4, 1500), (1e-6, 1500), (0.0, 4000)):
            th = least_squares(resid, th, args=(P, lam, delta), method='lm', xtol=1e-15, ftol=1e-15,
                               gtol=1e-15, max_nfev=nf).x
        d = verify(th, p, a, b, mode)
        d['genuine'] = bool(d['res'] < 1e-10 and d['cmax'] < 1e3 and d['smin'] > 1e-4 and d['tabmax'] < 1e3)
        out.append(d)
    return out

if __name__ == '__main__':
    p, a, b = map(int, sys.argv[1:4]); mode = sys.argv[4]; starts = int(sys.argv[5]); seed = int(sys.argv[6])
    t0 = time.time(); res = run(p, a, b, mode, starts, seed)
    g = [r for r in res if r['genuine']]; best = min(res, key=lambda r: r['res'])
    near = sorted(res, key=lambda r: r['res'])[:3]
    print(json.dumps(dict(cfg=[p, a, b, mode, seed], starts=starts, genuine=len(g), secs=round(time.time() - t0),
                          best_res=best['res'], near=near, genuine_examples=g[:3], all=res)))
