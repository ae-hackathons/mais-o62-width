"""Independent falsification search for Lemma E022 (R3 review). Written from scratch.

Unknowns per row j (7 rows): x=X_j(a), y=X_j(b), u=Y_j(a), v=Y_j(b) complex, X0=X_j(0), Y0=Y_j(0) real;
cA, cB complex. X_j(-k) = conj X_j(k). Columns are built from the raw definitions
  Lrow_j(k) = sum_t X_j(t) X_j(k-t) + 2 Y_j(0) X_j(k),   Rrow_j(k) = sum_t Y_j(t) Y_j(k-t) + 2 X_j(0) Y_j(k)
over ZMod p, at k in {±2a, ±2b}. Equations:
  H-exp: for o in {±a,±b}, (k,l) in A×A: sum_j c_o(j) X_j(k) Y_j(l) = [k=l=o]       (c_{-o} = conj c_o)
  H-kill: for o in {±a,±b}, side in {L,R}, k in {±2a,±2b}: sum_j c_o(j) side_j(k) = 0
c is eliminated by (Tikhonov-regularised) linear least squares (variable projection); tables by LM.
Modes: 'full' (all kills), 'left' (left kills only), 'none' (no kills).
"""
import sys, json, numpy as np
from scipy.optimize import least_squares

def tables(theta, p, a, b):
    th = theta.reshape(7, 10)
    x = th[:, 0] + 1j * th[:, 1]; y = th[:, 2] + 1j * th[:, 3]
    u = th[:, 4] + 1j * th[:, 5]; v = th[:, 6] + 1j * th[:, 7]
    X0 = th[:, 8]; Y0 = th[:, 9]
    X = np.zeros((7, p), complex); Y = np.zeros((7, p), complex)
    X[:, 0] = X0; Y[:, 0] = Y0
    X[:, a % p] = x; X[:, (-a) % p] = np.conj(x); X[:, b % p] = y; X[:, (-b) % p] = np.conj(y)
    Y[:, a % p] = u; Y[:, (-a) % p] = np.conj(u); Y[:, b % p] = v; Y[:, (-b) % p] = np.conj(v)
    return X, Y

def row_col(T, O, k, p):
    # sum_t T(t) T(k-t) + 2 O(0) T(k)
    idx = (k - np.arange(p)) % p
    return np.sum(T * T[:, idx], axis=1) + 2 * O[:, 0] * T[:, k % p]

def systems(theta, p, a, b, mode):
    X, Y = tables(theta, p, a, b)
    A = [a % p, (-a) % p, b % p, (-b) % p]
    W = [X[:, k] * Y[:, l] for k in A for l in A]          # 16 product columns
    cols = []
    if mode in ('full', 'left'):
        for k in (2 * a, -2 * a, 2 * b, -2 * b):
            cols.append(row_col(X, Y, k % p, p))
            if mode == 'full':
                cols.append(row_col(Y, X, k % p, p))
    G = np.array(W + cols)                                 # rows: equations, cols: 7 rows
    tA = np.zeros(len(G), complex); tA[0] = 1              # (a,a) is index 0
    tB = np.zeros(len(G), complex); tB[2 * 4 + 2] = 1      # (b,b): k=b (idx 2), l=b (idx 2)
    # kills for o = -a: sum conj(cA) M = 0  <=> sum cA conj(M) = 0; conj(M_k) = M_{-k}, already included.
    return G, tA, tB, X, Y

def solve_c(G, t, lam):
    if lam > 0:
        Gs = np.vstack([G, lam * np.eye(7)]); ts = np.concatenate([t, np.zeros(7)])
    else:
        Gs, ts = G, t
    c, *_ = np.linalg.lstsq(Gs, ts, rcond=None)
    return c

def tensors(X, Y, p, a, b):
    A = [a % p, (-a) % p, b % p, (-b) % p]
    T = np.array([[X[j, k] * Y[j, l] for k in A for l in A] for j in range(7)])
    n = np.linalg.norm(T, axis=1, keepdims=True)
    return T / np.maximum(n, 1e-300)

def resid(theta, p, a, b, mode, lam, delta, wind):
    G, tA, tB, X, Y = systems(theta, p, a, b, mode)
    out = []
    for t in (tA, tB):
        c = solve_c(G, t, lam)
        r = G @ c - t
        out += [r.real, r.imag, lam * c.real, lam * c.imag]
    th = theta.reshape(7, 10)
    out.append(np.sum(th[:, :8] ** 2, axis=1) - 1.0)        # row-scale gauge
    if wind > 0:
        s = np.linalg.svd(tensors(X, Y, p, a, b), compute_uv=False)
        out.append(np.array([wind * max(0.0, delta - s[-1])]))
    return np.concatenate(out)

def verify(theta, p, a, b, mode):
    """Recompute everything at lam = 0 with independent loops; return diagnostics."""
    G, tA, tB, X, Y = systems(theta, p, a, b, mode)
    cA = solve_c(G, tA, 0.0); cB = solve_c(G, tB, 0.0)
    A = [a % p, (-a) % p, b % p, (-b) % p]
    c = {A[0]: cA, A[1]: np.conj(cA), A[2]: cB, A[3]: np.conj(cB)}
    worst = 0.0
    for o in A:
        for k in A:
            for l in A:
                val = np.sum(c[o] * X[:, k] * Y[:, l]) - (1.0 if (k == o and l == o) else 0.0)
                worst = max(worst, abs(val))
    kills = []
    for o in A:
        for k in (2 * a % p, -2 * a % p, 2 * b % p, -2 * b % p):
            for side in ('L', 'R'):
                if mode == 'none' or (mode == 'left' and side == 'R'):
                    continue
                col = row_col(X, Y, k, p) if side == 'L' else row_col(Y, X, k, p)
                kills.append(abs(np.sum(c[o] * col)))
    killmax = max(kills) if kills else 0.0
    smin = np.linalg.svd(tensors(X, Y, p, a, b), compute_uv=False)[-1]
    suppA = np.abs(cA) > 1e-8; suppB = np.abs(cB) > 1e-8
    zy = np.abs(X[:, b % p]) < 1e-6; zv = np.abs(Y[:, b % p]) < 1e-6
    return dict(exp=worst, kill=killmax, res=max(worst, killmax), cmax=float(max(np.abs(cA).max(), np.abs(cB).max())),
                smin=float(smin), cov=bool(np.all(suppA | suppB)), conn=bool(np.any(suppA & suppB)),
                nA=int(suppA.sum()), nB=int(suppB.sum()), zy=int(zy.sum()), zv=int(zv.sum()),
                tabmax=float(np.abs(theta.reshape(7,10)[:, :8]).max()),
                taumax=float(np.abs(theta.reshape(7,10)[:, 8] + theta.reshape(7,10)[:, 9]).max()))

def run(p, a, b, mode, starts, seed, delta=0.05):
    rng = np.random.default_rng(seed)
    results = []
    for s in range(starts):
        th = rng.normal(size=70)
        for lam, wind in ((1e-1, 1.0), (1e-2, 1.0), (1e-3, 1.0), (1e-4, 1.0), (1e-6, 1.0), (0.0, 1.0)):
            sol = least_squares(resid, th, args=(p, a, b, mode, lam, delta, wind), method='lm',
                                xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
            th = sol.x
        d = verify(th, p, a, b, mode)
        d['genuine'] = bool(d['res'] < 1e-10 and d['cmax'] < 1e3 and d['smin'] > 1e-4 and d['tabmax'] < 1e3 and d['taumax'] < 1e3)
        results.append(d)
    return results

if __name__ == '__main__':
    p, a, b = map(int, sys.argv[1:4]); mode = sys.argv[4]; starts = int(sys.argv[5]); seed = int(sys.argv[6])
    res = run(p, a, b, mode, starts, seed)
    g = [r for r in res if r['genuine']]
    best = min(res, key=lambda r: r['res'])
    print(json.dumps(dict(cfg=[p, a, b, mode, seed], starts=starts, genuine=len(g),
                          best_res=best['res'], best=best,
                          genuine_examples=g[:3])))
