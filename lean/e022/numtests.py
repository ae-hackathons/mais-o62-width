# Numerical tests for E022 step 2.  Usage: numtests.py MODE p a b trials seed [nfev]
#  MODE only2b : kill Lrow and Rrow at +-2b (R1's control); report zeros of y = X_b, v = Y_b
#  MODE left   : kill Lrow only at +-2a, +-2b (stalled agent's claim)
#  MODE both   : kill both sides at +-2a, +-2b (the lemma; control)
#  MODE none   : no kills; sanity check of the basic facts F1, F2, A3, A4 on exact solutions of H-exp
import sys, os, time, importlib.util
import numpy as np
from scipy.optimize import least_squares
R1 = __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', '..', 'reviews', 'scripts', 'R1', 'r1_vp.py')
spec = importlib.util.spec_from_file_location('r1_vp', R1); m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

class P2(m.Problem):
    def __init__(self, p, a, b, qlist, sides):
        super().__init__(p, a, b, qlist); self.sides = sides
        n = 16 + len(sides) * len(self.qlist)          # targets sized for the kept sides only
        self.targets = [np.concatenate([t[:16], np.zeros(n - 16, dtype=complex)]) for t in self.targets]
    def penalty(self, z, floor=0.2):
        tau, SX, SY = self.rows(z)
        rn = np.sqrt(np.abs(SX[:, 0])**2 + np.abs(SX[:, 2])**2 + np.abs(SY[:, 0])**2 + np.abs(SY[:, 2])**2)
        return np.concatenate([np.maximum(0, floor - np.abs(SX[:, 2]) / rn), np.maximum(0, floor - np.abs(SY[:, 2]) / rn)])
    def A(self, z):
        tau, SX, SY = self.rows(z)
        T = np.stack([SX[:, j] * SY[:, k] for (j, k) in self.jk], axis=0)
        M = []
        for (pairs, off) in self.mstruct:
            for side, S in (('L', SX), ('R', SY)):
                if side not in self.sides: continue
                col = np.zeros(self.R, dtype=complex)
                for (j, k) in pairs: col = col + S[:, j] * S[:, k]
                if off is not None: col = col + 2 * tau * S[:, off]
                M.append(col)
        return (T, np.vstack([T, np.stack(M, axis=0)])) if M else (T, T)

def make_res(P, lam):
    sl = np.sqrt(lam)
    def res(z):
        T, A = P.A(z); n = A.shape[1]
        Aug = np.vstack([A, sl * np.eye(n)]); out = []
        for t in P.targets:
            tt = np.concatenate([t, np.zeros(n)]); V = np.linalg.lstsq(Aug, tt, rcond=None)[0]
            r = Aug @ V - tt; out += [r.real, r.imag]
        if getattr(P, 'zerofree', False): out.append(P.penalty(z))
        return np.concatenate(out)
    return res

def solve(P, z0, nfev):  # R1's annealed Tikhonov schedule, ending unregularized
    z = z0
    for lam in (1e-2, 1e-4, 1e-6, 1e-8, 0.0):
        z = least_squares(make_res(P, lam), z, method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                          max_nfev=nfev).x
    return z

def facts(P, z, V):
    """F1/F2/A3/A4 checks: rank of c's, unmatched products in K, dim y*Y0 and y*Y0 subset K."""
    tau, SX, SY = P.rows(z)
    C = np.stack([V[0], V[0].conj(), V[1], V[1].conj()])          # cA, conj cA, cB, conj cB
    sv = np.linalg.svd(C, compute_uv=False)
    unm = [SX[:, k] * SY[:, l] for k in range(4) for l in range(4) if k != l]
    worst_unm = max(np.abs(C @ w).max() for w in unm)
    y, v = SX[:, 2], SY[:, 2]
    yY0 = np.stack([y * SY[:, 0], y * SY[:, 1], y * SY[:, 3]], 1)
    s_yY0 = np.linalg.svd(yY0, compute_uv=False)
    return sv[-1] / sv[0], worst_unm, s_yY0[-1] / s_yY0[0], np.abs(C @ yY0).max()

if __name__ == '__main__':
    mode = sys.argv[1]; p, a, b, trials, seed = map(int, sys.argv[2:7])
    nfev = int(sys.argv[7]) if len(sys.argv) > 7 else 300
    ql = {'only2b': [2*b, -2*b], 'left': [2*a, -2*a, 2*b, -2*b], 'both': [2*a, -2*a, 2*b, -2*b], 'none': [], 'nonezf': []}[mode]
    sides = 'L' if mode == 'left' else 'LR'
    if mode == 'nonezf': ql = []
    P = P2(p, a, b, ql, sides); P.zerofree = (mode == 'nonezf'); rng = np.random.default_rng(seed); t0 = time.time(); rows = []
    for t in range(trials):
        z = solve(P, rng.normal(size=63), nfev)
        res = np.linalg.norm(P.residual(z)); d = P.diag(z)
        tau, SX, SY = P.rows(z)
        rn = np.sqrt(np.abs(SX[:, 0])**2 + np.abs(SX[:, 2])**2 + np.abs(SY[:, 0])**2 + np.abs(SY[:, 2])**2)
        ymin = (np.abs(SX[:, 2]) / rn).min(); vmin = (np.abs(SY[:, 2]) / rn).min()
        nzy = int((np.abs(SX[:, 2]) / rn < 1e-6).sum()); nzv = int((np.abs(SY[:, 2]) / rn < 1e-6).sum())
        same = bool(np.all((np.abs(SX[:, 2]) / rn < 1e-6) == (np.abs(SY[:, 2]) / rn < 1e-6)))
        extra = facts(P, z, d['V']) if mode in ('none', 'nonezf') else None
        rows.append((res, d['vmax'], d['smin'], d['sa'], d['sb'], d['ov'], ymin, vmin, nzy, nzv, same, extra))
    rows.sort(key=lambda r: r[0])
    gen = [r for r in rows if r[0] < 1e-9 and r[1] < 1e3 and r[2] > 1e-4]
    print(f'mode={mode} p={p} a={a} b={b} q={[q % p for q in ql]} sides={sides} trials={trials} seed={seed} '
          f'time={time.time()-t0:.0f}s  genuine={len(gen)}  min res={rows[0][0]:.2e}')
    for r in rows[:int(os.environ.get("SHOW", "8"))]:
        s = (f'  res={r[0]:.1e} |V|={r[1]:.1e} smin={r[2]:.1e} supp a/b/ov={r[3]}/{r[4]}/{r[5]} '
             f'min|y|={r[6]:.1e} min|v|={r[7]:.1e} #y0={r[8]} #v0={r[9]} sameZ={r[10]}')
        if r[11] is not None: s += ' facts: c-rank ratio %.1e, unmatched %.1e, yY0 ratio %.1e, C@yY0 %.1e' % r[11]
        print(s)
    if mode == 'only2b':
        bad = [r for r in gen if r[8] == 0 and r[9] == 0]
        print(f'  genuine with y and v zero-free (would contradict Case A): {len(bad)}')
