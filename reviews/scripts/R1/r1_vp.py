"""R1 referee: variable-projection search for a counterexample to the E022 local lemma.

Seven neurons with slopes only in planes a,b: theta_rho = (tau, X_a, X_b, Y_a, Y_b)
(rows normalized; row scaling is a gauge).  For each output o in {a,b} the signed
readout V_o (complex 7-vector) must satisfy
    T V_o = e_(o,o)        (16 signed interaction coordinates)
    M_q^side . V_o = 0      (q in chosen doubled labels, side L/R)
All equations are linear in V, so V is eliminated by least squares.  A genuine
solution has small residual AND bounded |V| AND sigma_min(T) bounded away from 0.
"""
import sys
import numpy as np
from scipy.optimize import least_squares

class Problem:
    def __init__(self, p, a, b, qlist, R=7):
        self.p, self.R = p, R
        self.labs = [a % p, (-a) % p, b % p, (-b) % p]
        assert len(set(self.labs)) == 4 and 0 not in self.labs
        self.jk = [(j, k) for j in range(4) for k in range(4)]
        self.qlist = [q % p for q in qlist]
        # marginal structure: for each q, list of ordered (j,k) index pairs and offset index
        self.mstruct = []
        for q in self.qlist:
            pairs = [(j, k) for j in range(4) for k in range(4)
                     if (self.labs[j] + self.labs[k]) % p == q]
            off = self.labs.index(q) if q in self.labs else None
            self.mstruct.append((pairs, off))
        self.targets = []
        for o in (0, 2):
            t = np.zeros(16 + 2 * len(self.qlist), dtype=complex)
            t[self.jk.index((o, o))] = 1.0
            self.targets.append(t)

    def rows(self, z):
        th = z.reshape(self.R, 9)
        th = th / np.linalg.norm(th, axis=1, keepdims=True)
        tau = th[:, 0]
        Xa = th[:, 1] + 1j * th[:, 2]
        Xb = th[:, 3] + 1j * th[:, 4]
        Ya = th[:, 5] + 1j * th[:, 6]
        Yb = th[:, 7] + 1j * th[:, 8]
        SX = np.stack([Xa, np.conj(Xa), Xb, np.conj(Xb)], axis=1)
        SY = np.stack([Ya, np.conj(Ya), Yb, np.conj(Yb)], axis=1)
        return tau, SX, SY

    def A(self, z):
        tau, SX, SY = self.rows(z)
        T = np.stack([SX[:, j] * SY[:, k] for (j, k) in self.jk], axis=0)  # 16 x R
        M = []
        for (pairs, off) in self.mstruct:
            for S in (SX, SY):
                col = np.zeros(self.R, dtype=complex)
                for (j, k) in pairs:
                    col = col + S[:, j] * S[:, k]
                if off is not None:
                    col = col + 2 * tau * S[:, off]
                M.append(col)
        if M:
            return T, np.vstack([T, np.stack(M, axis=0)])
        return T, T

    def residual(self, z):
        T, A = self.A(z)
        out = []
        for t in self.targets:
            V, *_ = np.linalg.lstsq(A, t, rcond=None)
            r = A @ V - t
            out += [r.real, r.imag]
        return np.concatenate(out)

    def diag(self, z):
        T, A = self.A(z)
        Vs = [np.linalg.lstsq(A, t, rcond=None)[0] for t in self.targets]
        Tr = np.vstack([T.real, T.imag])
        Tn = Tr / np.linalg.norm(Tr, axis=0, keepdims=True)
        sv = np.linalg.svd(Tn, compute_uv=False)
        vmax = max(np.abs(V).max() for V in Vs)
        sa = np.abs(Vs[0]) > 1e-6 * vmax
        sb = np.abs(Vs[1]) > 1e-6 * vmax
        return dict(smin=sv[-1], vmax=vmax, sa=int(sa.sum()), sb=int(sb.sum()),
                    ov=int((sa & sb).sum()), V=Vs)

def search(p, a, b, qlist, trials, seed=1, verbose=True, max_nfev=int(__import__("os").environ.get("NFEV","400"))):
    P = Problem(p, a, b, qlist)
    rng = np.random.default_rng(seed)
    out = []
    for t in range(trials):
        z0 = rng.normal(size=63)
        sol = least_squares(P.residual, z0, method='trf', xtol=1e-14, ftol=1e-14,
                            gtol=1e-14, max_nfev=max_nfev)
        d = P.diag(sol.x)
        out.append((np.linalg.norm(sol.fun), d, sol.x))
    out.sort(key=lambda x: x[0])
    if verbose:
        print(f"p={p} a={a} b={b} q={[q % p for q in qlist]} trials={trials}")
        for c, d, _ in out[:6]:
            print(f"  res={c:.3e} smin(T)={d['smin']:.3e} |V|max={d['vmax']:.3e} "
                  f"supp a/b/overlap={d['sa']}/{d['sb']}/{d['ov']}")
        cs = np.array([c for c, _, _ in out])
        print(f"  #res<1e-9: {np.sum(cs < 1e-9)}/{trials}; median res {np.median(cs):.3e}")
    return out

if __name__ == '__main__':
    p, a, b, trials = map(int, sys.argv[1:5])
    mode = sys.argv[5] if len(sys.argv) > 5 else 'both'
    ql = {'both': [2 * a, -2 * a, 2 * b, -2 * b], 'only2b': [2 * b, -2 * b],
          'only2a': [2 * a, -2 * a], 'none': []}[mode]
    search(p, a, b, ql, trials)
