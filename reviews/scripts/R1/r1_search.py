"""Regularized variable-projection search (annealed Tikhonov on V) for 7-row components
killing the chosen doubled blocks.  Usage: p a b trials mode seed"""
import sys, os, numpy as np, importlib.util
from scipy.optimize import least_squares
spec = importlib.util.spec_from_file_location('r1_vp', __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'r1_vp.py'))
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)

def make_res(P, lam):
    sl = np.sqrt(lam)
    def res(z):
        T, A = P.A(z)
        n = A.shape[1]
        Aug = np.vstack([A, sl * np.eye(n)])
        out = []
        for t in P.targets:
            tt = np.concatenate([t, np.zeros(n)])
            V = np.linalg.lstsq(Aug, tt, rcond=None)[0]
            r = Aug @ V - tt
            out += [r.real, r.imag]
        return np.concatenate(out)
    return res

def solve(P, z0, nfev=300):
    z = z0
    for lam in (1e-2, 1e-4, 1e-6, 1e-8, 0.0):
        sol = least_squares(make_res(P, lam), z, method='trf', xtol=1e-15, ftol=1e-15,
                            gtol=1e-15, max_nfev=nfev)
        z = sol.x
    return z, np.linalg.norm(P.residual(z))

if __name__ == '__main__':
    p, a, b, trials = map(int, sys.argv[1:5])
    mode = sys.argv[5] if len(sys.argv) > 5 else 'both'
    seed = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    ql = {'both': [2*a, -2*a, 2*b, -2*b], 'only2b': [2*b, -2*b], 'only2a': [2*a, -2*a],
          'none': []}[mode]
    P = m.Problem(p, a, b, ql)
    rng = np.random.default_rng(seed)
    out = []
    for t in range(trials):
        z, r = solve(P, rng.normal(size=63))
        d = P.diag(z)
        out.append((r, d['smin'], d['vmax'], d['sa'], d['sb'], d['ov']))
    out.sort()
    print(f"p={p} a={a} b={b} mode={mode} q={[q % p for q in ql]} trials={trials} seed={seed}")
    for o in out[:6]:
        print("  res=%.3e smin(T)=%.3e |V|max=%.3e supp a/b/ov=%d/%d/%d" % o)
    rs = np.array([o[0] for o in out])
    good = [o for o in out if o[0] < 1e-9 and o[2] < 1e3 and o[1] > 1e-4]
    print(f"  #res<1e-9: {np.sum(rs<1e-9)}  #genuine(res<1e-9,|V|<1e3,smin>1e-4): {len(good)}  min res {rs.min():.3e}")
