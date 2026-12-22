"""Bounded-weight version: anneal Tikhonov weight only down to LMIN, then report the
unregularized residual together with |V|.  A genuine solution has residual ~ sqrt(LMIN)*|V|."""
import sys, numpy as np, importlib.util
from scipy.optimize import least_squares
spec = importlib.util.spec_from_file_location('r1s', __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'r1_search.py'))
s = importlib.util.module_from_spec(spec); spec.loader.exec_module(s)
m = s.m
p, a, b, trials = map(int, sys.argv[1:5]); mode = sys.argv[5]; seed = int(sys.argv[6]); LMIN = float(sys.argv[7])
ql = {'both': [2*a, -2*a, 2*b, -2*b], 'only2b': [2*b, -2*b], 'none': []}[mode]
P = m.Problem(p, a, b, ql); rng = np.random.default_rng(seed); out = []
for t in range(trials):
    z = rng.normal(size=63)
    for lam in [l for l in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8) if l >= LMIN]:
        z = least_squares(s.make_res(P, lam), z, method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=300).x
    d = P.diag(z); out.append((np.linalg.norm(P.residual(z)), d['vmax'], d['smin'], d['sa'], d['sb'], d['ov']))
out.sort()
print(f"p={p} a={a} b={b} mode={mode} LMIN={LMIN} trials={trials}")
for o in out[:4]: print("  res=%.3e |V|max=%.3e smin(T)=%.3e supp a/b/ov=%d/%d/%d" % o)
