# Re-find the p=7 left-only genuine solution and inspect it; also check supp(cA) vs zeros in only2b solutions.
import sys, numpy as np, importlib.util
spec = importlib.util.spec_from_file_location('nt', __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'numtests.py'))
ARGV = list(sys.argv); nt = importlib.util.module_from_spec(spec); sys.argv = ['x']; spec.loader.exec_module(nt)
def run(mode, p, a, b, seed, trials):
    ql = [2*a, -2*a, 2*b, -2*b] if mode == 'left' else [2*b, -2*b]
    P = nt.P2(p, a, b, ql, 'L' if mode == 'left' else 'LR'); rng = np.random.default_rng(seed); out = []
    for t in range(trials):
        z = nt.solve(P, rng.normal(size=63), 300); out.append((np.linalg.norm(P.residual(z)), z))
    return P, sorted(out, key=lambda r: r[0])
def report(P, z, p, a, b):
    tau, SX, SY = P.rows(z); d = P.diag(z); V = d['V']
    Pb = nt.P2(p, a, b, [2*a, -2*a, 2*b, -2*b], 'LR')      # full two-sided error, for comparison
    T, A = Pb.A(z); Mrows = A[16:]
    names = [f'{s}{q % p}' for q in Pb.qlist for s in 'LR']
    C = {'a': V[0], '-a': V[0].conj(), 'b': V[1], '-b': V[1].conj()}
    print(f'  res={np.linalg.norm(P.residual(z)):.2e} |V|max={d["vmax"]:.2f} smin(T)={d["smin"]:.2f} supp a/b/ov={d["sa"]}/{d["sb"]}/{d["ov"]}')
    print('  |y|:', np.round(np.abs(SX[:, 2]), 4), ' |v|:', np.round(np.abs(SY[:, 2]), 4))
    print('  |cA|:', np.round(np.abs(V[0]), 4), ' |cB|:', np.round(np.abs(V[1]), 4), ' tau:', np.round(tau, 4))
    for o, c in C.items():
        print(f'  E({o:>2},.):', '  '.join(f'{n}:{abs(c @ Mrows[i]):.1e}' for i, n in enumerate(names)))
mode = ARGV[1]
if mode == 'left':
    P, out = run('left', 7, 1, 2, 4, 10); print('p=7 (a,b)=(1,2) left-only, best of 10:'); report(P, out[0][1], 7, 1, 2)
else:
    p, a, b = 11, 3, 1
    P, out = run('only2b', p, a, b, 3, 4)
    for r, z in out[:4]:
        tau, SX, SY = P.rows(z); V = P.diag(z)['V']
        Z = np.abs(SX[:, 2]) < 1e-6; SA = np.abs(V[0]) > 1e-6 * np.abs(V[0]).max(); SB = np.abs(V[1]) > 1e-6 * np.abs(V[1]).max()
        print(f'only2b p=11: res={r:.1e} Z={Z.astype(int)} supp(cA)={SA.astype(int)} supp(cB)={SB.astype(int)} '
              f'Z(v)=Z(y): {bool(np.all(Z == (np.abs(SY[:, 2]) < 1e-6)))}')
if mode == 'leaf':   # right rank l on T = supp(y), for the p=7 left-only solution and two (11,3,1) only2b solutions
    def leaf(P, z, tag):
        tau, SX, SY = P.rows(z); T = np.abs(SX[:, 2]) > 1e-6
        sv = np.linalg.svd(SY[T], compute_uv=False); l = int((sv > 1e-8 * sv[0]).sum())
        svx = np.linalg.svd(SX[~T], compute_uv=False) if (~T).any() else []
        print(f'{tag}: |Z|={int((~T).sum())} right rank on T l={l} (sv {np.round(sv, 3)}); left rank on Z {int((np.array(svx) > 1e-8).sum())}')
    P, out = run('left', 7, 1, 2, 4, 10); leaf(P, out[0][1], 'p=7 left-only')
    P, out = run('only2b', 11, 3, 1, 3, 2)
    for r, z in out[:2]: leaf(P, z, f'p=11 only2b res={r:.0e}')
if mode == 'four':   # inspect a 3/4/0 only2b solution: output b on 4 rows with a pure right side, v^2 killed?
    P, out = run('only2b', 11, 3, 1, 3, 4)
    for r, z in out:
        tau, SX, SY = P.rows(z); V = P.diag(z)['V']; cA, cB = V
        T = np.abs(SX[:, 2]) > 1e-6; SB = np.abs(cB) > 1e-8
        if not (np.all(SB == T) and T.sum() == 4): continue
        x, y, u, v = SX[:, 0], SX[:, 2], SY[:, 0], SY[:, 2]
        print(f'res={r:.1e}; rows T={np.where(T)[0]}, |u| on T={np.abs(u[T]).max():.1e} (pure right at b iff 0)')
        print(f'  <cB, v^2> = {abs(cB @ v**2):.1e}, <conj cB, v^2> = {abs(cB.conj() @ v**2):.1e}')
        print(f'  <cB, MR2b on T> = {abs(cB[T] @ (v[T]**2 + 2*v[T].conj()*u[T])):.1e}')
        Tb = np.stack([np.outer(np.array([x[j], x[j].conj(), y[j], y[j].conj()]), np.array([u[j], u[j].conj(), v[j], v[j].conj()])).ravel() for j in np.where(T)[0]], 1)
        tgt = np.zeros(16, complex); tgt[2*4+2] = 1
        print(f'  expansion error on T: {np.abs(Tb @ cB[T] - tgt).max():.1e}; sing. values of the 4 tensors: {np.round(np.linalg.svd(Tb, compute_uv=False), 3)}')
        print(f'  left rank on T: {np.linalg.matrix_rank(np.stack([x[T], x[T].conj(), y[T], y[T].conj()], 1), 1e-8)}, right rank on T: {np.linalg.matrix_rank(np.stack([u[T], u[T].conj(), v[T], v[T].conj()], 1), 1e-8)}')
        print('  x on T:', np.round(x[T], 4)); print('  y on T:', np.round(y[T], 4)); print('  v on T:', np.round(v[T], 4)); print('  cB on T:', np.round(cB[T], 4))
        print('  v^2 on T:', np.round(v[T]**2, 4)); break
