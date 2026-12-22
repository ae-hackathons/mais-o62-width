# Section 5.5: re-find the genuine solutions (only2b, left, nonezf), sort each into its leaf of the Case B tree, and
# check the structural claims of 5.2-5.4 that hold without the kills.
# usage: classify.py run MODE p a b trials seed  |  classify.py report
import sys, os, glob, numpy as np, importlib.util
import os
D = os.path.dirname(os.path.abspath(__file__))
ARGV = list(sys.argv); spec = importlib.util.spec_from_file_location('nt', D + '/numtests.py')
nt = importlib.util.module_from_spec(spec); sys.argv = ['x']; spec.loader.exec_module(nt)
TOL = 1e-7
def rank(M):
    if M.size == 0: return 0
    s = np.linalg.svd(M, compute_uv=False); return int((s > TOL * max(1.0, s[0])).sum())
def solve_cfg(mode, p, a, b, trials, seed):
    ql = {'only2b': [2*b, -2*b], 'left': [2*a, -2*a, 2*b, -2*b], 'nonezf': []}[mode]
    P = nt.P2(p, a, b, ql, 'L' if mode == 'left' else 'LR'); P.zerofree = (mode == 'nonezf')
    rng = np.random.default_rng(seed); keep = []
    for t in range(trials):
        z = nt.solve(P, rng.normal(size=63), 300); res = np.linalg.norm(P.residual(z)); d = P.diag(z)
        if res < 1e-9 and d['vmax'] < 1e3 and d['smin'] > 1e-4:
            tau, SX, SY = P.rows(z); keep.append(np.concatenate([SX[:, 0], SX[:, 2], SY[:, 0], SY[:, 2], d['V'][0], d['V'][1]]))
    np.save(f'{D}/out/sol_{mode}_{p}_{a}_{b}.npy', np.array(keep))
def side(x, y, u, v, cA, cB):
    """leaf data and checks with Z = zeros(y), l = right rank on T (no swap)."""
    L = np.stack([x, x.conj(), y, y.conj()], 1); R = np.stack([u, u.conj(), v, v.conj()], 1)
    sc = np.abs(L).max() + np.abs(R).max()
    Z = np.abs(y) < TOL * sc; T = ~Z; l = rank(R[T])
    C = np.stack([cA, cA.conj(), cB, cB.conj()]); Kb = np.linalg.svd(C)[2][4:].conj().T   # basis of K (7x3)
    KZdim = 3 - rank(Kb[Z]) if Z.any() else 3
    yY0 = np.stack([y*u, y*u.conj(), y*v.conj()], 1); vX0 = np.stack([x*v, x.conj()*v, y.conj()*v], 1)
    return dict(Z=Z, T=T, l=l, L=L, R=R, KZdim=KZdim, yY0=yY0, vX0=vX0, C=C)
def check(sol):
    x, y, u, v, cA, cB = sol.reshape(6, 7)
    s1, s2 = side(x, y, u, v, cA, cB), side(u, v, x, y, cA, cB)          # s2 = swapped (Z', l')
    Z, Zp, l, lp = s1['Z'], s2['Z'], s1['l'], s2['l']; nZ = int(Z.sum())
    smallA = np.abs(cA) < TOL * np.abs(cA).max(); smallB = np.abs(cB) < TOL * np.abs(cB).max()
    conn = bool(np.any(~smallA & ~smallB))
    ok = {'B2 l,l\'>=2': l >= 2 and lp >= 2, 'B4 l=4 iff Z empty': (l == 4) == (nZ == 0) and (lp == 4) == (Zp.sum() == 0),
          'B5 l<=3 => |Z|>=2': (l == 4 or nZ >= 2) and (lp == 4 or Zp.sum() >= 2)}
    if min(l, lp) == 2:
        w = s1 if l == 2 else s2; cX, cY = (cA, cB) if l == 2 else (cA, cB)      # c unchanged by the swap
        Zw, Tw = w['Z'], w['T']; uu = w['R'][:, 0]
        leaf = f"l=2 (|Z|,|T|)=({int(Zw.sum())},{int(Tw.sum())})"
        ok['D1 u=0 on T'] = bool(np.abs(uu[Tw]).max() < 1e-6)
        ok['D2 |Z|,|T|>=3'] = Zw.sum() >= 3 and Tw.sum() >= 3
        if Zw.sum() == 3: ok['D3 cB=0 on Z'] = bool(smallB[Zw].all()); Sb = ~smallB; leaf += f' |S_b|={int(Sb.sum())}'
        if Tw.sum() == 3: ok['D4 cA=0 on T'] = bool(smallA[Tw].all()); leaf += f' |S_a|={int((~smallA).sum())}'
        if conn and Zw.sum() == 3 and (~smallB).sum() == 4:
            ok['D5 O-mix (x!=0 on S_b)'] = bool(np.abs(w['L'][~smallB, 0]).max() > 1e-6)
    elif nZ + Zp.sum() == 0:
        leaf = 'Case A (no zeros)'
        ok['A3 K=y.Y0'] = rank(s1['yY0']) == 3 and np.abs(s1['C'] @ s1['yY0']).max() < 1e-8
    else:
        w = s1 if l == 3 else s2; Zw = w['Z']; nZ = int(Zw.sum()); leaf = f'l=l\'=3 |Z|={nZ}'
        ok['C2/C3 Z=Z\''] = bool(np.all(Z == Zp)) and l == 3 and lp == 3
        ok['C1 dim K_Z=2=rank yY0'] = w['KZdim'] == 2 and rank(w['yY0']) == 2
        ok['C4 |Z| in {2,3}'] = nZ in (2, 3)
        if nZ == 3: ok['C5 cA=0 off Z'] = bool(smallA[~Zw].all())
        if nZ == 2:
            T = ~Zw; ok['C6(i) fixed dirs on T'] = rank(np.stack([u[T], u[T].conj()], 1)) <= 1 and rank(np.stack([x[T], x[T].conj()], 1)) <= 1
            ok['C6(ii) cB=0 on Z'] = bool(smallB[Zw].all())
            ok['C6(iii) K\'=y.Y0=v.X0'] = rank(np.hstack([s1['yY0'], s1['vX0']])) == 2
    return leaf, conn, ok
if ARGV[1] == 'run':
    solve_cfg(ARGV[2], *map(int, ARGV[3:8]))
else:
    from collections import defaultdict
    rows = defaultdict(lambda: [0, 0, defaultdict(lambda: [0, 0])])
    for f in sorted(glob.glob(f'{D}/out/sol_*.npy')):
        tag = os.path.basename(f)[4:-4]; S = np.load(f)
        for sol in S:
            leaf, conn, ok = check(sol); r = rows[(tag, leaf, conn)]; r[0] += 1
            r[1] += all(ok.values())
            for k, val in ok.items(): r[2][k][0] += 1; r[2][k][1] += bool(val)
    print('| solutions (mode_p_a_b) | leaf | connected | count | all checks pass | checks (passed/applied) |')
    print('|---|---|---|---|---|---|')
    for (tag, leaf, conn), (n, good, ck) in sorted(rows.items()):
        print(f'| {tag} | {leaf} | {conn} | {n} | {good} | ' + '; '.join(f'{k} {b}/{a}' for k, (a, b) in ck.items()) + ' |')
