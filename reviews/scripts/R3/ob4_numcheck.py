# Independent numeric test of the OB4 proof's core claim: if phi real, phi(z)=0, psi(z)=0
# (psi_j = phi_j z_j / conj z_j), and qbar in N = ker phi ∩ ker psi, then psi(q) = 0.
import numpy as np
from scipy.optimize import least_squares
rng = np.random.default_rng(7)
worst = 0; found = 0; ctrl=[]; vals=[]
for trial in range(400):
    def res(p):
        z = p[0:4] + 1j*p[4:8]; f = p[8:12]
        r = [f @ z.real, f @ z.imag]
        s = np.sum(f * z**2 / np.conj(z))
        return np.array(r + [s.real, s.imag, np.linalg.norm(f) - 1, np.linalg.norm(z) - 1])
    p0 = rng.normal(size=12)
    sol = least_squares(res, p0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    if np.max(np.abs(sol.fun)) > 1e-12: continue
    z = sol.x[0:4] + 1j*sol.x[4:8]; f = sol.x[8:12]
    if np.min(np.abs(z)) < 1e-3: continue
    psi = f * z / np.conj(z)
    M = np.vstack([f.astype(complex), psi])
    # N = null space of M (2-dim generically)
    _, sv, Vh = np.linalg.svd(M)
    if sv[-1] < 1e-8:   # psi ∝ phi: then psi(q) = 0 for all q in C anyway
        continue
    Nb = Vh[2:].conj().T     # basis of N
    for _ in range(5):
        qbar = Nb @ (rng.normal(size=2) + 1j*rng.normal(size=2))
        q = np.conj(qbar)
        val = abs(psi @ q) / np.linalg.norm(q)
        worst = max(worst, val); found += 1
        qr = rng.normal(size=4)+1j*rng.normal(size=4); qr -= Nb@ (Nb.conj().T@qr) * 0; ctrl.append(abs(psi@qr)/np.linalg.norm(qr)); vals.append(val)
print('instances tested:', found, ' max |psi(q)|/|q| =', worst)
print('median', np.median(vals), ' control (random q) median', np.median(ctrl))
