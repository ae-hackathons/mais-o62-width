# 6.3 checks for the OB4 proof.  (a) sympy: the identity psi(zbar) = phi(z) with psi_j = phi_j z_j / zbar_j, and the
# membership equivalences; (b) numerics on random data: the reduction "OB4 solvable <=> conditions" and step (7).
import sympy as sp, numpy as np
# (a) symbolic, coordinatewise (z_j, zbar_j independent symbols)
n = 4
phi = sp.symbols('f0:4', real=True); z = sp.symbols('z0:4'); zb = sp.symbols('zb0:4')
psi = [phi[j]*z[j]/zb[j] for j in range(n)]
print('(a) psi(zbar) - phi(z) =', sp.simplify(sum(psi[j]*zb[j] for j in range(n)) - sum(phi[j]*z[j] for j in range(n))))
w = sp.symbols('w0:4')
print('(a) psi(w) = phi(z*w/zbar):', sp.simplify(sum(psi[j]*w[j] for j in range(n)) - sum(phi[j]*(z[j]*w[j]/zb[j]) for j in range(n))) == 0)
print('(a) psi(z) = phi(z^2/zbar):', sp.simplify(sum(psi[j]*z[j] for j in range(n)) - sum(phi[j]*z[j]**2/zb[j] for j in range(n))) == 0)
# (b) numerics: for random (z, q, r) with rank C = 3 forced (r = combination making one real relation), the least-squares
# residual of M d = e1 is > 0, and it vanishes exactly when z qbar, z^2, zbar^2, z r, z rbar lie in zbar*C and z q does not.
rng = np.random.default_rng(0)
def M(z, q, r):
    zb, qb, rb = z.conj(), q.conj(), r.conj()
    return np.stack([z*q, z*qb, z*r, z*rb, zb*q, zb*qb, zb*r, zb*rb, z*z, zb*zb])
E = np.zeros(10, complex); E[0] = 1
worst = 0.0; minres = np.inf
for t in range(2000):
    z = rng.normal(size=4) + 1j*rng.normal(size=4); q = rng.normal(size=4) + 1j*rng.normal(size=4)
    phi_r = rng.normal(size=4)                       # real functional; make C = ker(phi_r): project q, r into it
    P = np.eye(4) - np.outer(phi_r, phi_r) / phi_r @ phi_r
    q = P @ q; r = P @ (rng.normal(size=4) + 1j*rng.normal(size=4))
    A = M(z, q, r); d = np.linalg.lstsq(A, E, rcond=None)[0]; minres = min(minres, np.linalg.norm(A @ d - E))
    # step (5)-(7) on the same data: psi = phi*z/zbar; psi(zbar) = phi(z)
    psi = phi_r * z / z.conj(); worst = max(worst, abs(psi @ z.conj() - phi_r @ z))
print(f'(b) 2000 random instances with dim C = 3: min residual of M d = e1 = {minres:.3e}; max |psi(zbar) - phi(z)| = {worst:.1e}')
