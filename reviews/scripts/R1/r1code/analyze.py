"""Apply the E021/E022 pipeline to an exact network (x, y, V arrays) and report the structure."""
import sys, itertools
import numpy as np
from scipy.linalg import qr
d = np.load(sys.argv[1]); xs, ys, Vs = d['x'], d['y'], d['V']
H, p = xs.shape; m = (p - 1) // 2
om = np.exp(2j * np.pi / p)
Zs = np.array([[om**(i * s) for i in range(1, m + 1)] for s in range(p)])  # p x m
Svec = Vs.sum(1)
b0 = int(np.argmax(np.abs(Svec)))
F = Vs @ Zs  # H x m
keep = [j for j in range(H) if j != b0]
c = F[keep] - np.outer(Svec[keep] / Svec[b0], F[b0])  # n x m complex
n = len(keep)
tau = xs[keep].mean(1) + ys[keep].mean(1)
xc = xs[keep] - xs[keep].mean(1, keepdims=True); yc = ys[keep] - ys[keep].mean(1, keepdims=True)
labs = [k for i in range(1, m + 1) for k in (i, p - i)]  # signed labels
def coef(t, k): return (t * om**(-k * np.arange(p))).sum(-1) / p
X = np.stack([coef(xc, k) for k in labs], 1); Y = np.stack([coef(yc, k) for k in labs], 1)  # n x 2m
li = {k: t for t, k in enumerate(labs)}
# interaction identity check: V_i = 2 c_i
T = np.stack([X[:, li[k]] * Y[:, li[l]] for k in labs for l in labs], 0)  # (2m)^2 x n
err = 0
for i in range(1, m + 1):
    tgt = np.array([1.0 if (k == i and l == i) else 0 for k in labs for l in labs])
    err = max(err, np.abs(T @ (2 * c[:, i - 1]) - tgt).max())
print(f'p={p} H={H} n={n} eliminated unit {b0}; interaction identity error {err:.2e}')
# single-input marginals
def marg(S, k):
    out = np.zeros(n, complex)
    for a_, b_ in itertools.product(labs, labs):
        if (a_ + b_) % p == k: out += S[:, li[a_]] * S[:, li[b_]]
    return out + 2 * tau * S[:, li[k]]
Lm = np.stack([marg(X, k) for k in labs], 1); Rm = np.stack([marg(Y, k) for k in labs], 1)
print('actual readout kills marginals:', np.abs((2 * c).T @ Lm).max(), np.abs((2 * c).T @ Rm).max())
# rank of P (real tensors)
Tr = np.vstack([T.real, T.imag])
sv = np.linalg.svd(Tr, compute_uv=False); print('singular values of P:', np.round(sv, 6))
r = int((sv > 1e-9 * sv[0]).sum()); print('rank r =', r)
_, _, piv = qr(Tr, pivoting=True); basis = sorted(piv[:r])
Vp = np.zeros((m, n), complex)
for i in range(1, m + 1):
    tgt = np.array([1.0 if (k == i and l == i) else 0 for k in labs for l in labs])
    sol, *_ = np.linalg.lstsq(T[:, basis], tgt, rcond=None)
    Vp[i - 1, basis] = sol
print('C\' residual:', max(np.abs(T @ Vp[i] - np.array([1.0 if (k == i+1 and l == i+1) else 0 for k in labs for l in labs])).max() for i in range(m)))
sup = [set(np.nonzero(np.abs(Vp[i]) > 1e-8)[0]) for i in range(m)]
for i in range(m): print(f' support of output pair {i+1} in C\':', sorted(sup[i]))
# E blocks
E_L = Vp @ Lm; E_R = Vp @ Rm
for i in range(m):
    row = []
    for j in range(1, m + 1):
        v = max(abs(E_L[i, li[j]]), abs(E_R[i, li[j]]), abs(E_L[i, li[p-j]]), abs(E_R[i, li[p-j]]))
        row.append(f'[{j}]:{v:.2e}')
    print(f' E row pair {i+1}:', ' '.join(row))
Er = np.vstack([np.hstack([E_L.real, E_L.imag, E_R.real, E_R.imag]), np.hstack([E_L.imag, -E_L.real, E_R.imag, -E_R.real])])
print('rank E (real) ~', np.linalg.matrix_rank(Er, tol=1e-8), ' n - r =', n - r)
