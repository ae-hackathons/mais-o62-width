"""Check r1_vp's equations on the exact E002 eight-unit network at p=5 (units 1..7)."""
import numpy as np, importlib.util, sys
spec = importlib.util.spec_from_file_location('r1_vp', __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'r1_vp.py'))
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
w = (1+1j)/2
rows = [  # tau, Xa, Xb, Ya, Yb
 (0, -0.5j, 0, -0.5j, 0),
 (0, 0.5, 0, -0.5, 0),
 (0, 0, 0.5, 0, 0.5),
 (0, 0, -0.5j, 0, 0.5j),
 (0.75, w, w, w, w),
 (1.5, w, -2*w, w, -2*w),
 (0.25, w, w/2, w, w/2)]
z = []
for t, xa, xb, ya, yb in rows:
    z += [t, np.real(xa), np.imag(xa), np.real(xb), np.imag(xb), np.real(ya), np.imag(ya), np.real(yb), np.imag(yb)]
z = np.array(z, float)
P = m.Problem(5, 1, 2, [2, -2, 4, -4])
print('E002 rows, kill all doubled blocks at p=5: residual', np.linalg.norm(P.residual(z)), P.diag(z)['vmax'], P.diag(z)['smin'])
# negative check: perturb offsets -> residual should become nonzero
z2 = z.copy(); z2[9*4] += 0.1
print('perturbed offset residual', np.linalg.norm(P.residual(z2)))
