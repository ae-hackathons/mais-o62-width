# Symbolic checks for section 5.3 (entrywise identities at one row; conjugates are independent symbols).
import sympy as sp
x, xb, y, yb, u, ub, v, vb, tau, g = sp.symbols('x xb y yb u ub v vb tau g')
d1, d2, t1, t2, s1, s2, r1, r2 = sp.symbols('d1 d2 t1 t2 s1 s2 r1 r2')
on_Z = {y: 0, yb: 0, v: 0, vb: 0}
xp, up = s1*x + s2*xb, r1*u + r2*ub              # cross-term vectors, independent coefficients per side
ML2a = x**2 + 2*tau*(d1*y + d2*yb) + 2*xb*(t1*y + t2*yb)
MR2a = u**2 + 2*tau*(d1*v + d2*vb) + 2*ub*(t1*v + t2*vb)
ML2b, MR2b = y**2 + 2*yb*xp, v**2 + 2*vb*up
print('C5: ML2a = x^2 on Z:', sp.expand(ML2a.subs(on_Z) - x**2) == 0, '| MR2a = u^2 on Z:', sp.expand(MR2a.subs(on_Z) - u**2) == 0)
six = {'ML2b': ML2b, 'MR2b': MR2b, 'ybar v': yb*v, "x' vbar": xp*vb, 'y vbar': y*vb, "ybar u'": yb*up}
print('C6(iv): vanish on Z:', {k: sp.expand(e.subs(on_Z)) == 0 for k, e in six.items()})
# C2: with x v = alpha g, xbar v = beta g, xbar u = gamma g, x ubar = gamma' g:  beta*(x u) = alpha*gamma*g, alpha*(xbar ubar) = beta*gamma'*g
al, be, ga, gp = x*v/g, xb*v/g, xb*u/g, x*ub/g
print('C2: beta*xu = alpha*gamma*g:', sp.simplify(be*x*u - al*ga*g) == 0, '| alpha*xbar ubar = beta*gamma2*g:', sp.simplify(al*xb*ub - be*gp*g) == 0)
# C6(iv) A7 identity, same as Case A (independent cross-term coefficients on the two sides)
rho, pi = ML2b/y, MR2b/v
rho1, rho2, pi1, pi2 = yb*v/y, xp*vb/y, y*vb/v, yb*up/v
print('C6(iv) A7 identity:', sp.simplify(rho*pi - (y*v + 2*up*pi1 + 2*xp*rho1 + 4*pi2*rho2)) == 0)
# C4: on Z the tensor entries with label +-b vanish
L = [x, xb, y, yb]; R = [u, ub, v, vb]
nz = [(i, k) for i in range(4) for k in range(4) if sp.expand((L[i]*R[k]).subs(on_Z)) != 0]
print('C4: nonzero tensor entries on Z (0=a,1=-a,2=b,3=-b):', nz)
