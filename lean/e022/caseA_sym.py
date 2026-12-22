# Symbolic checks for Case A (section 4). Entrywise identities at one row; all symbols are complex scalars,
# conjugates are independent symbols (yb = conj y etc.), so the check is purely algebraic.
import sympy as sp
x, xb, y, yb, u, ub, v, vb, s1, s2, t1, t2 = sp.symbols('x xb y yb u ub v vb s1 s2 t1 t2')
# arbitrary cross-term coefficients, independent on the two sides
xp = s1*x + s2*xb          # x' in span{x, xbar}
up = t1*u + t2*ub          # u' in span{u, ubar}
ML = y**2 + 2*yb*xp        # Lrow(2b)
MR = v**2 + 2*vb*up        # Rrow(2b)
rho, pi = ML/y, MR/v       # ML = y*rho, MR = v*pi
rho1 = yb*v/y              # ybar v  = y * rho1
rho2 = xp*vb/y             # x' vbar = y * rho2
pi1 = y*vb/v               # y vbar  = v * pi1
pi2 = yb*up/v              # ybar u' = v * pi2
lhs = rho*pi
rhs = y*v + 2*up*pi1 + 2*xp*rho1 + 4*pi2*rho2
print('A8 identity  rho*pi = yv + 2u'"'"'pi1 + 2x'"'"'rho1 + 4 pi2 rho2 :', sp.simplify(lhs - rhs) == 0)
# division-free form: (y^2+2ybar x')(v^2+2vbar u') = yv*(yv) + 2u'*y*(y vbar) + 2x'*v*(ybar v) + 4(ybar u')(x' vbar)
df = sp.expand(ML*MR - (y*v*y*v + 2*up*y*(y*vb) + 2*xp*v*(yb*v) + 4*(yb*up)*(xp*vb)))
print('A8 division-free identity:', df == 0)
# bookkeeping: each product used is L(k)R(l); record (k,l) and check the claims
L = {'a': x, '-a': xb, 'b': y, '-b': yb}; R = {'a': u, '-a': ub, 'b': v, '-b': vb}
def lab(prod):
    for k, lk in L.items():
        for l, rl in R.items():
            if sp.expand(prod - lk*rl) == 0: return (k, l)
    return None
claims = {  # name: (products spanning it, required property)
 'y*Y0 unmatched (in K)': ([y*u, y*ub, y*vb], lambda k, l: k != l),
 'v*X0 unmatched (in K)': ([x*v, xb*v, yb*v], lambda k, l: k != l),
 'ybar v in K':           ([yb*v], lambda k, l: k != l),
 "x' vbar in K":          ([x*vb, xb*vb], lambda k, l: k != l),
 'y vbar in K':           ([y*vb], lambda k, l: k != l),
 "ybar u' in K":          ([yb*u, yb*ub], lambda k, l: k != l),
 'X0*Y0 not (b,b)':       ([pp*qq for pp in (x, xb, yb) for qq in (u, ub, vb)], lambda k, l: (k, l) != ('b', 'b')),
}
for name, (prods, ok) in claims.items():
    labs = [lab(q) for q in prods]
    print(f'{name:24s}', all(lb is not None and ok(*lb) for lb in labs), labs)
