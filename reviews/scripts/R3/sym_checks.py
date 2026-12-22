# Independent symbolic checks for R3 (not reusing the blueprint's scripts).
import sympy as sp, itertools

# --- (1) A7 polynomial identity, per entry; x', u' arbitrary symbols
y,yb,v,vb,xp,up = sp.symbols('y yb v vb xp up')
lhs = (y**2 + 2*yb*xp)*(v**2 + 2*vb*up)
rhs = (y*v)*(y*v) + 2*up*y*(y*vb) + 2*xp*v*(yb*v) + 4*(yb*up)*(xp*vb)
print('A7 identity:', sp.expand(lhs-rhs)==0)
# after substitution: y*rho*v*pi = yv*(yv + 2u'pi1 + 2x'rho1 + 4 pi2 rho2) where
# y*v-bar = v*pi1, yb*v = y*rho1, x'*vb = y*rho2, yb*u' = v*pi2
rho,pi_,pi1,rho1,pi2,rho2 = sp.symbols('rho pi pi1 rho1 pi2 rho2')
sub_rhs = (y*v)*(y*v) + 2*up*y*(v*pi1) + 2*xp*v*(y*rho1) + 4*(v*pi2)*(y*rho2)
print('A7 factor yv:', sp.expand(sub_rhs - y*v*(y*v+2*up*pi1+2*xp*rho1+4*pi2*rho2))==0)

# --- (2) Lrow(2a), Lrow(2b) by raw convolution at concrete (p,a,b), all coincidence types, all signs
def lrow_terms(p,a,b,k):
    # X supported on {0,a,-a,b,-b}; returns dict of monomials in symbols
    X = {0: sp.Symbol('X0'), a%p: sp.Symbol('x'), (-a)%p: sp.Symbol('xb'),
         b%p: sp.Symbol('y'), (-b)%p: sp.Symbol('yb')}
    Y0 = sp.Symbol('Y0')
    s = sum(X.get(t,0)*X.get((k-t)%p,0) for t in range(p)) + 2*Y0*X.get(k%p,0)
    return sp.expand(s)
x,xb,X0,Y0 = sp.symbols('x xb X0 Y0'); tau = X0+Y0
def predicted(p,a,b,which):
    S = lambda t: {a%p:x,(-a)%p:xb,b%p:y,(-b)%p:yb}.get(t%p,0)
    if which=='2a':
        return sp.expand(x**2 + 2*tau*S(2*a) + 2*xb*S(3*a))
    else:
        return sp.expand(y**2 + 2*yb*S(3*b) + 2*tau*S(2*b))
bad=0; n=0; cases=set()
for p in range(7,62,2):
    for a in range(1,p):
        for b in range(1,p):
            if (a-b)%p==0 or (a+b)%p==0: continue
            if (3*a)%p==0 or (3*b)%p==0: continue
            sa={a%p,(-a)%p}; sb={b%p,(-b)%p}
            swap = ((2*a)%p in sb) and ((2*b)%p in sa)
            if swap: continue
            if (2*b)%p in sa: continue  # naming N: [2b] not in Q
            for which in ('2a','2b'):
                k = (2*a)%p if which=='2a' else (2*b)%p
                n+=1
                if sp.expand(lrow_terms(p,a,b,k)-predicted(p,a,b,which))!=0:
                    bad+=1; print('MISMATCH',p,a,b,which)
            cases.add(((2*a)%p in sb, (3*a)%p in sb, (3*b)%p in sa))
print('column formula checks:',n,'mismatches:',bad,'(d,t,s) patterns seen:',sorted(cases))

# --- (3) OB4 key identity and Lemma R equivalences (symbolic, 4 rows)
z = sp.symbols('z1:5'); zb = sp.symbols('zb1:5'); phi = sp.symbols('f1:5', real=True); w = sp.symbols('w1:5')
psi = [phi[j]*z[j]/zb[j] for j in range(4)]
print('psi(zbar)=phi(z):', sp.simplify(sum(psi[j]*zb[j] for j in range(4)) - sum(phi[j]*z[j] for j in range(4)))==0)
# phi(w/zb) for w = z*w'  equals psi(w')
print('z*w in zb*C <=> psi(w)=0:', sp.simplify(sum(phi[j]*(z[j]*w[j])/zb[j] for j in range(4)) - sum(psi[j]*w[j] for j in range(4)))==0)
