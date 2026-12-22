# Coincidence table for E022: all odd p <= PMAX, all eligible {[a],[b]}.
import sys, itertools
from collections import defaultdict
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 101
LAB = {'0':(0,0),'a':(1,0),'-a':(-1,0),'b':(0,1),'-b':(0,-1),'2a':(2,0),'-2a':(-2,0),
       '2b':(0,2),'-2b':(0,-2),'a+b':(1,1),'-(a+b)':(-1,-1),'a-b':(1,-1),'-(a-b)':(-1,1),
       '3a':(3,0),'-3a':(-3,0),'3b':(0,3),'-3b':(0,-3)}
SUPP = ['0','a','-a','b','-b']
def val(l,a,b,p): al,be = LAB[l]; return (al*a+be*b) % p
def eligible(p,a,b):
    if (3*a)%p==0 or (3*b)%p==0 or a%p==0 or b%p==0: return False
    if (a-b)%p==0 or (a+b)%p==0: return False
    sw = ((2*a-b)%p==0 or (2*a+b)%p==0) and ((2*b-a)%p==0 or (2*b+a)%p==0)
    return not sw
def canon_rel(g,d):
    # relation g*a + d*b = 0, up to overall sign, a->-a, b->-b, a<->b
    return tuple(sorted((abs(g),abs(d))))
def lrow(k,a,b,p):
    # symbolic Lrow(k) = sum_t X(t)X(k-t) + 2 Y0 X(k), X supported on SUPP labels.
    # returns dict monomial->coeff; monomial = sorted tuple of symbols
    sym = {val(l,a,b,p):('X'+l if l!='0' else 'X0') for l in SUPP}
    out = defaultdict(int)
    for t,s1 in sym.items():
        s2 = sym.get((k-t)%p)
        if s2: out[tuple(sorted((s1,s2)))] += 1
    if k%p in sym: out[tuple(sorted(('Y0',sym[k%p])))] += 2
    return {m:c for m,c in out.items() if c}
def predicted(which,a,b,p):
    # predicted formula at column 2a (which='a') or 2b (which='b'), from the four indicators
    s,o = (a,b) if which=='a' else (b,a)
    S = 'Xa' if which=='a' else 'Xb'; mS = 'X-a' if which=='a' else 'X-b'
    O = {1:('Xb' if which=='a' else 'Xa'), -1:('X-b' if which=='a' else 'X-a')}
    f = defaultdict(int); f[(S,S)] += 1
    for e in (1,-1):
        if (2*s - e*o)%p==0:   # 2s = e*o : offset term 2(X0+Y0) X(e o)
            f[tuple(sorted(('X0',O[e])))] += 2; f[tuple(sorted(('Y0',O[e])))] += 2
        if (3*s - e*o)%p==0:   # 3s = e*o : cross term 2 X(-s) X(e o)
            f[tuple(sorted((mS,O[e])))] += 2
    return dict(f)
rels = {}      # canon relation -> (min p, example, count)
sigs = {}      # doubled-column signature -> (min p, example, count)
nconf = 0
for p in range(3,PMAX+1,2):
    m = (p-1)//2
    for a in range(1,m+1):
        for b in range(1,m+1):
            if a==b or not eligible(p,a,b): continue
            nconf += 1
            # check formula at 2a, 2b (and -2a,-2b by the a->-a, b->-b symmetric run)
            for (A,B) in ((a,b),(p-a,p-b),(a,p-b),(p-a,b)):
                for w,k in (('a',2*A),('b',2*B)):
                    got = lrow(k,A,B,p); pr = predicted(w,A,B,p)
                    if {m_:c for m_,c in got.items()} != pr:
                        print('MISMATCH',p,A,B,w,got,pr); sys.exit(1)
            # coincidences
            found = set()
            for l1,l2 in itertools.combinations(LAB,2):
                if val(l1,a,b,p)==val(l2,a,b,p):
                    g = LAB[l1][0]-LAB[l2][0]; d = LAB[l1][1]-LAB[l2][1]
                    found.add(canon_rel(g,d))
            for r in found:
                if r not in rels: rels[r] = [p,(a,b),0]
                rels[r][2] += 1
            # signature: which of 2a=±b, 3a=±b, 2b=±a, 3b=±a hold (unordered names)
            ind = lambda s,o,n: any((n*s-e*o)%p==0 for e in (1,-1))
            sA = ('D' if ind(a,b,2) else '')+('T' if ind(a,b,3) else '')
            sB = ('D' if ind(b,a,2) else '')+('T' if ind(b,a,3) else '')
            sig = tuple(sorted((sA or '-', sB or '-')))
            if sig not in sigs: sigs[sig] = [p,(a,b),0]
            sigs[sig][2] += 1
print('eligible ordered configs (a!=b, a,b in 1..m):', nconf, 'formula check: OK')
print('relations |g| a = +-|d| b  (canonical, from label coincidences):')
for r in sorted(rels): print('  ',r, 'min p', rels[r][0], 'ex (a,b)', rels[r][1], 'count', rels[r][2])
print('doubled-column signatures (per pair: D = 2s=±o, T = 3s=±o):')
for s in sorted(sigs): print('  ',s, 'min p', sigs[s][0], 'ex', sigs[s][1], 'count', sigs[s][2])
