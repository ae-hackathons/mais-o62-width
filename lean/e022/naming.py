# Under naming N ([2b] not in Q), list the possible indicator tuples for the doubled columns:
# ML2a = x^2 + 2 tau (d1 y + d2 ybar) + 2 xbar (t1 y + t2 ybar);  ML2b = y^2 + 2 ybar (s1 x + s2 xbar)
# d1: 2a=b, d2: 2a=-b, t1: 3a=b, t2: 3a=-b, s1: 3b=a, s2: 3b=-a.  Also check: naming N always exists.
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from coinc import eligible
from collections import defaultdict
tup = defaultdict(lambda: [10**9, None, 0])
for p in range(3, 102, 2):
    m = (p-1)//2
    for a0 in range(1, m+1):
        for b0 in range(a0+1, m+1):
            if not eligible(p, a0, b0): continue
            ok = False
            for (a, b) in ((a0, b0), (b0, a0)):
                if (2*b - a) % p == 0 or (2*b + a) % p == 0: continue   # naming N fails
                ok = True
                z = lambda e: int(e % p == 0)
                t = (z(2*a-b), z(2*a+b), z(3*a-b), z(3*a+b), z(3*b-a), z(3*b+a))
                r = tup[t]; r[2] += 1
                if p < r[0]: r[0], r[1] = p, (a, b)
            assert ok, (p, a0, b0)
print('naming N exists for every eligible pair; tuples (d1,d2,t1,t2,s1,s2): [min p, (a,b), count]')
for t in sorted(tup): print('  ', t, tup[t])
