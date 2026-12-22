# For each relation class: label coincidences it forces (seen at configs where it is the only class),
# smallest p overall, smallest prime p, and which configs have several classes at once.
import sys, itertools
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from coinc import LAB, val, eligible, canon_rel
from collections import defaultdict
PMAX = 101
def isprime(n): return n > 1 and all(n % q for q in range(2, int(n**.5)+1))
first_alone = {}; multi = defaultdict(lambda: [10**9, None, 0]); minprime = {}
for p in range(3, PMAX+1, 2):
    m = (p-1)//2
    for a in range(1, m+1):
        for b in range(1, m+1):
            if a == b or not eligible(p, a, b): continue
            pairs = defaultdict(list)
            for l1, l2 in itertools.combinations(LAB, 2):
                if val(l1,a,b,p) == val(l2,a,b,p):
                    g = LAB[l1][0]-LAB[l2][0]; d = LAB[l1][1]-LAB[l2][1]
                    pairs[canon_rel(g,d)].append((l1,l2,g,d))
            cls = frozenset(pairs)
            for r in cls:
                if isprime(p) and r not in minprime: minprime[r] = (p,a,b)
            if len(cls) == 1:
                r = next(iter(cls))
                if r not in first_alone: first_alone[r] = (p, a, b, pairs[r])
            if len(cls) >= 2:
                k = tuple(sorted(cls)); multi[k][2] += 1
                if p < multi[k][0]: multi[k][0], multi[k][1] = p, (a, b)
for r in sorted(first_alone):
    p, a, b, prs = first_alone[r]
    print(r, 'alone first at', (p, a, b), 'min prime', minprime.get(r))
    for l1, l2, g, d in prs: print('     ', l1, '=', l2, '   (', g, 'a +', d, 'b = 0 )')
print('classes never alone:', sorted(set(minprime) - set(first_alone)))
print('combinations of classes (min p, example, count):')
for k in sorted(multi): print('  ', k, multi[k])
