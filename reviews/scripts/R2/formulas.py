"""Check the bound formulas of E021, E022, E023, E028 against known values and upper bounds."""
import itertools
from math import gcd

def fgh_cyclic(p):
    return (int(p % 3 == 0), int(p % 5 == 0), int(p % 7 == 0))

def e021(p):
    m = (p - 1) // 2
    f = int(p % 3 == 0)
    b = 1 + 4 * m - (m + f) // 2
    extra = b + (1 if (m % 2 == 0 and gcd(p, 15) == 1 and p >= 5) else 0)
    return b, extra

def e022(p):
    m = (p - 1) // 2
    f, g, _ = fgh_cyclic(p)
    return 1 + 4 * m - (2 * m + 3 * f + g) // 5

def e023(p):
    m = (p - 1) // 2
    f, g, _ = fgh_cyclic(p)
    d = m - f - 2 * g
    U = 1 + 4 * m - f - g
    return U - max(0, (3 * d - 1) // 8)

def e028(m, f, g, h):
    d = m - f - 2 * g
    U = 1 + 4 * m - f - g
    return U - d // 3, U - h, d, U

def e015(p):
    return 2 * p - 1 - int(p % 3 == 0) - int(p % 5 == 0)

known = {3: 4, 5: 8, 7: 12}
print("p  E021 E021x E022 E023 E028lo E028up E015 (3p+3)/2")
bad = []
for p in range(3, 20001, 2):
    m = (p - 1) // 2
    f, g, h = fgh_cyclic(p)
    lo28, up28, d, U = e028(m, f, g, h)
    b21, x21 = e021(p)
    b22, b23 = e022(p), e023(p)
    pub = (3 * p + 3) // 2 if p >= 7 else None
    if p <= 51 or p in (85, 135, 343):
        print(p, b21, x21, b22, b23, lo28, up28, e015(p), pub)
    # consistency checks
    for name, lo in (("E021", b21), ("E021x", x21), ("E022", b22), ("E023", b23), ("E028", lo28)):
        if lo > up28:
            bad.append((p, name, lo, up28))
        if p in known and lo > known[p]:
            bad.append((p, name, lo, "known", known[p]))
    if p in known and up28 < known[p]:
        bad.append((p, "upper below known", up28))
    # E028 lower should dominate E021 base and E023
    if lo28 < b21 or lo28 < b23:
        bad.append((p, "E028 weaker", lo28, b21, b23))
    if d < 3 * h:
        bad.append((p, "d<3h"))
print("violations (cyclic up to 20001):", bad[:20], len(bad))

# Exact identity check of the floor comparison claimed in E028 Sec 3
for d in range(1, 10000):
    assert d // 3 <= (3 * d - 1) // 8, d
print("floor(d/3) <= floor((3d-1)/8) for 1<=d<10000: ok")

# General finite abelian groups of odd order: G = prod Z/n_i ; dual isomorphic to G.
def count_order(ns, ell):
    # number of elements x with ell*x = 0 in prod Z/n_i, minus 1, divided by (ell-1) = subgroups of order ell (ell prime)
    tot = 1
    for n in ns:
        tot *= gcd(n, ell)
    return (tot - 1) // (ell - 1)

def group_table(ns):
    N = 1
    for n in ns:
        N *= n
    m = (N - 1) // 2
    f, g, h = count_order(ns, 3), count_order(ns, 5), count_order(ns, 7)
    lo, up, d, U = e028(m, f, g, h)
    return N, m, (f, g, h), d, lo, up

rows = [((3,),), ((5,),), ((7,),), ((9,),), ((3, 3),), ((15,),), ((23,),), ((25,),), ((5, 5),),
        ((49,),), ((7, 7),), ((343,),), ((7, 7, 7),)]
print("\nE028 table recomputed: group, (f,g,h), d, lower, upper")
for (ns,) in rows:
    N, m, fgh, d, lo, up = group_table(ns)
    print(ns, fgh, d, lo, up)

# random/odd groups: check lower <= upper and d >= 3h
bad = []
odd_cyc = [3, 5, 7, 9, 11, 13, 15, 21, 25, 27, 35, 45, 49, 63, 75, 105]
for r in range(1, 4):
    for ns in itertools.combinations_with_replacement(odd_cyc, r):
        N, m, fgh, d, lo, up = group_table(ns)
        if lo > up or d < 3 * fgh[2]:
            bad.append((ns, fgh, d, lo, up))
for r in range(1, 6):
    for ell in (3, 5, 7):
        ns = (ell,) * r
        N, m, fgh, d, lo, up = group_table(ns)
        print("elementary", ell, r, "lower", lo, "upper", up, "formula 1+11(7^r-1)/6" if ell == 7 else "",
              1 + 11 * (7 ** r - 1) // 6 if ell == 7 else "")
print("general-group violations:", bad[:10], len(bad))
