"""Label arithmetic checks for the Theorem B assembly (cyclic Z/p)."""
import sys, itertools

def canon(p, k):
    k %= p
    return min(k, p - k)

def run(PMAX):
    bad = []
    for p in range(3, PMAX + 1, 2):
        m = (p - 1) // 2
        P = list(range(1, m + 1))
        sig = {a: canon(p, 2 * a) for a in P}
        f = int(p % 3 == 0); g = int(p % 5 == 0)
        fixed = [a for a in P if sig[a] == a]
        two = [a for a in P if sig[a] != a and sig[sig[a]] == a]
        if len(fixed) != f or len(two) != 2 * g:
            bad.append(("fixed/2cyc", p, fixed, two))
        if m - f - 2 * g < 0:
            bad.append(("d<0", p))
        # row support: frequencies of {u,w} plus sums, as pairs, inside Q u sigmaQ u {[u+w],[u-w]}
        for u, w in itertools.combinations(P, 2):
            A = [u, p - u, w, p - w]
            S = {canon(p, a) for a in A} | {canon(p, a + b) for a in A for b in A if (a + b) % p}
            allowed = {u, w, sig[u], sig[w], canon(p, u + w), canon(p, u - w)}
            if not S <= allowed:
                bad.append(("support", p, u, w))
            if canon(p, u + w) == canon(p, u - w):
                bad.append(("cross coincide", p, u, w))
        # K4 lemma: 4 distinct pairs, every triple has a signed zero sum => one is fixed
        def signed0(a, b, c):
            return any((ea * a + eb * b + c) % p == 0 for ea in (1, -1) for eb in (1, -1))
        for A, B in itertools.combinations(P, 2):
            C, D = canon(p, A + B), canon(p, A - B)
            quad = {A, B, C, D}
            if len(quad) < 4:
                continue
            if all(signed0(*t) for t in itertools.combinations(sorted(quad), 3)):
                if not any(sig[x] == x for x in quad):
                    bad.append(("K4 labels without fixed pair", p, sorted(quad)))
    return bad

if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 401
    b = run(PMAX)
    print("checked odd p up to", PMAX, "violations:", len(b))
    for x in b[:20]:
        print(x)
