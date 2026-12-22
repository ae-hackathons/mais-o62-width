"""Random marker configurations in Z/p: build the densest digraph the support lemma allows
(arc i->j iff i != j and mu_j in Six(Q_i)), and check
 (a) mu_j in Six(Q_i), i != j  =>  mu_j in Q_i or mu_j in X_i = {[u+w],[u-w]}   (never in sigma Q_i)
 (b) every vertex subset Z spans <= 3|Z| arcs
 (c) no bidirected K4
 (d) acyclic 3-colouring exists (exhaustive backtracking)."""
import sys, random, itertools

def canon(p, k):
    k %= p
    return min(k, p - k)

def acyclic(vs, adj):
    vs = set(vs); indeg = {v: 0 for v in vs}
    for v in vs:
        for w in adj[v]:
            if w in vs: indeg[w] += 1
    st = [v for v in vs if indeg[v] == 0]; seen = 0
    while st:
        v = st.pop(); seen += 1
        for w in adj[v]:
            if w in vs:
                indeg[w] -= 1
                if indeg[w] == 0: st.append(w)
    return seen == len(vs)

def three_col(n, adj):
    col = [-1] * n
    def rec(i):
        if i == n: return True
        for c in range(3):
            col[i] = c
            if acyclic([v for v in range(i + 1) if col[v] == c], adj) and rec(i + 1):
                return True
        col[i] = -1
        return False
    return rec(0)

def trial(p, rng):
    m = (p - 1) // 2
    P = list(range(1, m + 1)); sig = {a: canon(p, 2 * a) for a in P}
    free = set(P); comps = []
    order = P[:]; rng.shuffle(order)
    for u in order:
        if u not in free: continue
        cands = [w for w in free if w != u and sig[u] != u and sig[w] != w
                 and not (sig[u] == w and sig[w] == u)]
        if not cands or rng.random() < 0.15: continue
        w = rng.choice(cands); free -= {u, w}; comps.append((u, w))
    q = len(comps)
    mu = [sig[rng.choice(Q)] for Q in comps]
    assert len(set(mu)) == q
    adj = {i: set() for i in range(q)}; errs = []
    for i, (u, w) in enumerate(comps):
        six = {u, w, sig[u], sig[w], canon(p, u + w), canon(p, u - w)}
        X = {canon(p, u + w), canon(p, u - w)}
        for j in range(q):
            if j != i and mu[j] in six:
                adj[i].add(j)
                if not (mu[j] in (u, w) or mu[j] in X): errs.append(("a", p, comps[i], comps[j]))
    narcs = sum(len(a) for a in adj.values())
    if q <= 16:
        for z in range(1, q + 1):
            for Z in itertools.combinations(range(q), z):
                s = set(Z)
                if sum(len(adj[i] & s) for i in Z) > 3 * z: errs.append(("b", p, Z))
    for Z in itertools.combinations(range(q), 4):
        if all(j in adj[i] for i in Z for j in Z if i != j): errs.append(("c", p, Z))
    if q <= 16 and not three_col(q, adj): errs.append(("d", p, comps, mu))
    return q, narcs, errs

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    tot = 0; worst = 0; allerr = []
    for p in [p for p in range(7, 70, 2)]:
        for _ in range(N):
            q, a, e = trial(p, rng); tot += 1; allerr += e
            if q: worst = max(worst, a / q)
    print("trials", tot, "max arcs/q", round(worst, 3), "violations", len(allerr))
    for x in allerr[:10]: print(x)
