"""Theorem 3.2 sanity check: every 3-diregular digraph (loopless, digons allowed) other than
a disjoint union containing K4<->, is acyclically 3-colourable.
Exhaustive for n = 5, 6 (out-neighbourhoods as 3-subsets, in-degree 3 enforced); random for n <= 14."""
import itertools, random, sys
sys.setrecursionlimit(10000)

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
            if acyclic([v for v in range(i + 1) if col[v] == c], adj) and rec(i + 1): return True
        col[i] = -1
        return False
    return rec(0)

def has_k4(n, adj):
    return any(all(j in adj[i] for i in Z for j in Z if i != j) for Z in itertools.combinations(range(n), 4))

def exhaustive(n):
    opts = [[frozenset(c) for c in itertools.combinations([w for w in range(n) if w != v], 3)] for v in range(n)]
    cnt = bad = 0
    def rec(v, adj, indeg):
        nonlocal cnt, bad
        if v == n:
            if all(d == 3 for d in indeg):
                cnt += 1
                if not has_k4(n, adj) and not three_col(n, adj): bad += 1
            return
        for o in opts[v]:
            if all(indeg[w] < 3 for w in o):
                for w in o: indeg[w] += 1
                adj[v] = o; rec(v + 1, adj, indeg)
                for w in o: indeg[w] -= 1
    rec(0, {}, [0] * n)
    return cnt, bad

def random_direg(n, rng):
    # union of 3 random permutations without fixed points / repeats, retry
    while True:
        adj = {v: set() for v in range(n)}; ok = True
        for _ in range(3):
            for _t in range(200):
                pi = list(range(n)); rng.shuffle(pi)
                if all(pi[v] != v and pi[v] not in adj[v] for v in range(n)): break
            else:
                ok = False; break
            for v in range(n): adj[v].add(pi[v])
        if ok: return adj

if __name__ == "__main__":
    for n in (5, 6):
        print("n =", n, "3-diregular digraphs, non-3-dicolourable without K4<->:", exhaustive(n))
    rng = random.Random(7); bad = 0; tot = 0
    for n in range(5, 15):
        for _ in range(150):
            adj = random_direg(n, rng); tot += 1
            if not has_k4(n, adj) and not three_col(n, adj): bad += 1
    print("random 3-diregular (n=5..14):", tot, "bad:", bad)
