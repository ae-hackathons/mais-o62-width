"""Brute-force the final count: with the constraints of Section 2 and the least n they allow,
3(4m - n) <= m + 2f + g, i.e. n + 1 >= U - floor(d/3)."""
import itertools
viol = 0; cases = 0
for m in range(1, 13):
  for f in (0, 1):
    for g in (0, 1):
      for x, a in itertools.product(range(2), repeat=2):
        if x + a > f: continue
        for b, k in itertools.product(range(2), repeat=2):
          if k + b > g: continue
          for v in range(0, m // 3 + 1):
            for t in range(0, m // 2 + 1):
              for s in range(0, m + 1):
                if x + s + 2 * (a + b + t) + 3 * v > m: continue
                for c in range(0, s // 3 + 1):
                  for N in range(0, s + 1):
                    if s < N + 2 * k + 3 * c: continue
                    Sp = s - k - c
                    q = max(t - N, 0)          # least number of surviving markers
                    kap = -(-q // 3)            # least acyclic class
                    r = max(4 * m - (x + s + a + b + t + v), 0)
                    n = r + Sp + kap
                    cases += 1
                    if 3 * (4 * m - n) > m + 2 * f + g:
                      viol += 1
                      if viol < 5: print("viol", m, f, g, x, s, a, b, t, v, k, c, N)
print("cases", cases, "violations", viol)
# formula sanity: U - floor(d/3) for small cyclic p
for p in (3, 5, 7, 9, 11, 13, 15, 23, 25, 49, 343):
    m = (p - 1) // 2; f = int(p % 3 == 0); g = int(p % 5 == 0); h = int(p % 7 == 0)
    d = m - f - 2 * g; U = 1 + 4 * m - f - g
    print(p, "lower", U - d // 3, "upper", U - h)
