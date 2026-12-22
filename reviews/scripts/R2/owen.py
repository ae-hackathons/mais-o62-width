"""Evaluate Owen's width-12 certificate for Z/7 numerically (high-precision Decimal), as data only.
Writes the 12 units (left table, right table, readout) to owen7.npz.
Usage: python3 -I owen.py <path-to-owen-v2.zip> <outdir>
"""
import json
import sys
import zipfile
from decimal import Decimal, getcontext
from fractions import Fraction

import numpy as np

getcontext().prec = 90

zpath, outdir = sys.argv[1], sys.argv[2]
with zipfile.ZipFile(zpath) as z:
    d = json.loads(z.read("mais-o62-followup/certificates/cert_p7_H12.json"))

def D(fr):
    fr = Fraction(fr)
    return Decimal(fr.numerator) / Decimal(fr.denominator)

g = (D(d["g_lo"]) + D(d["g_hi"])) / 2
h = (D(d["h_lo"]) + D(d["h_hi"])) / 2

def poly_eval(coeffs_desc, x):
    v = Decimal(0)
    for c in coeffs_desc:
        v = v * x + Decimal(c)
    return v

# refine g, h by Newton on the base polynomials (descending coefficients)
def newton(coeffs, x):
    der = [c * (len(coeffs) - 1 - i) for i, c in enumerate(coeffs[:-1])]
    for _ in range(20):
        x = x - poly_eval(coeffs, x) / poly_eval(der, x)
    return x
g = newton(d["mg"], g)
h = newton(d["ph"], h)
print("G(g)=", float(poly_eval(d["mg"], g)), "H(h)=", float(poly_eval(d["ph"], h)))

def elem(e):
    nums, den = e["num"], e["den"]
    v = Decimal(0)
    for j in range(7):
        for i in range(12):
            n = nums[i + 12 * j]
            if n:
                v += Decimal(n) * g ** i * h ** j
    return v / Decimal(den)

q = [elem(e) for e in d["quintic"]] + [Decimal(1)]  # ascending q_0..q_4, 1

def qeval(t):
    v = Decimal(0)
    for c in reversed(q):
        v = v * t + c
    return v

def qder(t):
    v = Decimal(0)
    for i in range(5, 0, -1):
        v = v * t + q[i] * i
    return v

taus = []
for lo, hi in d["roots"]:
    t = (D(lo) + D(hi)) / 2
    for _ in range(30):
        t = t - qeval(t) / qder(t)
    taus.append(t)
print("quintic residuals", [float(qeval(t)) for t in taus])

L = []; R = []; V = []
for unit in d["explicit"]:
    L.append([elem(e) for e in unit["x"]])
    R.append([elem(e) for e in unit["y"]])
    V.append([elem(e) for e in unit["V"]])
X = [[elem(e) for e in row] for row in d["X"]]  # X[a][i]
Y = [[elem(e) for e in row] for row in d["Y"]]
W = [[elem(e) for e in row] for row in d["W"]]
for t in taus:
    L.append([sum(X[a][i] * t ** i for i in range(5)) for a in range(7)])
    R.append([sum(Y[b][i] * t ** i for i in range(5)) for b in range(7)])
    qp = qder(t)
    V.append([sum(W[c][i] * t ** i for i in range(5)) / qp for c in range(7)])

# exact check in Decimal
maxres = Decimal(0)
for a in range(7):
    for b in range(7):
        for c in range(7):
            s = sum(V[j][c] * (L[j][a] + R[j][b]) ** 2 for j in range(12))
            s -= 1 if (a + b) % 7 == c else 0
            maxres = max(maxres, abs(s))
print("Owen Z/7 width 12: max residual (90-digit Decimal) =", float(maxres))
print("unit 4 (index 3) left:", [float(x) for x in L[3]], "right:", [float(x) for x in R[3]])
print("max |table| =", max(float(abs(x)) for row in L + R for x in row),
      " max |readout| =", max(float(abs(x)) for row in V for x in row))
np.savez(outdir + "/owen7.npz", L=np.array([[float(x) for x in r] for r in L]),
         R=np.array([[float(x) for x in r] for r in R]), V=np.array([[float(x) for x in r] for r in V]))
