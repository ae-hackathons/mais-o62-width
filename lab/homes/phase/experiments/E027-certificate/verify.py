"""Read Owen's certificate as data. Check the real witness with integer arithmetic.

Run with Python 3.9+ and a path to the corrected October archive.
No files are extracted and no code from the archive is run.
"""
import hashlib
import json
import math
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path
from zipfile import ZipFile

ARCHIVE = "0d5f086b9c36fa4690153aea3f19549f26f0b669f4438addef2486426ba95c20"
DATA = "dbfac81edc99e793a8bd6ffa68b466ff96fb1e6b16ef08623475c19fafa1ef86"
G = (1, 0, -12, 0, 53, 0, -104, 0, 86, 0, -24, 0, 1)
H = (2048, 0, -3584, 0, 1792, 0, -224, 31)
K = (1, 0, -28, 0, 224, 0, -448, 248)  # K(k) = 8 H(k/4)
# Encode g^i k^j by i + 23*j. Products reach at most i=22 and j=12.
STRIDE = 23


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Element:
    """Sparse polynomials in g and k, divided by a positive common integer."""

    def __init__(self, terms, den=1):
        common = math.gcd(den, *terms.values())
        self.d = den // common
        self.terms = {e: n // common for e, n in terms.items() if n}

    def __add__(self, other):
        terms = {e: n * other.d for e, n in self.terms.items()}
        for e, n in other.terms.items():
            terms[e] = terms.get(e, 0) + self.d * n
        return Element(terms, self.d * other.d)

    def __neg__(self):
        return Element({e: -n for e, n in self.terms.items()}, self.d)

    def __mul__(self, other):
        # Reduce in descending encoded exponent. Each rewrite lowers the index.
        terms = {}
        for a, x in self.terms.items():
            for b, y in other.terms.items():
                terms[a + b] = terms.get(a + b, 0) + x * y
        for e in range(max(terms, default=-1), -1, -1):
            if not terms.get(e):
                continue
            j, i = divmod(e, STRIDE)
            if i >= 12:
                poly, step = G, 1
            elif j >= 7:
                poly, step = K, STRIDE
            else:
                continue
            n = terms.pop(e)
            for offset, coef in enumerate(poly[1:], 1):
                idx = e - offset * step
                terms[idx] = terms.get(idx, 0) - coef * n
        return Element(terms, self.d * other.d)

    def interval(self, g, k):
        # Both intervals are positive. Each unsigned monomial is increasing.
        lo = hi = Fraction(0)
        for e, n in self.terms.items():
            j, i = divmod(e, STRIDE)
            ends = [Fraction(n, self.d) * a**i * b**j for a, b in zip(g, k)]
            lo += min(ends)
            hi += max(ends)
        return lo, hi


ZERO = Element({})
ONE = Element({0: 1})


def read_element(data):
    nums, den = data["num"], data["den"]
    require(len(nums) == 84 and all(type(n) is int for n in nums), "numerator")
    require(type(den) is int and den > 0, "denominator")
    # Original basis uses h=k/4. Clear the powers of 4 in one step.
    return Element({i + STRIDE*j: nums[i + 12*j] * 4**(6-j)
                    for i in range(12) for j in range(7)}, den * 4**6)


def read_row(row, length):
    require(len(row) == length, "row length")
    return [read_element(x) for x in row]


def brackets(poly, box):
    def evaluate(x):
        value = 0
        for coefficient in poly:
            value = value*x + coefficient
        return value
    return 0 < box[0] < box[1] and evaluate(box[0]) * evaluate(box[1]) < 0


def real_roots(data, q):
    require(tuple(data["mg"]) == G and tuple(data["ph"]) == H, "tower")
    require(all(a * 4**(7-i) == 8*b for i, (a, b) in enumerate(zip(K, H))), "K")
    g = tuple(Fraction(data[s]) for s in ("g_lo", "g_hi"))
    k = tuple(4*Fraction(data[s]) for s in ("h_lo", "h_hi"))
    require(brackets(G, g) and brackets(K, k), "base brackets")
    coefficients = [x.interval(g, k) for x in q] + [(1, 1)]

    def sign(t):
        lo = hi = Fraction(0)
        for i, (a, b) in enumerate(coefficients):
            lo += min(a*t**i, b*t**i)
            hi += max(a*t**i, b*t**i)
        return (lo > 0) - (hi < 0)

    boxes = sorted((Fraction(l), Fraction(r)) for l, r in data["roots"])
    require(len(boxes) == 5, "root count")
    require(all(b < c for (_, b), (c, _) in zip(boxes, boxes[1:])), "overlap")
    for l, r in boxes:
        require(l < r and sign(l) * sign(r) == -1, "quintic bracket")
    print("Two base sign changes and five disjoint quintic sign changes verified.")


def moments(w, q):
    # m_j = [t^4](t^j W(t) mod q). Shifting by t moves the top
    # coefficient to t^5, where t^5 = -sum_i q_i t^i.
    result = [w[4]]
    for _ in range(8):
        w = [x + (-w[4]) * y for x, y in zip([ZERO] + w[:4], q)]
        result.append(w[4])
    return result


def square(poly):
    return [sum((poly[i]*poly[n-i] for i in range(5) if 0 <= n-i < 5), ZERO)
            for n in range(9)]


def check(data):
    q = read_row(data["quintic"], 5)
    real_roots(data, q)
    units = [[read_row(row[key], 7) for key in ("x", "y", "V")]
             for row in data["explicit"]]
    require(len(units) == 7, "explicit unit count")
    # The fourth explicit neuron pays for the input-independent square.
    x, y, _ = units[3]
    signs = (1, -1, 1, -1, 1, 1, -1)
    require(all(not e.terms for e in x), "constant left table")
    require(all(e.terms == {0: sign * e.d} for e, sign in zip(y, signs)),
            "signed right table")
    require(all(len(data[key]) == 7 for key in ("X", "Y", "W")), "table size")
    X, Y, W = [[read_row(row, 5) for row in data[key]]
               for key in ("X", "Y", "W")]
    ms = [moments(w, q) for w in W]

    def residual(a, b, c, target):
        explicit = ZERO
        for x, y, v in units:
            s = x[a] + y[b]
            explicit = explicit + v[c] * (s * s)
        coeffs = square([x + y for x, y in zip(X[a], Y[b])])
        mixed = sum((u*v for u, v in zip(coeffs, ms[c])), ZERO)
        return explicit + mixed + (-ONE if target else ZERO)

    matches = 0
    for a, b, c in product(range(7), repeat=3):
        value = residual(a, b, c, (a+b) % 7 == c)
        require(not value.terms, f"unverified equation at {(a,b,c)}")
        matches += 1
    print(f"Width 7+5=12. Exactly {matches} coordinate equations verified.")
    # Deliberately change target at (0,0,0) to zero. Require +1 in the
    # coefficient ring, which maps to +1 at every real specialization.
    wrong = residual(0, 0, 0, False)
    require(wrong.terms == {0: wrong.d}, "negative control")
    print("False zero target at (0,0,0) rejected with residual +1.")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    require(hashlib.sha256(path.read_bytes()).hexdigest() == ARCHIVE, "archive digest")
    with ZipFile(path) as archive:
        raw = archive.read("mais-o62-followup/certificates/cert_p7_H12.json")
    require(hashlib.sha256(raw).hexdigest() == DATA, "certificate digest")
    check(json.loads(raw))
