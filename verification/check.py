"""Cross-check the certificate stored in Lean, using Python integers only."""
from ast import literal_eval
from itertools import combinations_with_replacement
from math import gcd, prod
from pathlib import Path
import re

source = (Path(__file__).resolve().parents[1] / "Zhu75" / "Certificate.lean").read_text()

def extract(name):
    literal = re.search(r"def " + name + r" .*?:=\s*(\[.*?\])\n\n", source, re.S)
    return literal_eval(literal.group(1))

def profiles(n, b):
    return [z for z in combinations_with_replacement(range(b + 1), n) if sum(z) == 14]

def words(cost, cap=8):
    if not cost:
        yield ()
    for j in range(1, min(cap, cost) + 1):
        for tail in words(cost - j, j):
            yield (j,) + tail

def value(z, js):
    return prod(sum(x ** (j + 1) for x in z) for j in js)

def rank(rows):
    pivots = {}
    for r in rows:
        while any(r):
            i = next(i for i, x in enumerate(r) if x)
            if i not in pivots:
                pivots[i] = r
                break
            s = pivots[i]
            r = [s[i] * x - r[i] * y for x, y in zip(r, s)]
            m = gcd(*r)
            if m > 1:
                r = [x // m for x in r]
    return len(pivots)

Y, X = profiles(7, 5), profiles(5, 7)
terms, dual = extract('coeffs'), extract('dual')
assert len(X) == len(Y) == 43 and [tuple(z) for _, z in dual] == X
assert len(terms) == 44 and max(sum(js) for _, js in terms) == 9
def score(z):
    return sum(c * value(z, js) for c, js in terms)
assert all(score(z) == 0 for z in Y)
lower = [js for d in range(9) for js in words(d)]
assert len(lower) == 67
assert all(sum(w * value(z, js) for w, z in dual) == 0 for js in lower)
A, B = (4, 2, 1, 1, 1), (3, 2, 2, 1, 1)
assert [(c, tuple(js)) for c, js in terms if sum(js) == 9] == [(-8 * 4536, A), (25 * 4536, B)]
full = sum(w * score(z) for w, z in dual)
short = sum(w * (25 * value(z, B) - 8 * value(z, A)) for w, z in dual)
assert full == 1128701952000 == 4536 * short
print(f'{len(Y)} Y profiles, {len(X)} X profiles, {len(terms)} terms, {len(lower)} lower words')
print(f'Full pairing = {full}, short pairing = {short}')
# Supplement to the Lean proof. Compute the two different projective ratios.
for name, profiles_, num, den in [('Y', Y, 25, 8), ('X', X, 35, 12)]:
    W = [[value(z, js) for z in profiles_] for js in lower]
    a, b = [[value(z, js) for z in profiles_] for js in (A, B)]
    assert rank(W) == 42 and rank(W + [b]) == 43
    assert rank(W + [[den * x - num * y for x, y in zip(a, b)]]) == 42
    print(f'{name}: lower rank 42, rank with B 43, A = ({num}/{den}) B modulo lower degree')
