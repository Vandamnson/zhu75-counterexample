"""Independent integer row elimination for Zhu's two-term test. Python 3.9+."""
from itertools import combinations_with_replacement
from math import gcd, prod

# Index a factor P_{d+1} by its edge degree d.
lower = [w for n in range(9)
         for w in combinations_with_replacement(range(1, 9), n) if sum(w) <= 8]
assert len(lower) == 67

def eliminate(rows, width):
    # Each pivot operation is invertible over Q, and keeps all entries integral.
    a = [list(r) for r in rows]
    h = 0
    for j in range(width):
        k = next((i for i in range(h, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[k], a[h] = a[h], a[k]
        p = a[h]
        for i, r in enumerate(a):
            if i == h or not r[j]:
                continue
            v = [p[j]*x - r[j]*y for x, y in zip(r, p)]
            scale = gcd(*v) or 1
            a[i] = [x//scale for x in v]
        h += 1
    assert not any(any(r) for r in a[h:])
    return a[:h]

for side, blocks, size in [('Y', 7, 5), ('X', 5, 7)]:
    profiles = [z for z in combinations_with_replacement(range(size+1), blocks)
                if sum(z) == 14]
    assert len(profiles) == 43
    values = [{d: sum(t*(t-1)**d for t in z) for d in range(1, 9)}
              for z in profiles]
    rows = [[prod(v[d] for d in w) for v in values] for w in lower]
    B = [v[3]*v[2]**2*v[1]**2 for v in values]
    A = [v[4]*v[2]*v[1]**3 for v in values]
    H = [25*b - 8*a for b, a in zip(B, A)]
    ranks = [len(eliminate(rows+extra, len(profiles))) for extra in ([], [H], [B])]
    print(side, 'ranks lower, +H, +B:', ranks)
    assert ranks == [42, 42 if side == 'Y' else 43, 43]
    # Append the identity to the profile-by-word matrix to track the left kernel.
    augmented = [list(r)+[int(i == j) for j in range(len(profiles))]
                 for i, r in enumerate(zip(*rows))]
    # All rows are independent after appending the identity. Column order forces
    # the final pivot into the identity block.
    final = eliminate(augmented, len(rows)+len(profiles))[-1]
    L = final[len(rows):]
    def apply(row):
        return sum(x*y for x,y in zip(L,row))
    assert any(L) and all(apply(r) == 0 for r in rows)
    print('primitive kernel in lexicographic profile order:', L)
    print('L(B), L(A), L(H):', apply(B), apply(A), apply(H))
    assert apply(B) and (apply(H) == 0) == (side == 'Y')
