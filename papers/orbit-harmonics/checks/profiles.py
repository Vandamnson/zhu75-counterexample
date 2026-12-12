"""Exact graded and simultaneous images for the rectangles (4,3) and (5,3).

The only dependencies are Python 3.9+ standard libraries. All elimination is
by invertible row operations over Q, with integral primitive rows.
"""
from itertools import combinations_with_replacement, permutations
from math import gcd, prod


class Span:
    def __init__(self):
        self.basis = {}

    def add(self, row):
        while any(row):
            col = next(i for i, x in enumerate(row) if x)
            if col not in self.basis:
                self.basis[col] = row
                return 1
            v = self.basis[col]
            a, b = v[col], row[col]
            g = gcd(a, b)
            row = [(a // g) * x - (b // g) * y for x, y in zip(row, v)]
            g = gcd(*row) or 1
            row = [x // g for x in row]
        return 0


def profiles(sites, capacity, u, v):
    options = [(i, j) for i in range(min(u, capacity)+1)
               for j in range(min(v, capacity-i)+1)]
    return [p for p in combinations_with_replacement(options, sites)
            if tuple(map(sum, zip(*p))) == (u, v)]


def products(u, v, cost, lo=(0, 0)):
    if not cost:
        yield ()
        return
    for i in range(min(u, cost+1)+1):
        for j in range(min(v, cost+1-i)+1):
            if i+j >= 2 and (i,j) >= lo:
                for rest in products(u-i, v-j, cost-i-j+1, (i,j)):
                    yield ((i,j),) + rest


def ranks(a, u, v):
    y, x = profiles(a, 3, u, v), profiles(3, a, u, v)
    points = y+x
    ny, nx = len(y), len(x)
    left, right = Span(), Span()
    rows, values = [], {}
    for degree in range(max(1, u+v)):
        joined = Span()
        for row in left.basis.values():
            joined.add(row+[0]*nx)
        for row in right.basis.values():
            joined.add([0]*ny+row)
        count = ly = rx = joint = 0
        for monomial in products(u,v,degree):
            count += 1
            for i,j in monomial:
                if (i,j) not in values:
                    values[i,j] = [sum(s**i * t**j for s,t in p) for p in points]
            row = [prod(values[alpha][h] for alpha in monomial)
                   for h in range(ny+nx)]
            joint += joined.add(row)
            ly += left.add(row[:ny])
            rx += right.add(row[ny:])
        rows.append((count, ly, rx, joint))
        if len(left.basis) == ny and len(right.basis) == nx:
            return rows
    raise ArithmeticError("Filtration did not exhaust the function spaces")


def sign(sigma):
    return (-1)**sum(i>j for h,i in enumerate(sigma) for j in sigma[h+1:])


def table(a):
    n = 3*a
    weights = {}
    for u in range(n//2+1):
        for v in range(min(u, n-2*u)+1):
            weights[n-u-v,u,v] = ranks(a,u,v)
    print(f"Rectangles ({a},3) / colors ({a},{a},{a})")
    print("degree  products  Y  X  simultaneous")
    for d, row in enumerate(weights[a,a,a]):
        print(d, *row)
    print("Three-row constituents (trailing zeroes permitted)")
    print("degree  shape  Y  X  simultaneous  obstruction")
    max_len = max(map(len,weights.values()))
    if a == 5:
        print("Jacobi-Trudi contributions (unsigned ranks)")
        for d, shape in [(4, (8,5,2)), (5, (6,6,3))]:
            for sigma in permutations(range(3)):
                mu = tuple(sorted((shape[i]+sigma[i]-i for i in range(3)),
                                  reverse=True))
                r = weights[mu][d][1:] if d < len(weights[mu]) else (0,0,0)
                print(d, shape, sign(sigma), mu, r)
        print("Multiplicities")
    out = {}
    for d in range(max_len):
        for shape in sorted(weights,reverse=True):
            ans = [0,0,0]
            # Multiply the weight character by the three-variable alternant.
            for sigma in permutations(range(3)):
                mu = tuple(sorted((shape[i]+sigma[i]-i for i in range(3)),
                                  reverse=True))
                if min(mu) < 0 or d >= len(weights[mu]):
                    continue
                for j,m in enumerate(weights[mu][d][1:]):
                    ans[j] += sign(sigma)*m
            y,x,joint = ans
            assert 0 <= y and 0 <= x and max(y,x) <= joint <= y+x
            if joint:
                print(d, shape, y, x, joint, joint-y)
                out[d,shape] = (y,x,joint)
    assert all(x <= y for y,x,j in out.values())
    difference = {k:row for k,row in out.items() if row[2] != row[0]}
    print("Nonzero obstructions:",difference)
    return difference


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O to enable verification.")
    case4 = table(4)
    case5 = table(5)
    assert case4 == {}
    assert case5 == {(4,(8,5,2)):(1,1,2), (5,(6,6,3)):(1,1,2)}
