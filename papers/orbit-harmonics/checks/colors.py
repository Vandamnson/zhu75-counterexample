"""A second exact rank test retaining all three colors, for b = 3, a = 4,5.

Every factor is a power sum indexed by a vector in N^3. The paired matrix
keeps separate spaces of lower costs on the two sides.
"""
from fractions import Fraction
from itertools import product
from math import prod


def orbits(a, sites, size):
    choices = sorted(c for c in product(range(size+1),repeat=3) if sum(c)==size)

    def fill(left, need, start):
        if not left:
            if not any(need):
                yield ()
            return
        for pos in range(start,len(choices)):
            c = choices[pos]
            rest = tuple(x-y for x,y in zip(need,c))
            if min(rest) < 0 or max(rest) > (left-1)*size:
                continue
            for tail in fill(left-1,rest,pos):
                yield (c,)+tail

    return list(fill(sites,(a,a,a),0))


def monomials(a, d):
    choices = sorted(c for c in product(range(min(a,d+1)+1),repeat=3)
                     if 2 <= sum(c) <= d+1)

    def fill(cost, left, start):
        if not cost:
            yield ()
            return
        for j in range(start,len(choices)):
            c = choices[j]
            rest = tuple(x-y for x,y in zip(left,c))
            if min(rest) < 0 or sum(c)-1 > cost:
                continue
            for tail in fill(cost-sum(c)+1,rest,j):
                yield (c,)+tail
    return fill(d,(a,a,a),0)


class Span:
    def __init__(self):
        self.rows = {}

    def add(self, row):
        for i in range(len(row)):
            v = row[i]
            if not v:
                continue
            if i not in self.rows:
                self.rows[i] = [Fraction(x,v) for x in row]
                return 1
            row = [x-v*y for x,y in zip(row,self.rows[i])]
        return 0


def check(a):
    yy,xx = orbits(a,a,3),orbits(a,3,a)
    print('a, b =',a,3,'profile counts',len(yy),len(xx))
    Y,X = Span(),Span()
    vals = {}

    def vector(c):
        if c not in vals:
            vals[c] = [sum(prod(x**i for x,i in zip(block,c)) for block in z)
                       for z in yy+xx]
        return vals[c]

    print('degree products Y X paired')
    for d in range(6):
        both = Span()
        for v in Y.rows.values():
            both.add(v+[0]*len(xx))
        for v in X.rows.values():
            both.add([0]*len(yy)+v)
        n = dy = dx = joint = 0
        for mon in monomials(a,d):
            n += 1
            row = ([prod(r) for r in zip(*(vector(c) for c in mon))]
                   if mon else [1]*(len(yy)+len(xx)))
            joint += both.add(row)
            dy += Y.add(row[:len(yy)])
            dx += X.add(row[len(yy):])
        print(d,n,dy,dx,joint,flush=True)
        assert (joint > dy) == (a == 5 and d in (4,5))
    if a in (4,5):
        assert len(Y.rows) == len(yy) and len(X.rows) == len(xx)


if __name__ == '__main__':
    check(4)
    check(5)
