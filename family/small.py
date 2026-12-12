"""Exact paired filtration check for Zhu's (4,3), using only the standard library."""
from itertools import combinations_with_replacement
from math import gcd, prod


def profiles(sites, capacity):
    possibilities = [(x, y) for x in range(capacity+1) for y in range(capacity+1-x)]
    return [z for z in combinations_with_replacement(possibilities, sites)
            if tuple(map(sum, zip(*z))) == (4, 4)]


def products(x=4, y=4, least=(0, 0)):
    yield ()
    for i in range(x+1):
        for j in range(y+1):
            if i+j >= 2 and (i, j) >= least:
                for rest in products(x-i, y-j, (i, j)):
                    yield ((i, j),) + rest


def evaluate(mon, z):
    return prod(sum(x**i * y**j for x,y in z) for i,j in mon)


def rank(matrix):
    pivots = {}
    for v in matrix:
        while any(v):
            j = next(i for i, a in enumerate(v) if a)
            if j not in pivots:
                pivots[j] = v
                break
            w = pivots[j]
            g = gcd(w[j], v[j])
            v = [x*(w[j]//g)-y*(v[j]//g) for x,y in zip(v,w)]
            g = gcd(*v) or 1
            v = [a//g for a in v]
    return len(pivots)


def check():
    Y, X = profiles(4,3), profiles(3,4)
    print('Numbers of profiles Y, X:', len(Y), len(X))
    y, x = [], []
    print('d   products   dim Y_d   dim X_d   dim paired image')
    for d in range(8):
        mons = [m for m in products() if sum(i+j-1 for i,j in m)==d]
        vy = [[evaluate(m,z) for z in Y] for m in mons]
        vx = [[evaluate(m,z) for z in X] for m in mons]
        low = [v+[0]*len(X) for v in y] + [[0]*len(Y)+v for v in x]
        paired = rank(low+[a+b for a,b in zip(vy,vx)]) - rank(low)
        dy, dx = rank(y+vy)-rank(y), rank(x+vx)-rank(x)
        print(f'{d}   {len(mons):8d}   {dy:7d}   {dx:7d}   {paired:16d}')
        assert paired == dy
        y += vy
        x += vx
    assert rank(y) == len(Y) and rank(x) == len(X)


if __name__ == '__main__':
    check()
