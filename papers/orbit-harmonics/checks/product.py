"""Test multiplication in the obstruction ideal, on the full (5,5,5) profiles.

Uses all three colors and integer elimination.  The witness has just three
terms. Its product by the degree-one class P_02 reaches degree five.
"""
from colors import orbits, monomials
from profiles import Span
from math import prod


def value(alpha, z):
    return sum(prod(t**j for t,j in zip(block,alpha)) for block in z)


def run(sites, cap):
    pts = orbits(5,sites,cap)
    zvals = {}

    def ps(alpha):
        if alpha not in zvals:
            zvals[alpha] = [value(alpha,z) for z in pts]
        return zvals[alpha]

    var = [ps(alpha) for alpha in ((0,2,0),(2,0,0),(3,0,0),(1,2,0))]
    g = [4*q*u*v + 3*w*u**2 - 4*w*v for q,u,v,w in zip(*var)]
    tests = {4:g, 5:[q*t for q,t in zip(var[0],g)]}
    lower = Span()
    for d in range(5):
        for m in monomials(5,d):
            lower.add([prod(ps(a)[i] for a in m) for i in range(len(pts))])
        if d+1 in tests:
            s = Span()
            s.basis = dict(lower.basis)
            inc = s.add(tests[d+1])
            print(sites,cap,d+1,len(pts),len(lower.basis),len(s.basis))
            assert inc == (sites == 3)


if __name__ == '__main__':
    print("sites capacity degree profiles rank_below rank_adjoined")
    run(5,3)
    run(3,5)
