"""Check the two infinite constructions by counting the retained terms directly.

Python 3.9+ with no external dependencies.  This does not use the cycle formula,
the evaluation by omitted terms, or any data from a Lean certificate.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, factorial as fac, prod


@lru_cache(None)
def cycles(b, charges):
    """Permutations of the labeled units with charge b on every cycle.

    Fix one unit in the first cycle, enumerate the multiset of companions,
    choose the actual labeled companions, then order them around the cycle.
    """
    if not charges:
        return 1
    if charges[-1] > b:
        return 0
    need = b - charges[-1]
    counts = Counter(charges[:-1])
    candidates = [x for x in counts if x <= need]
    ans = 0
    for mult in product(*(range(min(counts[x], need//x)+1) for x in candidates)):
        if sum(x*j for x,j in zip(candidates,mult)) != need:
            continue
        used = Counter(dict(zip(candidates,mult)))
        ways = prod(comb(counts[x],j) for x,j in used.items())
        rest = tuple(sorted((counts-used).elements()))
        ans += ways*fac(sum(mult))*cycles(b,rest)
    return ans


def direct(b, h, singles, groups):
    """Pair an unalternated indicator with the entire Fourier weight.

    Here groups partitions the ordered list of first endpoints into chunks.
    Keep the common sign of the Mobius coefficients separate.
    """
    total = 0
    for bits in product((0,1),repeat=len(h)):
        u = [1+bit*j for bit,j in zip(bits,h)]
        v = [1+(1-bit)*j for bit,j in zip(bits,h)]
        charges = [1]*singles+v
        for width in groups:
            charges.append(sum(u[:width]))
            u = u[width:]
        assert not u
        total += (-1)**sum(bits)*cycles(b,tuple(sorted(charges)))
    return total


def residues(b,k,s):
    a = (k-1)*b+s
    t = b+1-s
    p = k*b+1-2*t
    h = [1]*(t-1)+[s-1]
    r,q = t-1,s-1
    f = lambda j: fac(r)*comb((k-1)*b+j,r)
    bracket = sum((-1)**j*comb(r,j)*f(j) for j in range(min(r,q)+1))-f(q)
    num = (-1)**(a-k)*b*b*fac(p)*bracket
    exact = (-1)**(a-k)*b**(k+1)*direct(b,h,p,[t])
    assert exact and exact*fac(k-1) == num, (a,b,exact,num)
    return exact


def balanced(b, groups):
    """Coefficient of a fixed balanced cut separating every pair.

    For this cut name the first side of every pair u.  Enumerate all terms
    in the alternation on the marked labels.  Normalize by (-1)^#units.
    """
    total = 0
    for bits in product((0,1),repeat=b-1):
        shift, units = 0, [b,b]
        for width in groups:
            chunk = bits[shift:shift+width]
            if len(set(chunk)) != 1:
                break
            units[chunk[0]] -= width-1
            shift += width
        else:
            total += (-1)**sum(bits)*prod(fac(j-1) for j in units)
    return total


def adjacent(b):
    t = b-1
    h = [1]*(t-1)+[2]
    terms = [(1,[t])] if t%2 else [(t,[2,t-2]),(-(2*t+6),[t])]
    assert sum(c*balanced(b,g) for c,g in terms) == 0
    # The normalized Mobius sign with three retained blocks is (-1)^3.
    exact = -2**t*b**3*sum(c*direct(b,h,2,g) for c,g in terms)
    if t%2:
        diff = fac(t-1)*(t*(t+1)-2)
    else:
        diff = -fac(t-2)*(t+1)*(t*(t+4)*(t-1)-12)
    assert exact and exact == 2**t*b*b*(t-1)*diff, (b,exact,diff)
    return exact


if __name__ == '__main__':
    n = 0
    print('Residues: a, b, degree, unalternated pairing')
    for b in range(3,13):
        for k in range(2,7):
            for s in range(2,b):
                value = residues(b,k,s)
                n += 1
                if b <= 5 and k <= 3:
                    print((k-1)*b+s,b,k*(b-1),value)
    print(f'Passed all {n} cases with 3 <= b <= 12, 2 <= k <= 6, 2 <= s < b.')
    print('Adjacent: a, b, degree, alternated pairing')
    for b in range(4,18):
        print(b+1,b,2*b-3,adjacent(b))
    print('Passed all 14 adjacent tests including balanced-cut cancellation.')
