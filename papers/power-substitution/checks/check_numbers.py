"""Exact, standalone checks of the power map notes. Run python3 -B check_numbers.py."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement as multisets, product
from math import comb, factorial


def log_interval(v, n=48):
    """Enclose log(v) by the first n atanh terms with a geometric tail."""
    v = F(v)
    if v < 1:
        lo, hi = log_interval(1/v, n)
        return -hi, -lo
    t = (v - 1)/(v + 1)
    lo = sum(2*t**(2*k+1)/(2*k+1) for k in range(n))
    return lo, lo + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


def decimal(x):
    return format(float(x), '.12g')  # only for display


def analytic_constants():
    # All assertions use exact integer/rational arithmetic.
    e_lo = sum(F(1, factorial(k)) for k in range(11))
    e_hi = e_lo + F(1, factorial(11))*F(12, 11)
    l2, u2 = log_interval(2)
    l3, u3 = log_interval(3)
    # Power-map §4 stars
    assert F(27, 32)**5*F(3, 2)**2 < 1
    star_log_upper = F(17, 5)*u3 - F(27, 5)*l2
    assert star_log_upper < -F(7, 1000)
    star_3 = F(1024, 19683)*F(49, 10)*F(39, 10)
    star_4 = e_hi*F(5, 4)*F(81, 128)**3
    assert star_3 < 1 and star_4 < 1 and F(6, 5)*F(81, 128) < 1
    eight = F(9**9, 4*8**8)*(2/e_lo)**7
    assert eight < F(674, 1000)
    print("Star bounds    log q=2", decimal(star_log_upper), "q=3", decimal(star_3),
          "q>=4", decimal(star_4), "merged 8", decimal(eight))
    # Power-map §5 small components
    for q in [2, 3, 4]:
        base = F(q*(q+2)**(q+2)*(q-1)**(q-1), (q+1)**(2*q+2))
        assert base < 1
        print("Small q =", q, "base", base, decimal(base))
    # Effective at A=2^21 using only upper bounds on the positive terms
    A, lo, hi = 2**21, 21*l2, 21*u2
    assert F(256)/l2 + 1/lo <= 371
    large_log = u2+F(13, 2)*hi - F(A, 240)
    star_log = 2*u2+73*hi - F(7*A, 1000)
    small_log = log_interval(F(21,40))[1] + (
        u2 + hi/2 + 3*371*hi + 7*371*hi*(u3+hi))/A
    assert large_log < 0 and star_log < 0 and small_log < -F(32,100)
    low_exponent = F(8, 100)*256/u2-F(1, 21)
    assert low_exponent > 28 and F(128)-F(1, 21)>28 and 28*F(2,9)>6
    assert 3*371*hi < A and lo > 2
    print("Effective     log margins large", decimal(large_log), "stars", decimal(star_log))
    print("Effective     small log per a", decimal(small_log), "low exponent", decimal(low_exponent))
    # Strict at a=12, b=24. Square the upper bound to avoid square roots.
    x = 24*F(7,3)**12 / comb(24,12)
    assert (4*e_hi**2/2**12)**2 * 12**3 < F(31,100)**2
    assert x*x+x < 1
    print("Strict        x(12)", x, decimal(x))
    # Also verify the auxiliary numerical endpoint estimates of discovery-04/Estimates.
    A, l6, u6, lo, hi = 8192, l2+l3, u2+u3, 13*l2, 13*u2
    K = F(A,2)-3-(u6+3*hi)/l2
    short = -F(49,100)*l2+(1+u2)/8+(u6+2*hi)/A
    long = -F(49,100)*(lo-3*u2)+(1+u2+u6+2*hi)/8
    assert K >= F(49,100)*A and short < -F(12,100) and long < -F(69,100)
    assert 4*l2-2-F(4,8)*u2-F(17,128)-F(1,4)>F(2,50)
    assert 2*(l3-u2)>F(4,5) and 3*u2+u3<4
    assert 3*(F(4,5)-F(1,6)-F(1,50))>1+F(17,128)+F(1,4)
    assert F(7,2)*(u6+hi)<=F(A,200) and 2*hi<F(9*A,100) and 2*u2+hi<F(A,100)
    print("Auxiliary     K/a", decimal(K/A), "s=1", decimal(short), "s=a/8", decimal(long))


@cache
def det(cols):
    if not cols:
        return 1
    return sum((-1)**i * v * det(tuple(col[:i]+col[i+1:] for col in cols[1:]))
               for i, v in enumerate(cols[0]) if v)


def determinant_test(h, altered):
    basis = tuple(tuple(int(i == j) for i in range(h)) for j in range(h))
    extra = tuple(tuple(int(i<3 and i!=j) for i in range(h)) for j in range(3))
    cols = basis + (extra if altered else basis[:3]) + basis[3:]
    idx = frozenset(range(2*h))
    def minor(S):
        return det(tuple(cols[i] for i in sorted(S)))
    U = {}
    for S in map(frozenset, combinations(idx, h)):
        U[S] = (minor(S)*minor(idx-S))**2
    P = sum(v**2 for v in U.values())
    Q = sum(v*U[S-{i}|{j}] for S,v in U.items() if v for i in S for j in idx-S)
    return P,Q


def strict_checks():
    for h in (3, 4, 6, 7):
        observed = [determinant_test(h, j) for j in (0,1)]
        assert observed == [(2**(h-3)*P, 2**(h-3)*(Q+(h-3)*P)) for P,Q in [(8,24),(44,156)]]
        (p,q),(u,v) = observed
        assert p*v-q*u == 192*4**(h-3)
        print("Strict        h", h, observed)
    trials = 0
    for a in range(12, 51, 2):
        for b in range(2*a, 4*a+1, 2):
            if b>2*a and b<a+16:
                continue
            D = (b-16)//2
            blocks = [[] for _ in range(D)]
            pos = 0
            for i in range(b):
                for _ in range(a//2-4*(i<2*a)):
                    blocks[pos%D].append(i)
                    pos += 1
            assert all(len(block)==len(set(block))==a for block in blocks)
            assert 12+2*D==b-4
            trials += 1
    print("Strict        round-robin tests", trials)


def binary_check():
    # Enumerate placements of the second letter in each 7-letter input row.
    # Entries count labeled placements per sorted tuple of 7 output exponents.
    inputs = [t for t in multisets(range(8), 3) if sum(t) == 7]
    outputs = [t for t in multisets(range(4), 7) if sum(t) == 7]
    matrix = [[0]*len(inputs) for _ in outputs]
    def placements(i):
        return [(sum(x<3 for x in seq),sum(3<=x<6 for x in seq),int(6 in seq))
                for seq in combinations(range(7), i)]
    for j, triple in enumerate(inputs):
        for rows in product(*(placements(i) for i in triple)):
            label = [n for row in rows for n in row[:2]] + [sum(row[2] for row in rows)]
            matrix[outputs.index(tuple(sorted(label)))][j] += 1
    assert len(inputs)==len(outputs)==8
    witness = [-1715,245,-35,7,-20,10,-4,0]
    assert all(sum(x*y for x,y in zip(row,witness))==0 for row in matrix)
    echelon = [list(map(F,row)) for row in matrix]
    rank = 0
    for col in range(len(inputs)):
        i = next((i for i in range(rank,len(echelon)) if echelon[i][col]),None)
        if i is None:
            continue
        echelon[i],echelon[rank] = echelon[rank],echelon[i]
        row = echelon[rank]
        for k in range(rank+1,len(echelon)):
            scale = echelon[k][col]/row[col]
            echelon[k] = [x-scale*y for x,y in zip(echelon[k],row)]
        rank += 1
    assert rank == 7
    print("Binary (3,7)  weight 7 exact rank",rank,"of",len(inputs),"kernel witness",witness)


if __name__=="__main__":
    analytic_constants()
    strict_checks()
    binary_check()
