"""Exact tests for complex phases using comparison with moduli. No external packages."""
from fractions import Fraction
from itertools import combinations_with_replacement, product


def positive(B):
    """Fraction-free elimination. All leading principal minors must be positive."""
    d = 1
    for k, row in enumerate(B):
        p = row[k]
        assert p > 0
        for i in range(k+1, len(B)):
            v = B[i][k]
            for j in range(k+1, len(B)):
                B[i][j], rem = divmod(B[i][j]*p-v*row[j], d)
                assert rem == 0
        d = p


def check_matrix(q, n_old, rows, free, K):
    # rows[i] lists multiplicities on old columns. The remaining entries in a
    # length-q old row are edges to singleton columns. Each common row is a unit.
    # Form K E_0 - ||x||^2 on the free rows, with x_i=sqrt(n_i)*f_i.
    # E_theta(f) >= E_0(abs(f)) by the triangle inequality in each column.
    sub = []
    for i in free:
        n = q if i<n_old else 1
        v = rows[i]
        sub.append((v, (K-1)*n-K*(n-sum(v))))
    B = [[(diag if i==j else 0) - (K//q)*sum(x*y for x,y in zip(v,w))
          for j,(w,_) in enumerate(sub)] for i,(v,diag) in enumerate(sub)]
    assert K%q==0
    positive(B)


def maximum_matching(vertices, adj):
    if not vertices:
        return []
    x = min(vertices)
    residual = vertices-{x}
    best = maximum_matching(residual, adj)
    for y in adj[x]&residual:
        candidate = [(x,y)]+maximum_matching(residual-{y},adj)
        if len(candidate)>len(best):
            best = candidate
    return best


def matching_test(q, D):
    R = len(D)
    C = len(D[0])
    cols = tuple(zip(*D))
    r = list(map(sum,cols))
    t = [q-j for j in r]
    z = [q+sum(Fraction(u*d,v) for u,d,v in zip(t,row,r)) for row in D]
    N = R*q+sum(t)
    old = set(range(R))
    adj = [{j for j in old-{i} if any(x*y for x,y in zip(row,D[j]))}
           for i,row in enumerate(D)]
    reached = {0}
    for _ in range(R-1):
        reached.update(set().union(*(adj[i] for i in reached)))
    if reached!=old or N<2*q:
        return False
    assert sum(z)==N
    heavy = {i for i in old if z[i]>=2*q}
    matching = maximum_matching(old-heavy, adj)
    unmatched = old-heavy-{v for e in matching for v in e}
    pinned = set(heavy)
    partner = {}
    for x,y in matching:
        if adj[y]&unmatched:
            x,y=y,x
        assert adj[y]&unmatched <= adj[x]&unmatched
        pinned.add(x)
        partner[y] = x
    assert 2*q*len(pinned)<=N
    counts = {}
    for i in old-pinned:
        k = partner[i] if i in partner else min(adj[i]&pinned)
        j = next(j for j in range(C) if D[i][j]*D[k][j])
        counts[k,j] = counts.get((k,j),0)+1
        assert counts[k,j]<=2
    rows = list(D)
    for j,c in enumerate(t):
        rows.extend([tuple(int(j==k) for k in range(C))]*c)
    check_matrix(q, R, rows, sorted(set(range(len(rows)))-pinned), 25*q)
    return True


def test_range(q, bound):
    count = 0
    for C in range(1,bound+1):
        choices = [row for row in product(range(q+1),repeat=C) if 1<=sum(row)<=q]
        for R in range(1,bound+1):
            # At least one labeling of every shape has sorted rows and columns.
            for D in combinations_with_replacement(choices, R):
                cols = list(zip(*D))
                if cols!=sorted(cols) or any(sum(col)>q or not any(col) for col in cols):
                    continue
                count += matching_test(q,D)
    print("q =",q,"max old rows/columns",bound,"large matrices checked",count)
    return count


def paths():
    count = 0
    for n in range(2, 37):
        for ends in [None,(1,1),(1,2),(2,1),(2,2)]:
            mass = [2]*n
            if ends:
                mass[0], mass[-1] = ends
            if sum(mass)<4:
                continue
            groups, current = [], []
            for i,w in enumerate(mass):
                current.append(i)
                if sum(mass[j] for j in current)>=4:
                    groups.append(current)
                    current = []
            groups[-1].extend(current)
            assert all(len(g)<=5 and 4<=sum(mass[j] for j in g)<=8 for g in groups)
            pins = {g[len(g)//2] for g in groups}
            assert len(pins)*4<=sum(mass)
            edges = [(i,i+1) for i in range(n-1)]
            if not ends:
                edges.append((n-1,0))
            rows = [[int(i in e) for e in edges] for i in range(n)]
            free = sorted(set(range(n))-pins)
            B = [[(11*mass[i]-12*(mass[i]-sum(rows[i])) if i==j else 0)
                  -6*sum(x*y for x,y in zip(rows[i],rows[j])) for j in free] for i in free]
            positive(B)
            count += 1
    print("Effective path/cycle matrices checked",count)


if __name__=='__main__':
    paths()
    total = sum(test_range(q,4 if q<=3 else 3 if q<=6 else 2) for q in range(2,13))
    print("Matching matrices checked",total)
