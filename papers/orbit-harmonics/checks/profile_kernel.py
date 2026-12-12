"""Three-row multiplicities by highest vectors and profiles. Standard Python."""
from collections import Counter, defaultdict
from functools import cache
from math import prod, factorial as fac, gcd
import itertools

@cache
def parts(u,v,r,c,p=(0,1),d=1):
    if min(u,v)<0:return ()
    if not (u or v): return ((),)
    if u+v>r*c:return ()
    return tuple(((i,j),)+t for i in range(min(u,c)+1)
                  for j in range(min(v,c-i)+1) if i+j>=d and (i,j)>=p
                  for t in parts(u-i,v-j,r-1,c,(i,j),d))

def denom(q):
    return prod(fac(i)*fac(j) for i,j in q)*prod(fac(k) for k in Counter(q).values())

@cache
def refines(p,a):
    """Number of singleton-free refinements of each type, for one fixed p."""
    if not p:return {():1}
    i,j=p[0]
    out=Counter()
    for q in parts(i,j,(i+j)//2,a,d=2):
        w=fac(i)*fac(j)//denom(q)
        for t,k in refines(p[1:],a).items():
            out[tuple(sorted(q+t))]+=w*k
    return out

def constraints(P):
    rows=defaultdict(Counter)
    for k,p in enumerate(P):
        for t,(i,j) in enumerate(p):
            for h,(n,b,c) in enumerate(((i,i-1,j),(j,i,j-1),(j,i+1,j-1))):
                if n:
                    result=((b,c),) if b+c else ()
                    rows[h,tuple(sorted(p[:t]+p[t+1:]+result))][k]+=n
    return rows.values()

def reduced(row):
    d=gcd(*row.values())
    if d>1:return {i:v//d for i,v in row.items()}
    return row

def pivot(row,base):
    row=dict(row)
    while row:
        t=min(row)
        if t not in base:
            base[t]=reduced(row)
            return True
        piv=base[t]
        a,b=piv[t],row[t]; g=gcd(a,b);a//=g;b//=g
        if a!=1:row={j:v*a for j,v in row.items()}
        for j,v in piv.items():
            f=row.get(j,0)-v*b
            if f:row[j]=f
            else:row.pop(j)
        if len(row)>5 and row[next(iter(row))].bit_length()>256:row=reduced(row)
    return False

def kernel(P):
    # Integer echelon form and fraction-free back substitution.
    E={}
    for row in sorted(constraints(P),key=len):pivot(row,E)
    free=[j for j in range(len(P)) if j not in E]
    sols=[]
    for i in free:
        sol={i:1}
        for t in sorted(E,reverse=True):
            w=-sum(v*sol.get(j,0) for j,v in E[t].items())
            if w:
                d=E[t][t];g=gcd(w,d)
                if d!=g:sol={j:v*(d//g) for j,v in sol.items()}
                sol[t]=w//g
        sols.append(sol)
    return sols

def moments(P,A,a):
    M=defaultdict(Counter)
    for k,sol in enumerate(A):
        for i,v in sol.items():
            for q,n in refines(P[i],a).items():
                M[q][k]+=v*n
    return M

def grade(M,m):
    E={}
    return Counter(m-len(q) for q,row in sorted(M.items(),key=lambda kv:-len(kv[0]))
                   if pivot({j:k for j,k in row.items() if k},E))
