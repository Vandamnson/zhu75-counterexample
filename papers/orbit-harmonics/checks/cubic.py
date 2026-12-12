"""Finite bracket evaluations and the degree-six multiplicity. Python standard library."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import prod

# A word ij is x_j-x_i, and ijk is det[1,x,y] on the three sites.
# Each record gives the number of sites, words, and coefficients by triple count.
cases=[
    (2,'01 01',{0:-28}),
    (3,'01 01 02',{1:36}),
    (4,'01 02 02 13 13 23',{0:21952,2:-2592}),
    (3,'012 01 02 12',{1:720}),
    (3,'012 012',{0:162}),
    (4,'012 012 03 13',{0:-1512,2:-504}),
    (5,'012 012 03 34 34',{1:-5832}),
    (5,'012 012 034 13 24 34',{1:64800,3:8640}),
    (4,'012 013 023 123',{0:17496,2:23328}),
    (6,'012 012 034 135 245 345',{0:-944784,2:3149280,4:209952}),
]
def sign(p):
    return (-1)**sum(i>j for h,i in enumerate(p) for j in p[h+1:])

def check(a,words,expected):
    words=words.split()
    assert max(Counter(''.join(words)).values())<=3
    result=Counter()
    values={(0,0):1,(2,0):-14,(1,1):1,(0,2):-2,(3,0):-36,(2,1):-6,(1,2):6,(0,3):0}
    for choices in product(*(permutations(range(len(w))) for w in words)):
        profile=[[0,0] for _ in range(a)]
        for w,p in zip(words,choices):
            for j in range(1,len(p)):
                profile[int(w[p[j]])][j-1]+=1
        coeff=prod(sign(p) for p in choices)*prod(values.get(tuple(h),0) for h in profile)
        if coeff:
            result[sum(sum(h)==3 for h in profile)]+=coeff
    assert dict(result)==expected
    print((a,len(words),sum(len(w)==3 for w in words)),expected)

@lru_cache(None)
def dimension(profile,sites,cap,low=(0,0,0)):
    if not sites:
        return int(not any(profile))
    if min(profile)<0:
        return 0
    total=0
    for i in range(cap+1):
        for j in range(cap-i+1):
            site=(i,j,cap-i-j)
            if site>=low:
                total+=dimension(tuple(u-v for u,v in zip(profile,site)),sites-1,cap,site)
    return total

for data in cases:
    check(*data)
for sites,cap in [(6,3),(3,6)]:
    m=sum(sign(p)*dimension(tuple(6+p[i]-i for i in range(3)),sites,cap)
          for p in permutations(range(3)))
    assert m==1
    print('multiplicity (6,6,6)',sites,cap,m)
