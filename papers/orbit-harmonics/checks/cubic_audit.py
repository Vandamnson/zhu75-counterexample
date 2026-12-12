"""Check the complete cubic grading by exact elimination, independently of the determinant table."""
from collections import Counter
from profile_kernel import parts,kernel,moments,grade,refines

def expected(a,u,v):
    l=max(0,(u-a-v%2+1)//2)
    n=u-v-6*l-3*(v%2)
    return Counter((u+v+j+v%2)//2 for j in range(n//3+1) if (n-3*j)%2==0)
for a in range(3,13):
    total,nonempty,copies,losses=0,0,0,[]
    for v in range(a+1):
        for u in range(v,(3*a-v)//2+1):
            total+=1
            P=parts(u,v,3,a)
            X=grade(moments(P,kernel(P),3),u+v)
            assert X==expected(a,u,v),(a,u,v,X,expected(a,u,v))
            if not X:continue
            nonempty+=1
            copies+=sum(X.values())
            Q=parts(u,v,a,3)
            Y=grade(moments(Q,kernel(Q),3),u+v)
            for k,d in sorted((X-Y).items()):
                losses.append(((3*a-u-v,u,v),k,d))
        parts.cache_clear()
        refines.cache_clear()
    l=a//4
    assert losses==([((6*l+2,6*l+2,2),3*l+2,1)] if a%4==2 else [])
    print('a',a,'all shapes',total,'nonempty X',nonempty,'copies X',copies,'graded losses',losses,flush=True)
