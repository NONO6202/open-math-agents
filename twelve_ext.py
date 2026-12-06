from itertools import combinations,permutations,product

from collections import Counter
seen=set()
V=range(12);E=list(combinations(V,2));T=list(combinations(V,3));pairs=E
def norm(p,A,pat):
 D=[[0]*12 for i in V]
 for (i,j),k in zip(E,pat):D[i][j]=D[j][i]=A[k]
 # Normalize by an ordered pair whose squared distance has minimum multiplicity.
 K=Counter(pat);c=min(K.values())
 choices=[]
 for i,j in permutations(V,2):
    if K[A.index(D[i][j])]!=c:continue
    u=pow(D[i][j],-1,p)
    seed=sorted((D[i][k]*u%p,D[j][k]*u%p,k)for k in V)
    for a,b,h in seed:
        if (4*a-(1+a-b)**2)%p:break
    else:raise AssertionError
    for x,y,k in seed:
        if (x,y)!=(a,b):continue
        R=sorted(V,key=lambda r:(D[i][r]*u%p,D[j][r]*u%p,D[k][r]*u%p))
        choices.append(tuple(D[R[x]][R[y]]*u%p for x,y in E))
 return p,min(choices)
def extend(p,A,pat):
 D=[[0]*12 for i in V]
 for (i,j),v in zip(pairs,pat):D[i][j]=D[j][i]=A[v]
 def gram(t):
    i,j,k=t;a=D[i][j];b=D[i][k];c=a+b-D[j][k]
    return a,b,c,(4*a*b-c*c)%p
 good=[t for t in T if gram(t)[-1]]
 lines=[{k for k in V if not gram((i,j,k))[-1]}for i,j in pairs]
 assert max(map(len,lines))<=5
 hit=set(combinations(V,8));use=set()
 while hit:
    t=max(good,key=lambda t:sum(set(t)<=set(q) for q in hit))
    use.add(t);hit={q for q in hit if not set(t)<=set(q)}
 Y=set();old=set(A);half=pow(2,-1,p)
 for t in good:
    i,j,k=t;a,b,c,h=gram(t);inv=pow(h,-1,p)
    U=[(a+D[i][w]-D[j][w])%p for w in V];W=[(b+D[i][w]-D[k][w])%p for w in V]
    for r,s,u in [(0,0,0)]+(list(product(A,repeat=3))if t in use else []):
        g=a+r-s;v=b+r-u
        x=(2*b*g-c*v)*inv%p;y=(2*a*v-c*g)*inv%p
        R=(x*g+y*v)*half%p
        if r and R!=r:continue
        B=tuple((R+D[i][w]-x*U[w]-y*W[w])%p for w in V)
        if len(set(B)-old)<=2:Y.add(B)
 Y-=set(map(tuple,D))
 I,J,K=good[0];a,b,c,h=gram(good[0]);inv=pow(h,-1,p)
 def delta(B,C):
    x=B[I]-B[J]-C[I]+C[J];y=B[I]-B[K]-C[I]+C[K]
    return (b*x*x+a*y*y-c*x*y)*inv%p
 def dfs(ch,avail,pal):
    if len(ch)==7:
        hist=Counter(A[k]for k in pat)
        for i,b0 in enumerate(ch):
            hist.update(b0);hist.update(delta(b0,c0) for c0 in ch[:i])
        if sum(max(0,v-20)for v in hist.values())-20*(9-len(hist))>9:return False
        if len(pal)==9 and any(set(b0)<=old for b0 in ch):return False
        return True
    for k,B in enumerate(avail):
        if len(avail)-k+len(ch)<7:break
        nxt=pal|set(B)|{delta(B,C)for C in ch}
        if len(nxt)<=9 and dfs(ch+[B],avail[k+1:],nxt):return True
    return False
 return len(Y),dfs([],list(Y),old)

def verify(p,A,pat):
 assert len(A)==7 and 0<min(A)<=max(A)<p
 key=norm(p,A,pat)
 if key in seen:return
 seen.add(key)
 assert not extend(p,A,pat)[1]

def square():
 Z=[(u,v)for u in range(4)for v in range(4)if u in (1,2)or v in (1,2)]
 A=[1,2,4,5,8,9,10]
 pat=[A.index((u-x)**2+(v-y)**2)for (u,v),(x,y)in combinations(Z,2)]
 assert extend(1000000007,A,pat)==(5,False)
