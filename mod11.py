from itertools import combinations,product
from collections import Counter

V=range(11);T=list(combinations(V,3));pairs=list(combinations(V,2))
def extend(p,A,pat):
 D=[[0]*11 for i in V]
 for (i,j),v in zip(pairs,pat):D[i][j]=D[j][i]=A[v]
 def gram(t):
    i,j,k=t;a=D[i][j];b=D[i][k];c=a+b-D[j][k]
    return a,b,c,(4*a*b-c*c)%p
 good=[t for t in T if gram(t)[-1]]
 lines=[{k for k in V if not gram((i,j,k))[-1]}for i,j in pairs]
 assert max(map(len,lines))<=5
 hit=set(combinations(V,9));use=set()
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
        if len(set(B)-old)<=1:Y.add(B)
 Y-=set(map(tuple,D))
 I,J,K=good[0];a,b,c,h=gram(good[0]);inv=pow(h,-1,p)
 def delta(B,C):
    x=B[I]-B[J]-C[I]+C[J];y=B[I]-B[K]-C[I]+C[K]
    return (b*x*x+a*y*y-c*x*y)*inv%p
 def dfs(ch,avail,pal):
    if len(ch)==6:
        hist=Counter(A[k]for k in pat)
        for i,b0 in enumerate(ch):
            hist.update(b0);hist.update(delta(b0,c0) for c0 in ch[:i])
        if sum(v//18 for v in hist.values())<7 and sum(max(0,v-20)for v in hist.values())-20*(8-len(hist))>9:return False
        if len(pal)==8 and any(set(b0)<=old for b0 in ch):return False
        return True
    for k,B in enumerate(avail):
        if len(avail)-k+len(ch)<6:break
        nxt=pal|set(B)|{delta(B,C)for C in ch}
        if len(nxt)<=8 and dfs(ch+[B],avail[k+1:],nxt):return True
    return False
 return len(Y),dfs([],list(Y),old)
