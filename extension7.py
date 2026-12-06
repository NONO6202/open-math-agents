"""Exact homogeneous linear tests for one additional point."""
from itertools import combinations,combinations_with_replacement,product
from functools import lru_cache
import flint
ctx=flint.fmpz_mpoly_ctx.get(tuple('abcdefg'))
X=ctx.gens();L=[sum(X[:i])for i in range(8)]
def rows(W):
 n=next(i for i in range(9,13)if i*(i-1)//2==len(W))
 D={p:L[int(x)]for p,x in zip(combinations(range(n),2),W)}
 def d(i,j):return D[min(i,j),max(i,j)]if i!=j else 0
 def g(i,j):return d(0,i)+d(0,j)-d(i,j)
 T=list(combinations(range(1,n),3));R={}
 for (a,b,c),(i,j,k) in combinations_with_replacement(T,2):
    H=g(a,i)*(g(b,j)*g(c,k)-g(b,k)*g(c,j))-g(a,j)*(g(b,i)*g(c,k)-g(b,k)*g(c,i))+g(a,k)*(g(b,i)*g(c,j)-g(b,j)*g(c,i))
    if H:R[str(H)]=H
 return list(R.values())
def check(W):
 n=next(i for i in range(9,13)if i*(i-1)//2==len(W))
 D={p:L[int(x)]for p,x in zip(combinations(range(n),2),W)}
 def d(i,j):return D[min(i,j),max(i,j)]if i!=j else 0
 R=[f.to_dict()for f in rows(W)]
 cols=sorted((sum(X)**3).to_dict())
 A=flint.fmpz_mat([[h.get(t,0)for t in cols]for h in R])
 M,r=A.nullspace()

 if r==0:return []
 K=flint.fmpz_mat([[M[i,j]for j in range(r)]for i in range(len(cols))])
 def proj(P):
    if not P:return [0]*r
    a=P.to_dict()
    return list(flint.fmpz_mat([[a.get(c,0) for c in cols]])*K)
 a,b=d(0,1),d(0,2);c=a+b-d(1,2);h=4*a*b-c*c
 pos=[proj(h*x)for x in X]
 positive=[list(K[i,j] for j in range(r))for i in range(len(cols))]
 def impossible(eqs):
    U,den,rank=flint.fmpz_mat(eqs).rref()
    if rank>=r:return True
    if not rank:return False
    piv=[next(j for j in range(r) if U[i,j])for i in range(rank)]
    free=[j for j in range(r)if j not in piv]
    signs=[0]*len(free)
    for row in pos:
        vals=[den*row[j]-sum(row[t]*U[i,j]for i,t in enumerate(piv))for j in free]
        if not any(vals):return True
        if len(free)==1:
            if signs[0]*vals[0]<0:return True
            signs=vals
    if len(free)<=4:
        seen=set()
        for row in positive:
            vals=[den*row[j]-sum(row[t]*U[i,j]for i,t in enumerate(piv))for j in free]
            if not any(vals):return True
            from math import gcd
            g=gcd(*vals);v=tuple(int(x)//g for x in vals)
            if tuple(-x for x in v)in seen:return True
            seen.add(v)
    return False
 forms={}
 for j in range(3,n):
    p=a+d(0,j)-d(1,j);q=b+d(0,j)-d(2,j)
    F=2*b*p-c*q;G=2*a*q-c*p
    forms[j]=[[proj(T*L[k])for k in range(7)]for T in (h-F-G,F,G,-h)]+[proj(h*d(0,j)-F*a-G*b)]
 @lru_cache(None)
 def sphere(i,j,k,l,m,r0):
    a0=d(i,j);b0=d(i,k);c0=a0+b0-d(j,k)
    x0=a0+L[l]-L[m];y0=b0+L[l]-L[r0]
    return proj((4*a0*b0-c0*c0)*L[l]-b0*x0*x0-a0*y0*y0+c0*x0*y0)
 cand=[]
 def dfs(B,eq):
    if len(B)==n:
        cand.append(B);return
    J=forms[len(B)]
    v=[sum(t)for t in zip(J[0][B[0]],J[1][B[1]],J[2][B[2]],J[4])]
    for k in range(1,7):
        rel=[p+q for p,q in zip(v,J[3][k])]
        new=eq+[rel]
        if impossible(new):continue
        last=len(B)
        new+=[sphere(a,b,last,B[a],B[b],k) for a,b in combinations(range(last),2)]
        if not impossible(new):dfs(B+(k,),new)
 for i,j,k in product(range(1,7),repeat=3):
    u=a+L[i]-L[j];v=b+L[i]-L[k];F=proj(h*L[i]-b*u*u-a*v*v+c*u*v)
    if not impossible([F]):dfs((i,j,k),[F])
 return cand
