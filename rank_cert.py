"""Bisector and Gram tests of Amit and Claude, with 12 vertices and seven ranks."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
import flint
import sys
n=int(sys.argv[1])
assert n in (11,12)
V=range(n)
E=list(combinations(V,2))
idx={e:i for i,e in enumerate(E)}
def edge(i,j):return idx[min(i,j),max(i,j)]
arcs=[]
for i,j in E:
 for a,b in ((i,j),(j,i)):
    arcs.append([(edge(a,x),edge(b,x)) for h in range(1,(b-a)%n) for x in [(a+h)%n]])
Q=[tuple(edge(i,j) for i,j in combinations(t,2)) for t in combinations(V,4)]
B=[tuple(edge(i,j)for i,j in combinations(t,2)) for t in combinations(V,8)]
def arc(d):
 while True:
    dirty=False
    for row in arcs:
        plus=False
        for i,j in row:
            a,b=d[i],d[j]
            if plus:
                u=max(a[0],b[0]+1);v=min(b[1],a[1]-1)
                if u>a[1] or v<b[0]:return False
                if u>a[0]:d[i]=(u,a[1]);dirty=True
                if v<b[1]:d[j]=(b[0],v);dirty=True
            elif a[0]>=b[1]:plus=True
        neg=False
        for i,j in reversed(row):
            a,b=d[i],d[j]
            if neg:
                u=max(b[0],a[0]+1);v=min(a[1],b[1]-1)
                if u>b[1] or v<a[0]:return False
                if u>b[0]:d[j]=(u,b[1]);dirty=True
                if v<a[1]:d[i]=(a[0],v);dirty=True
            elif a[1]<=b[0]:neg=True
    if not dirty:return True
X=flint.fmpz_mpoly_ctx.get(tuple('abcdefg')).gens()
D=[sum(X[:i]) for i in range(8)]
@lru_cache(None)
def row(r):
    a,b,c,d,e,f=map(D.__getitem__,r)
    u,v,w=a+b-d,a+c-e,b+c-f
    g=4*a*b*c+u*v*w-a*w*w-b*v*v-c*u*u
    if not g:return ()
    h=1
    for z,mul in g.factor()[1]:
        vals=z.to_dict().values()
        if min(vals)<0<max(vals):h=h*z
    if h==1:return None
    return tuple(sorted(h.to_dict().items()))
def bad(rows,lift=False):
    if not rows:return False
    if lift:rows={tuple((tuple(e+(j==i) for j,e in enumerate(k)),v)for k,v in r)for r in rows for i in range(7)}
    cols={k for r in rows for k,v in r};col={k:i for i,k in enumerate(sorted(cols))}
    A=flint.fmpq_mat(len(rows),len(cols))
    for j,r in enumerate(sorted(rows)):
        for k,v in r:A[j,col[k]]=v
    U,rank=A.rref()
    return any(all(U[i,j]>=0 for j in range(len(cols)))for i in range(rank))
stats=Counter()
def rec(d):
    stats['n']+=1

    if not arc(d):stats['arc']+=1;return
    fixed=[a if a==b else 0 for a,b in d]
    rows=set()
    circles=[]
    def add(C):
        again=True
        while again:
            again=False
            for T in circles:
                if len(C&T)>=3:
                    C=C|T;circles.remove(T);again=True;break
        circles.append(C)
    for i in range(6 if n==12 else 0):
        for j in range(i+1,6):
            a,b=edge(i,j),edge(i+6,j+6)
            c,e=edge(i,j+6),edge(j,i+6)
            if (fixed[a] and fixed[a]==fixed[b]) or (fixed[c] and fixed[c]==fixed[e]):
                add({i,j,i+6,j+6})
    for q in Q:
        a,b,c,e,f,g=map(fixed.__getitem__,q)
        if (a and b and a==g and b==f) or (c and b and c==e and b==f):
            add(set(E[q[0]]+E[q[-1]]))
        if not a*b*c*e*f*g:continue
        if (a==b and f==g) or (b==c and e==f) or (a==f and b==g) or (b==e and c==f):stats['same']+=1;return
        r=row((a,b,c,e,f,g))
        if r is None:stats['gram']+=1;return
        if r:rows.add(r)
    if any(len(C)==n for C in circles):stats['circle']+=1;return
    if bad(rows):stats['rref']+=1;return
    if fixed.count(0)<20:
        bits=[(1<<b)-(1<<(a-1))for a,b in d]
        for S in B:
            u=0
            for i in S:
                u|=bits[i]
                if u==127:break
            if u!=127:stats['eight']+=1;return
    if not all(fixed):
        i=min((i for i,v in enumerate(fixed)if not v),key=lambda i:d[i][1]-d[i][0])
        for v in range(d[i][0],d[i][1]+1):
            c=d.copy();c[i]=(v,v);rec(c)
        return
    if bad(rows,True):stats['lift']+=1;return
    raise AssertionError(fixed)

def patterns():
    for mask in range(1<<n):
        bits=tuple((mask>>i)&1 for i in V)
        if sum(bits)<n-7:continue
        if any(bits>z[i:]+z[:i] for i in V for z in (bits,bits[::-1])):continue
        if not any(all(bits[i] for i in I) and len({x for i in I for x in [i,(i+1)%n]})==2*(n-7) for I in combinations(V,n-7)):continue
        yield bits
if __name__=='__main__':
 base=[(7,7) if j-i==6 or (n==11 and j-i==5) else
       (1,7 if n==12 and j-i in (5,7) else 6) for i,j in E]
 test=base.copy()
 assert arc(test)
 assert all((a>=2 if min(j-i,n-j+i)>1 else b<=3) for (i,j),(a,b) in zip(E,test))
 masks=list(patterns())
 for bits in masks:
    d=base.copy()
    for i,b in enumerate(bits):d[edge(i,(i+1)%n)]=(1,1) if b else (2,3)
    rec(d)
 print(n,len(masks),stats)
 assert (len(masks),stats['n'],stats['circle'],stats['rref'],stats['eight'])==(
     (75,26254,5408,7776,21) if n==11 else (73,18106,6877,2234,2))
