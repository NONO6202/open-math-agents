"""The pure nine-cycle case in a seven-distance twelve-point subset."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
import flint
from extension7 import check
n=9
assert n in (9,10,11,12)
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

    if not arc(d) or not angles(d):stats['arc']+=1;return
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
    for q in Q:
        a,b,c,e,f,g=map(fixed.__getitem__,q)
        if (a and b and a==g and b==f) or (c and b and c==e and b==f):
            add(set(E[q[0]]+E[q[-1]]))
        if not a*b*c*e*f*g:continue
        if (a==b and f==g) or (b==c and e==f) or (a==f and b==g) or (b==e and c==f):stats['same']+=1;return
        r=row((a,b,c,e,f,g))
        if r is None:stats['gram']+=1;return
        if r:rows.add(r)
    if any(len(C)>=11 for C in circles):stats['circle']+=1;return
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
        i=min((i for i in priority if not fixed[i]),key=lambda i:d[i][1]-d[i][0])
        for v in range(d[i][0],d[i][1]+1):
            c=d.copy();c[i]=(v,v);rec(c)
        return
    if bad(rows,True):stats['lift']+=1;return
    stats["leaf"]+=1
    assert not check("".join(map(str,fixed)))



assert n==9
side=[edge(i,(i+1)%9)for i in V]
near=[edge(i,(i+2)%9)for i in V]
far=[edge(i,(i+3)%9)for i in V]
priority=far+near+side
def angles(d):
 for I,R in order:
    a,b=d[I];c,e=d[R]
    if a>=e:return False
 for I,R in equal:
    if d[I][0]>d[R][1] or d[R][0]>d[I][1]:return False
 return True
base=[(7,7) if min(j-i,9-j+i)==4 else (1,6)for i,j in E]
assert arc(base)
assert all(a>=2 for (a,b),(i,j) in zip(base,E) if min(j-i,n-j+i)>1)
assert all(base[x][1]<=4 for x in side)
from itertools import product
cnt=0
for z in product(range(1,5),repeat=9):
 if not any(z[i]==z[j]==1 and j-i not in (1,8)for i,j in E):continue
 if any(z>p[i:]+p[:i]for i in V for p in (z,z[::-1])):continue
 d=base.copy()
 for i in V:d[side[i]]=(z[i],z[i])
 if not arc(d):continue
 equal=[];order=[]
 F=[sorted((z[i-1],z[(i+3)%9])) for i in V]
 G=[sorted((z[i],z[(i+1)%9]))+[z[(i+5)%9]]for i in V]
 for i,j in E:
    if F[i]==F[j]:equal.append((far[i],far[j]))
    elif all(x<=y for x,y in zip(F[i],F[j])):order.append((far[j],far[i]))
    elif all(x>=y for x,y in zip(F[i],F[j])):order.append((far[i],far[j]))
    if G[i][:2]==G[j][:2]:
        if G[i][2]==G[j][2]:equal.append((near[i],near[j]))
        elif G[i][2]<G[j][2]:order.append((near[j],near[i]))
        else:order.append((near[i],near[j]))
 if not angles(d):continue
 cnt+=1

 rec(d)
assert (cnt,stats['n'],stats['leaf'])==(985,11524,4)
print('END',cnt,stats)
