"""Bisector and Gram tests of Amit and Claude, for eight ranks."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
import flint
import sys
import long_pairs as graph
n=int(sys.argv[1])
assert 11<=n<=15
V=range(n)
E=list(combinations(V,2))
idx={e:i for i,e in enumerate(E)}
def edge(i,j):return idx[min(i,j),max(i,j)]
arcs=[]
for i,j in E:
 for a,b in ((i,j),(j,i)):
    arcs.append([(edge(a,x),edge(b,x)) for h in range(1,(b-a)%n) for x in [(a+h)%n]])
Q=[tuple(edge(i,j) for i,j in combinations(t,2)) for t in combinations(V,4)]
B=[tuple(edge(i,j)for i,j in combinations(t,2)) for t in combinations(V,13)]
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
X=flint.fmpz_mpoly_ctx.get(tuple('abcdefgh')).gens()
D=[sum(X[:i]) for i in range(9)]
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
    if lift:rows={tuple((tuple(e+(j==i) for j,e in enumerate(k)),v)for k,v in r)for r in rows for i in range(8)}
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
    assumptions=[] if solver is None else [unitvar(i,j)*(1 if d[k][0]==7 else -1) for k,(i,j)in enumerate(E)
                 if U[i]>>j&1 and (d[k][0]==7 or d[k][1]<7)]
    if solver is not None and not solver.solve(assumptions=assumptions):stats['sat']+=1;return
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
    if any(len(C)>=(11 if n==13 else 12) for C in circles):stats['circle']+=1;return
    if sum(b==7 and a<=7 for a,b in d)+sum(H)<19:stats['count']+=1;return
    if bad(rows):stats['rref']+=1;return
    if fixed.count(0)<20:
        bits=[(1<<b)-(1<<(a-1))for a,b in d]
        for S in B:
            u=0
            for i in S:
                u|=bits[i]
                if u==255:break
            if u!=255:stats['eight']+=1;return
    if not all(fixed):
        i=min((i for i,v in enumerate(fixed)if not v),key=lambda i:d[i][1]-d[i][0])
        for v in range(d[i][0],d[i][1]+1):
            c=d.copy();c[i]=(v,v);rec(c)
        return
    if bad(rows,True):stats['lift']+=1;return
    raise AssertionError(fixed)

# Optional start and exclusive stop split the enumeration by graph index.
start=int(sys.argv[2]) if len(sys.argv)>2 else 0
stop=int(sys.argv[3]) if len(sys.argv)>3 else 99999
count=solved=0
for e in graph.enum(n):
    info=graph.setups(n,e)
    if info is None:continue
    t=count;count+=1
    if not start<=t<stop:continue
    N,M,H,U,sides=info
    solver=None
    if n<=13:
        solver,unitvar=graph.check(n,e)
        if not solver.solve():
            solver.delete()
            continue
    solved+=1
    d=[]
    for i,j in E:
        if N[i]>>j&1:d.append((8,8))
        elif not U[i]>>j&1 or (solver is not None and not solver.solve(assumptions=[unitvar(i,j)])):d.append((1,6))
        elif solver is not None and not solver.solve(assumptions=[-unitvar(i,j)]):d.append((7,7))
        else:d.append((1,7))
    if n==13:print('graph',t,stats,flush=True)
    rec(d)
    if solver is not None:solver.delete()
assert count=={11:1,12:45,13:269,14:1107,15:3387}[n]
print('END',n,start,min(stop,count),count,solved,stats)
