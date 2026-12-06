"""Check diameter graphs for the seventeen-point sets and the deletion argument at nineteen."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
import flint
import sys
import long_pairs as graph
from test17 import graphs,sat17
tau,m=map(int,sys.argv[1:3])
clean=sys.argv[3]=='clean'
paths=sys.argv[3]=='paths'
complete=paths or sys.argv[3] in ('all13','all12')
assert not paths or m in (12,13)
subset=complete or sys.argv[3]=='subset'
assert complete or sys.argv[3] in ('clean','ordinary','subset')
assert not complete or (tau==6 and 12<=m<=15)
assert tau in (5,6) and 2*tau-1<=m<=15
assert not clean or 2*tau+1<=m<=13
insert=clean and m>=12
n=m+2 if insert else m
lo,hi=map(int,sys.argv[4:6]) if len(sys.argv)>4 else (0,10000)
V=range(n)
E=list(combinations(V,2))
idx={e:i for i,e in enumerate(E)}
def edge(i,j):return idx[min(i,j),max(i,j)]
arcs=[]
for i,j in E:
 for a,b in ((i,j),(j,i)):
    arcs.append([(edge(a,x),edge(b,x)) for h in range(1,(b-a)%n) for x in [(a+h)%n]])
Q=[tuple(edge(i,j) for i,j in combinations(t,2)) for t in combinations(V,4)]
B=[tuple(edge(i,j)for i,j in combinations(t,2)) for t in combinations(V,m-1 if paths else 12 if sys.argv[3]=='all12' else 13)]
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
def restrict(s,u,m):
 for i in range(17):
  for b in combinations([x for x in range(m) if x!=i],3):s.add_clause([-u(i,x) for x in b])
 for a,b,c,d in combinations(range(17),4):
  for i,k,l,h in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
   s.add_clause([-u(i,l),-u(i,h),-u(k,l),-u(k,h)])

@lru_cache(None)
def circle_quads(vertices):
    return [tuple(edge(i,j) for i,j in combinations(t,2)) for t in combinations(vertices,4)]
def comp(x,y):
    if x[0]>y[1]:return 1
    if x[1]<y[0]:return -1
    if x[0]==x[1]==y[0]==y[1]:return 0
    return None
def compatible(d,C):
    for a,b,c,e,f,g in circle_quads(tuple(sorted(C))):
        x=comp(d[a],d[g]);y=comp(d[c],d[e]);z=comp(d[b],d[f])
        if z is None:continue
        if x==0 or y==0:
            if z:return False
        elif x is not None and y is not None and z!=x*y:return False
    return True

def sequences(es):
    N=[[]for i in V]
    for i,j in es:N[i].append(j);N[j].append(i)
    rules=[]
    def walk(t):
        if len(t)>=4 and t[0]<t[-1]:
            rules.append((edge(t[0],t[-1]),tuple(edge(a,b)for a,b in zip(t,t[2:]))))
        for v in N[t[-1]]:
            if v not in t:walk(t+[v])
    for i in V:walk([i])
    return rules
def angles(d):
    same={};pairs=[];triples={}
    for k,r in rules:
        if any(d[i][0]!=d[i][1]for i in r):continue
        w=tuple(d[i][0]for i in r)
        w=min(w,w[::-1])
        if w in same:
            p=same[w]
            u=max(d[p][0],d[k][0]);v=min(d[p][1],d[k][1])
            if u>v:return False
            d[p]=d[k]=(u,v)
        else:same[w]=k
        if len(w)==2:pairs.append((w,k))
        if len(w)==3:triples.setdefault((w[0],w[2]),[]).append(((w[1],w[1]),k))
    for L in [pairs]+list(triples.values()):
        for (x,i),(y,j) in combinations(L,2):
            if x==y:continue
            if x[0]>=y[0] and x[1]>=y[1]:a,b=i,j
            elif x[0]<=y[0] and x[1]<=y[1]:a,b=j,i
            else:continue
            if d[a][0]>=d[b][1]:return False
            d[a]=(d[a][0],min(d[a][1],d[b][1]-1))
            d[b]=(max(d[b][0],d[a][0]+1),d[b][1])
    return True

matched=[(edge(i,j),edge(i+6,j+6),edge(i,j+6),edge(i+6,j)) for i,j in combinations(range(6),2)] if paths and n==12 else []
def products(d):
    R=[]
    for k,l,p,q in matched:
        if d[k]==d[l] and d[k][0]==d[k][1]:R.append((d[k][0],p,q))
        if d[p]==d[q] and d[p][0]==d[p][1]:R.append((d[p][0],k,l))
    for j,(z,a,b) in enumerate(R):
        for w,c,e in R[:j]:
            for i,t in ((c,e),(e,c)):
                # L_a L_b + L_z^2 = L_i L_t + L_w^2.
                for x,y,u,v,r,s in ((a,b,i,t,z,w),(i,t,a,b,w,z)):
                    if r<s or d[x][0]<d[u][1]:continue
                    k=int(r>s or d[x][0]>d[u][1])
                    if d[y][0]+k>d[v][1]:return False
                    d[y]=(d[y][0],min(d[y][1],d[v][1]-k))
                    d[v]=(max(d[v][0],d[y][0]+k),d[v][1])
    return True

def rec(d):
    stats['n']+=1

    if paths and (not products(d) or not angles(d)):stats['arc']+=1;return
    if not arc(d):stats['arc']+=1;return
    if solver is not None:
        assumptions=[unitvar(i,j)*(1 if d[k][0]==7 else -1) for k,(i,j)in enumerate(E)
                     if U[i]>>j&1 and (d[k][0]==7 or d[k][1]<7)]
        if not solver.solve(assumptions=assumptions):stats['sat']+=1;return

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
    if any(len(C)>=(10 if subset else 11) for C in circles):stats['circle']+=1;return
    if tight and any(not compatible(d,C)for C in circles):
        stats['chord']+=1;return
    if not (clean or subset) and sum(b==7 and a<=7 for a,b in d)+sum(H)<18:stats['count']+=1;return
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
        if paths and n==12 and ix>=2:
            i=next(i for i in priority if not fixed[i])
        else:
            i=min((i for i in priority if not fixed[i]),key=lambda i:d[i][1]-d[i][0])
        for v in range(d[i][0],d[i][1]+1):
            c=d.copy();c[i]=(v,v);rec(c)
        return
    if bad(rows,True):stats['lift']+=1;return

    raise AssertionError(fixed)

tight=subset or not clean and (tau,m) in [(5,12),(6,12),(6,13)]
priority=sorted(range(len(E)),key=lambda k:-min(E[k][1]-E[k][0],n-E[k][1]+E[k][0])) if tight else range(len(E))
def candidates():
    if not subset:
        yield from graphs(tau,m)
        return
    # The subset case uses only the neighbor masks and cover number.
    # The upper bound of ten diameter edges applies only in ordinary mode.
    for e in graph.enum(m,tau,18):
        info=graph.setups(m,e,tau,18)
        if info is not None:yield e,info
count=jobs=0
for ix,(e,info) in enumerate(candidates()):
    count+=1
    if not lo<=ix<hi:continue
    N,M,H,U,sides=info
    solver=None
    if subset:
        if paths:
            if len(e)<n-3:continue
            if n==12 and ix==0:
                cycle=[0,5,11,4,10,3,9,2,8,1,7]
                assert all(tuple(sorted((i,j))) in e for i,j in zip(cycle,cycle[1:]+cycle[:1]))
                continue
            if n==12:assert all((i,i+6)in e for i in range(6))
            rules=sequences(e)
            freq=Counter(j for i,r in rules for j in r)
            priority=sorted(range(len(E)),key=lambda j:(-freq[j],-min(E[j][1]-E[j][0],n-E[j][1]+E[j][0])))
            if n==12 and ix>=2:
                A=set(e)
                def cost(z):
                    h=[]
                    for t in range(2,7):
                        T=[i for i in V if i%6 in z[:t]]
                        h.append(sum(p in A for p in combinations(T,2)))
                    return tuple(h)
                Z=max((tuple((i+sgn*j)%6 for j in range(6))for i in range(6)for sgn in (1,-1)),key=cost)
                priority.sort(key=lambda j:(max(Z.index(x%6)for x in E[j]),-min(Z.index(x%6)for x in E[j])))
        if not complete and (len(e)<11 or min(sum(i not in X and j not in X for i,j in e)for X in combinations(V,2))>2*len(e)-19):continue
        jobs+=1
        rec([(8,8) if N[i]>>j&1 else (1,7) for i,j in E])
        continue
    if insert:
        for a,b in combinations(V,2):
            if min(b-a,n-(b-a))<1+tau:continue
            old=[j for j in V if j not in (a,b)]
            if not all((a<old[j]<b)!=(a<old[k]<b) for j,k in e):continue
            code={(old[j],old[k])for j,k in e}
            jobs+=1
            dom=[]
            for x,y in E:
                if (x,y)==(a,b):dom.append((7,7))
                elif (x,y) in code:dom.append((8,8))
                elif x in (a,b) or y in (a,b):dom.append((1,7))
                else:dom.append((1,7 if U[old.index(x)]>>old.index(y)&1 else 6))
            rec(dom)
        continue
    if m<=13:
        solver,unitvar=sat17(m,e,tau,clean)
        if not solver.solve():solver.delete();continue
    if tight:
        assert 8<=len(e)<=10
        assert any(len(S:=set(v for pair in triple for v in pair))==6 and sum(i in S and j in S for i,j in e)==3 for triple in combinations(e,3))
        restrict(solver,unitvar,m)
        if not solver.solve():solver.delete();print('fan',ix,flush=True);continue
    jobs+=1
    d=[]
    for i,j in E:
        if N[i]>>j&1:d.append((8,8))
        elif not U[i]>>j&1 or (solver is not None and not solver.solve(assumptions=[unitvar(i,j)])):d.append((1,6))
        elif solver is not None and not solver.solve(assumptions=[-unitvar(i,j)]):d.append((7,7))
        else:d.append((1,7))
    if solver is not None:print('graph',ix,stats,flush=True)
    rec(d)
    if solver is not None:solver.delete()
print('END',tau,m,sys.argv[3],lo,min(hi,count),count,jobs,stats)
