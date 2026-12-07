"""Check diameter graphs for the order-nineteen rare-distance argument."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
import flint
import sys
import json
n=int(sys.argv[1])
mode=sys.argv[2] if len(sys.argv)>2 and sys.argv[2] in ('pure','mixed','diam','contacts','forest','checkpoint','resume') else 'all'
pure=mode=='pure'
mixed=mode=='mixed'
diam=mode=='diam'
args=sys.argv[3:] if mode!='all' else sys.argv[2:]
lo,hi=map(int,args) if args else (0,999999)
if not __debug__:raise RuntimeError("Run with assertions enabled")
if mode in ('contacts','checkpoint','resume'):assert n==13 and not args
elif mode=='forest':assert n==15
else:assert 14<=n<=17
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
X=flint.fmpz_mpoly_ctx.get(tuple('abcdefghi')).gens()
D=[sum(X[:i]) for i in range(10)]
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
    if lift:rows={tuple((tuple(e+(j==i) for j,e in enumerate(k)),v)for k,v in r)for r in rows for i in range(9)}
    cols={k for r in rows for k,v in r};col={k:i for i,k in enumerate(sorted(cols))}
    A=flint.fmpq_mat(len(rows),len(cols))
    for j,r in enumerate(sorted(rows)):
        for k,v in r:A[j,col[k]]=v
    U,rank=A.rref()
    return any(all(U[i,j]>=0 for j in range(len(cols)))for i in range(rank))
stats=Counter()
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
    if any(not compatible(d,C)for C in circles):
        stats['chord']+=1;return
    if bad(rows):stats['rref']+=1;return
    if fixed.count(0)<20:
        bits=[(1<<b)-(1<<(a-1))for a,b in d]
        for S in B:
            u=0
            for i in S:
                u|=bits[i]
                if u.bit_count()>=8:break
            if u.bit_count()<8:stats['eight']+=1;return
    if not all(fixed):
        i=next(i for i in priority if not fixed[i]) if clustered else min(
            (i for i in priority if not fixed[i]),key=lambda i:d[i][1]-d[i][0])
        for v in range(d[i][0],d[i][1]+1):
            c=d.copy();c[i]=(v,v);rec(c)
        return
    if bad(rows,True):stats['lift']+=1;return

    raise AssertionError(fixed)


priority=sorted(range(len(E)),key=lambda k:-min(E[k][1]-E[k][0],n-E[k][1]+E[k][0]))


minimum=2*n-18
def reorder(d):
    global priority
    W=[]
    def choose(i):
        T=[d[edge(i,j)] for j in W]
        return (sum(a==b for a,b in T),-sum(b-a for a,b in T),sum(d[edge(i,j)][0]>=8 for j in V if j!=i))
    while len(W)<n:W.append(max((i for i in V if i not in W),key=choose))
    priority=[edge(W[b],W[a])for a in range(1,n) for b in range(a-1,-1,-1)]
def search(top,clean):
    A={x for p in top for x in p}
    def allowed(i,j):
        if i not in A and j not in A:return False
        return all(i in (a,b) or j in (a,b) or (a<i<b)!=(a<j<b) for a,b in clean)
    small=mixed and any(len(set(p+q))==4 and sum(set(r)<=set(p+q) for r in top)==2 for p,q in combinations(top,2))
    d=[(9,9) if p in top else (8,8) if p in clean else (1,8 if allowed(*p) else 7) for p in E]
    if not arc(d):stats['initial_arc']+=1;return
    contacts=[k for k,(a,b)in enumerate(d)if b==8 and a<8]
    fixed=sum(a==8 for a,b in d)
    threshold=minimum-(16-n if diam and not clustered else 0)
    if len(contacts)+fixed<threshold:stats['initial_count']+=1;return
    stats['graphs']+=1
    for k in range(max(0,threshold-fixed),min(len(contacts),31-len(top)-fixed)+1):
        for T in combinations(contacts,k):
            c=d.copy()
            for j in contacts:c[j]=(8,8) if j in T else (d[j][0],7)
            if (pure or diam) and max(Counter(x for p,t in zip(E,c) if t==(8,8) for x in p).values(),default=0)>2:continue
            if mixed:
                N=[set()for i in V]
                for (i,j),val in zip(E,c):
                    if val==(8,8):N[i].add(j);N[j].add(i)
                if any(len(N[i]-A)>2 or len(N[i]&A)>2 for i in A):continue
                if small and (any(len(N[i])>2 for i in A) or any(len(x&A)>2 for x in N)):continue
            stats['masks']+=1
            if clustered:
                if not arc(c):stats['n']+=1;stats['arc']+=1;continue
                reorder(c)
            rec(c)
def forest15(top,clean):
    A={x for p in top for x in p}
    if len(A)<6 or not any(len(set(a+b+c))==6 for a,b,c in combinations(top,3)):return
    B=[set()for i in V]
    for i,j in top:B[i].add(j);B[j].add(i)
    J=[set()for i in V]
    for i,j in clean:J[i].add(j);J[j].add(i)
    cap=[2-sum(len(J[j])>=2 for j in J[i])for i in V]
    if min(cap)<0:return
    def allowed(i,j):
        if i not in A and j not in A:return False
        return all(i in (a,b) or j in (a,b) or (a<i<b)!=(a<j<b) for a,b in clean)
    d=[(9,9) if p in top else (8,8) if p in clean else (1,8 if allowed(*p) else 7) for p in E]
    if not arc(d):stats['initial_arc']+=1;return
    contacts=[k for k,(a,b)in enumerate(d)if b==8]
    if len(contacts)<minimum:stats['initial_count']+=1;return
    stats['graphs']+=1
    N=[set()for i in V]
    def can(i,j):
        for x,y in ((i,j),(j,i)):
            if x in A and len(N[x])>=2:return False
            if x not in A and y in A and len(N[x]&A)>=cap[x]:return False
        if any(N[v]&N[j] for v in N[i]):return False
        for u,v in taken:
            if i in (u,v) or j in (u,v) or (u<i<v)!=(u<j<v):continue
            a,b,c,e=sorted((i,j,u,v))
            if c not in B[a] and e not in B[b]:return False
        return True
    taken=[]
    def dfs(k):
        if len(taken)+len(contacts)-k<minimum:return
        if k==len(contacts):
            if len(taken)>31-len(top):return
            need=20-len(taken)-(19-n)
            if need>0:
                def ok(u,v):
                    return len(N[u])<2 or len(N[u]&B[v])==1
                if sum(not(N[i]&N[j]) and ok(i,j) and ok(j,i) for i,j in combinations(A,2))<need:return
            c=d.copy()
            for j in contacts:c[j]=(8,8) if E[j] in taken else (d[j][0],7)
            stats['masks']+=1
            if not arc(c):stats['n']+=1;stats['arc']+=1;return
            reorder(c);rec(c);return
        a=contacts[k];i,j=E[a]
        if d[a][0]<8:dfs(k+1)
        if can(i,j):
            N[i].add(j);N[j].add(i);taken.append((i,j));dfs(k+1)
            N[i].remove(j);N[j].remove(i);taken.pop()
    dfs(0)

def contacts13(top,ix):
    if not any(len(set(a+b+c))==6 for a,b,c in combinations(top,3)):return
    B=[set()for i in V]
    for i,j in top:B[i].add(j);B[j].add(i)
    sib=sum(max(0,sum(len(B[v])==1 for v in B[u])-1)for u in V)
    inner=set()
    for u in V:
        block=sorted(B[u],key=lambda x:(x-u)%n)
        inner.update(block[1:-1])
    outer=[x for x in V if x not in inner]
    slots=list(zip(outer,outer[1:]+outer[:1]))
    d=[(9,9) if p in top else (1,8) for p in E]
    if not arc(d):return
    contacts=[k for k,(a,b)in enumerate(d)if b==8]
    N=[set()for i in V]
    taken=[]
    def can(i,j):
        if len(N[i])>=2 or len(N[j])>=2:return False
        if any(N[v]&N[j] for v in N[i]):return False
        for u,v in taken:
            if i in (u,v) or j in (u,v) or (u<i<v)!=(u<j<v):continue
            a,b,c,e=sorted((i,j,u,v))
            if c not in B[a] and e not in B[b]:return False
        return True
    def ok(u,v):
        return len(N[u])<2 or len(N[u]&B[v])==1
    def dfs(k):
        if len(taken)+len(contacts)-k<8:return
        if k==len(contacts):
            if len(taken)>31-len(top):return
            need=14-len(taken)
            available=[(i,j)for i,j in slots if not(N[i]&N[j]) and ok(i,j) and ok(j,i)]
            if len(available)<need:return
            forced=need>sum(not B[i]&B[j] for i,j in available)
            stats[sib,int(forced)]+=1
            if mode!='contacts' and not (sib<=1 and forced):
                key=str(ix)+'-'+'.'.join(str(edge(*p))for p in taken)
                c=d.copy()
                for j in contacts:c[j]=(8,8) if E[j] in taken else (d[j][0],7)
                assert arc(c) and key not in jobs
                jobs[key]=c
            return
        a=contacts[k];i,j=E[a]
        if d[a][0]<8:dfs(k+1)
        if can(i,j):
            N[i].add(j);N[j].add(i);taken.append((i,j));dfs(k+1)
            N[i].remove(j);N[j].remove(i);taken.pop()
    dfs(0)

G=json.load(open('hull%d.json'%n))
if mode=='forest':
    clustered=True
    G=[(e,t) for e,t in G if t]
    assert len(G)==31169
    for e,t in G[lo:hi]:forest15(set(map(tuple,e)),set(map(tuple,t)))
    print('END',n,lo,min(len(G),hi),len(G),stats)
    raise SystemExit
if mode in ('contacts','checkpoint','resume'):
    from pathlib import Path
    jobs={}
    for ix,e in enumerate(e for e,t in G if not t):contacts13(set(map(tuple,e)),ix)
    print('Assignments',sum(stats.values()),sorted(stats.items()))
    print('Excluded',stats[0,1]+stats[1,1])
    if mode=='contacts':raise SystemExit
    assert len(jobs)==17395
    # The first block has a separate, aggregate completion record.
    first={k for k in jobs if int(k.split('-')[0])<300}
    assert len(first)==50
    ledger=Path('checkpoint13.tsv')
    seen=set(first)
    for line in ledger.read_text().splitlines():
        key,count=line.split()
        assert key in jobs and key not in seen and int(count)>0
        seen.add(key)
    pending=[key for key in jobs if key not in seen]
    print('Early block',len(first),'individual records',len(seen)-len(first),'pending',len(pending))
    if pending:print('First pending',pending[0])
    if mode=='resume':
        clustered=True
        with ledger.open('a') as f:
            for key in pending:
                stats.clear()
                c=jobs[key]
                reorder(c)
                rec(c)
                print(key,stats['n'],sep='\t',file=f,flush=True)
                print('CLOSED',key,stats['n'],flush=True)
    raise SystemExit
if diam:
    assert n in (14,15)
    G=[(e,t) for e,t in G if not t]
for ix,(e,t) in enumerate(G):
    clustered=diam and ix>={14:494,15:1179}[n]
    if mixed and not t:continue
    if not lo<=ix<hi:continue
    if pure and t:continue
    if ix%500==0:print('graph',ix,stats,flush=True)
    search(set(map(tuple,e)),set(map(tuple,t)))
print('END',n,lo,min(len(G),hi),len(G),stats)
