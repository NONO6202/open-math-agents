"""Nine anchors with a seven- or nine-cycle. Run without -O."""
import sys
seven=sys.argv[1:2]==['7']
assert sys.argv[1:] in ([],['7'],['9'])
from itertools import combinations
from collections import Counter
from functools import lru_cache
import flint
n=9
V=range(n)
E=list(combinations(V,2))
idx={e:i for i,e in enumerate(E)}
def edge(i,j):return idx[min(i,j),max(i,j)]
arcs=[]
for i,j in E:
 for a,b in ((i,j),(j,i)):
    arcs.append([(edge(a,x),edge(b,x)) for h in range(1,(b-a)%n) for x in [(a+h)%n]])
Q=[tuple(edge(i,j) for i,j in combinations(t,2)) for t in combinations(V,4)]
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
def paths(d):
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

def restrict(d):
    for p,a,b,_ in slots:
        for q,c,e,_ in slots:
            if p==q:continue
            # If p is at least as long as q the corresponding two turn ranks cannot both be strictly larger.
            if d[p][0]<d[q][1]:continue
            for u,v in ((c,e),(e,c)):
                for x,y in ((a,b),(b,a)):
                    if d[x][0]<d[u][1]:continue
                    k=int(d[x][0]>d[u][1] or d[p][0]>d[q][1])
                    if d[y][0]+k>d[v][1]:return False
                    d[y]=(d[y][0],min(d[y][1],d[v][1]-k))
                    d[v]=(max(d[v][0],d[y][0]+k),d[v][1])
    return True
def rec(d):
    stats['n']+=1

    if not arc(d) or not (paths(d) and restrict(d) if seven else angles(d)):stats['arc']+=1;return
    if not seven and not any(d[i][1]==7 for i in far):return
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
    if any(not compatible(d,C)for C in circles):
        stats['chord']+=1;return
    if bad(rows):stats['rref']+=1;return
    if not all(fixed):
        i=next(i for i in priority if not fixed[i]) if seven else min((i for i in priority if not fixed[i]),key=lambda i:d[i][1]-d[i][0])
        for v in range(d[i][0],d[i][1]+1):
            c=d.copy();c[i]=(v,v);rec(c)
        return
    seen=set(fixed)-{7,8}
    if len(seen)!=max(seen):return
    if seven:
        need=min(max(1+k,12-k-len(T))for k in range(2,5))
        sides=Counter(fixed[edge(pos[(i-1)%7],pos[(i+1)%7])]for i in range(7))
        if sum(sorted(sides.values(),reverse=True)[:9-len(set(fixed))])<need:stats['gaps']+=1;return
    if bad(rows,True):stats['lift']+=1;return

    print("LEAF","".join(map(str,fixed)).translate(str.maketrans("78","89")),flush=True);stats["leaf"]+=1


if seven:
    pos={};arms={};h=0
    for j in range(7):
        i=(j*5)%7
        pos[i]=h;h+=1
        l=(i-1)%7
        arms[l]=[h] if l in (5,6) else []
        h+=len(arms[l])
    assert h==9
    top=set();slots=[]
    for i in range(7):
        j=(i+1)%7
        top.add(edge(pos[i],pos[j]))
        for x in arms[i]:top.add(edge(pos[i],x))
        p=(arms[i]or[pos[i-1 if i else 6]])[0];q=(arms[j]or[pos[(j+1)%7]])[-1]
        slots.append((edge(p,q),edge(p,pos[j]),edge(q,pos[i]),bool(arms[i] and arms[j])))

    rules=sequences([E[j]for j in sorted(top)])
    for size in range(1,8):
       for J in combinations(range(7),size):
           if not any(slots[i][3]for i in J):continue
           mask=sum(1<<((i-5)%7) for i in J)
           flip=sum(1<<((5-i)%7) for i in J)
           if mask>flip:continue
           T={slots[i][0]for i in J}
           if max(Counter(v for j in T for v in E[j]).values())>2:continue
           d=[(8,8)if j in top else (7,7)if j in T else(1,6)for j in range(len(E))]
           if not arc(d) or not restrict(d) or not arc(d):continue
           stats['masks']+=1
           W=[1,6,2,5,0,7,4,3,8]
           priority=[edge(W[b],W[a])for a in range(1,n) for b in range(a-1,-1,-1)]
           rec(d)
    print('END',stats)
else:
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
    base=[(8,8) if min(j-i,9-j+i)==4 else (1,7)for i,j in E]
    assert arc(base)
    assert all(a>=2 for (a,b),(i,j) in zip(base,E) if min(j-i,n-j+i)>1)
    assert all(base[x][1]<=5 for x in side)
    cnt=0
    def necklaces(T,p):
     if len(T)==10:
        if 9%p==0:yield tuple(T[1:])
        return
     a=T[len(T)-p]
     yield from necklaces(T+[a],p)
     for b in range(a+1,6):yield from necklaces(T+[b],len(T))
    for z in necklaces([1],1):
     if 1 not in z:continue
     if any(z>p[i:]+p[:i]for i in V for p in (z,z[::-1])):continue
     F=[sorted((z[i-1],z[(i+3)%9])) for i in V]
     U=set(map(tuple,F))
     M=[(x,y) for x,y in U if not any(a<=x and b<=y and (a,b)!=(x,y) for a,b in U)]
     d=base.copy()
     for i in V:d[side[i]]=(z[i],z[i])
     for i,p in enumerate(F):
        if tuple(p)not in M:d[far[i]]=(d[far[i]][0],6)
        elif len(M)==1:d[far[i]]=(7,7)
     if not arc(d):continue
     equal=[];order=[]
     G=[sorted((z[i],z[(i+1)%9]))+[z[(i+5)%9]]for i in V]
     for i,j in E:
        if F[i]==F[j]:equal.append((far[i],far[j]))
        elif all(x<=y for x,y in zip(F[i],F[j])):order.append((far[j],far[i]))
        elif all(x>=y for x,y in zip(F[i],F[j])):order.append((far[i],far[j]))
        if G[i][:2]==G[j][:2]:
            if G[i][2]==G[j][2]:equal.append((near[i],near[j]))
            elif G[i][2]<G[j][2]:order.append((near[j],near[i]))
            else:order.append((near[i],near[j]))
     for loop in range(30):
        dirty=False
        for i,j in equal:
            u=max(d[i][0],d[j][0]);v=min(d[i][1],d[j][1])
            if d[i]!=(u,v) or d[j]!=(u,v):d[i]=d[j]=(u,v);dirty=True
        for i,j in order:
            if d[i][1]>=d[j][1]:d[i]=(d[i][0],d[j][1]-1);dirty=True
            if d[j][0]<=d[i][0]:d[j]=(d[i][0]+1,d[j][1]);dirty=True
        if any(x>y for x,y in d):break
        if not dirty:break
     if any(x>y for x,y in d) or not angles(d):continue
     cnt+=1
     rec(d)
    print('END',cnt,stats)
