"""Diameter enumeration, half-lens bounds and Boolean constraints for orders 17 and 18."""
from itertools import combinations
from functools import lru_cache
from collections import Counter

def enum(m,tau=6,order=18):
    allv=(1<<m)-1
    edges=[(i,j)for i,j in combinations(range(m),2) if min(j-i,m-j+i)>=tau-1]
    def meet(a,b,x,y):return bool({a,b}&{x,y}) or (a<x<b)!=(a<y<b)
    ok=[sum(1<<q for q,f in enumerate(edges)if q>k and meet(*e,*f))for k,e in enumerate(edges)]
    bits=[(1<<i)|(1<<j)for i,j in edges]
    @lru_cache(None)
    def covers(mask):
        if not mask:return 0
        low=mask&-mask
        return bits[low.bit_length()-1]|covers(mask-low)
    perm=[[(min((a*i+b)%m,(a*j+b)%m),max((a*i+b)%m,(a*j+b)%m)) for i,j in edges]for a in [1,-1]for b in range(m)]
    perm=[[1<<edges.index(t)for t in row]for row in perm]
    def rec(taken,avail,v):
        if order==17 and len(taken)>10:return
        if v==allv:
            x=sum(1<<i for i in taken)
            if all(sum(row[i]for i in taken)>=x for row in perm):
                yield [edges[i]for i in taken]
        while avail:
            if v|covers(avail)!=allv:break
            bit=avail&-avail;avail-=bit;k=bit.bit_length()-1
            yield from rec(taken+[k],avail&ok[k],v|bits[k])
    yield from rec([],(1<<len(edges))-1,0)
def ids(mask):
    while mask:
        b=mask&-mask;mask-=b;yield b.bit_length()-1
def setups(m,E,tau=6,order=18):
    V=range(m);F=(1<<m)-1
    N=[0]*m
    for i,j in E:N[i]|=1<<j;N[j]|=1<<i
    @lru_cache(None)
    def maxI(a):
        if not a:return 0
        i=(a&-a).bit_length()-1
        return max(maxI(a^(1<<i)),1+maxI(a&~(N[i]|(1<<i))))
    if maxI(F)!=m-tau:return None
    def walk(a,t):
        if t.bit_count()+maxI(a)<m-tau:return
        if not a:yield t;return
        i=(a&-a).bit_length()-1;b=a^(1<<i)
        yield from walk(b,t)
        yield from walk(b&~N[i],t|(1<<i))
    B=list(walk(F,0))
    @lru_cache(None)
    def ind(x):return x.bit_count()==maxI(x)
    @lru_cache(None)
    def cap(x):
        return (7 if any(x&~b==0 for b in B)else 8)-x.bit_count()
    C=order-m
    sides=[];ranks=[]
    for i in V:
        R=F&~(N[i]|1<<i);L=0
        opts=set()
        for t in range(m):
            if t:
                bit=(1<<((i+t)%m))&R;L|=bit;R-=bit
            if ind(L) and ind(R):
                for k in range(max(0,C-1-cap(R)),min(C-1,cap(L))+1):
                    opts.add((k,L,R))
        sides.append(opts)
        ranks.append(len({o[0]for o in opts}))
    U=[0]*m
    for i,j in combinations(V,2):
        if N[i]>>j&1:continue
        f=F&~(N[i]|N[j]|1<<i|1<<j)
        l=f&((1<<j)-(2<<i));r=f^l
        if ind(l) and ind(r) and cap(l)>=0 and cap(r)>=0 and cap(l)+cap(r)>=C:
            U[i]|=1<<j;U[j]|=1<<i
    return N,B,ranks,U,sides


from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from itertools import permutations
def check(m,E,tau=6,order=18,clean=False):
    N,B,H,U,O=setups(m,E,tau,order)
    V=range(m);C=range(m,order);W=range(order)
    pool=IDPool();var=pool.id;cla=[]
    def u(i,j):return var(('edge',min(i,j),max(i,j)))
    def s(i,j,k):
        t=(i,j,k)
        return var(tuple(sorted(t)))*(-1 if sum(a>b for a,b in combinations(t,2))%2 else 1)
    def atmost(a,k,pre=[]):
        if k<0:cla.append(pre);return
        if len(a)<=k:return
        if len(a)<=7:
            for sub in combinations(a,k+1):cla.append(pre+[-x for x in sub])
        else:
            for c in CardEnc.atmost(a,k,vpool=pool,encoding=EncType.seqcounter).clauses:cla.append(pre+c)
    def opp(a,b,pre):
        cla.append(pre+[a,b]);cla.append(pre+[-a,-b])
    for i,j,k in combinations(V,3):cla.append([s(i,j,k)])
    for i in V:
        atmost([u(i,c)for c in C],H[i])
        for j in range(i+1,m):
            if not (U[i]>>j&1):cla.append([-u(i,j)])
    if clean:
        cla.append([u(m,m+1)])
        for i in C:
            for j in C:
                if i!=j:cla.append([-u(i,j),var(('clean',i))])
        atmost([var(('clean',j))for j in C],15-m)
        for i in C:
            for j in C:
                if j<=i:continue
                for a,b in combinations([x for x in W if x not in (i,j)],2):
                    pre=[-u(i,j)]
                    if not (a<m and N[a]>>b&1):pre.append(-u(a,b))
                    opp(s(i,j,a),s(i,j,b),pre)
        for i in C:
            for a,b,c in combinations([j for j in W if j!=i],3):
                t=[s(i,a,b),s(i,b,c),s(i,c,a)]
                cla.append([-var(('clean',i))]+t)
                cla.append([-var(('clean',i))]+[-z for z in t])
        for i,j in combinations(C,2):
            # Opposite sides, both containing at least one endpoint, are consecutive in E.
            for a,b,c,d in combinations(V,4):
                q=[s(i,j,a),-s(i,j,b),s(i,j,c),-s(i,j,d)]
                cla.append([-u(i,j)]+q);cla.append([-u(i,j)]+[-x for x in q])

    else:
        for i,j in combinations(C,2):cla.append([-u(i,j)])
    for i in V:
        for j in W:
            if j<=i or (j<m and not U[i]>>j&1):continue
            R=[k for k in W if k not in (i,j) and not N[i]>>k&1 and not (j<m and N[j]>>k&1)]
            for a,b in combinations(R,2):
                pre=[-u(i,j)]
                if not (a<m and N[a]>>b&1):
                    if (not clean and a>=m) or b<m and not (U[a]>>b&1):continue
                    pre.append(-u(a,b))
                opp(s(i,j,a),s(i,j,b),pre)
            if j>=m:
                opts=[]
                for k,l,r in O[i]:
                    q=var(('opt',i,j,k,l));opts.append(q)
                    for a in ids(l):cla.append([-q,-s(i,j,a)])
                    for a in ids(r):cla.append([-q,s(i,j,a)])
                    L=[-s(i,j,c) for c in C if c!=j]
                    atmost(L,k,[-q]);atmost([-t for t in L],len(L)-k,[-q])
                cla.append([-u(i,j)]+opts)
    # All rays from a hull vertex are linearly ordered.
    for i in V:
        for a,b,c in combinations([j for j in W if j!=i],3):
            if c<m:continue
            t=[s(i,a,b),s(i,b,c),s(i,c,a)]
            cla.append(t);cla.append([-z for z in t])
    # Each circle contributes one connected arc.
    for i in V:
        cla.append([-var(('on',i))]+[u(i,c) for c in C])
        for c in C:cla.append([-u(i,c),var(('on',i))])
    for a,b,c,d in combinations(V,4):
        for i,j,k,l in ((a,b,c,d),(b,c,d,a)):
            for x in C:cla.append([-u(i,x),-u(k,x),-var(('on',j)),-var(('on',l)),u(j,x),u(l,x)])
    for b in B:
        for A in combinations(list(ids(b))+list(C),8):
            cla.append([u(i,j) for i,j in combinations(A,2) if clean or i<m])
    edges=[u(i,j)for i,j in combinations(W,2) if (clean or i<m) and (j>=m or U[i]>>j&1)]
    cla.extend(CardEnc.atleast(edges,order+1,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i in V:
        for c in C[(3 if clean else 1):]:
            cla.append([-u(i,c)]+[u(k,c-1)for k in range(i+1)])
    # A9 and two common neighbors.
    for k in range(9-len(C),min(m-tau,9)+1):
        for A in combinations(V,k):
            if any(N[i]>>j&1 for i,j in combinations(A,2)):continue
            for Z in combinations(C,9-k):cla.append([u(i,j) for i,j in combinations(A+Z,2) if clean or i<m])
    for a,b,c,d in combinations(W,4):
        for i,j,k,l in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
            if i>=m or not clean and j>=m and l>=m:continue
            if not (N[i]>>j&1 or k<m and N[k]>>l&1):
                cla.append([-u(i,k),-u(i,l),-u(j,k),-u(j,l)])
    # Forced order of comparisons, using only top two colors.
    for i,j in permutations(V,2):
        seq=[]
        for h in range(1,(j-i)%m):
            k=(i+h)%m
            new=[]
            for a in ([2] if N[i]>>k&1 else [0,1]):
                for b in ([2] if N[j]>>k&1 else [0,1]):
                    if a==b==0:continue
                    z=([u(i,k)*(1-2*a)] if a!=2 else [])+([u(j,k)*(1-2*b)] if b!=2 else [])
                    if a<=b:
                        for old in seq:cla.append(z+old)
                    if a>=b:new.append(z)
            seq.extend(new)
    if order==17:
        # Account for the other six multiplicities.
        atmost(edges,28-len(E))
        # A common unit neighbor of x,y with two different opposite vertices
        # gives a rhombus. At most two such vertices are possible.
        for a,b in combinations(W,2):
            for c,d,e1 in combinations([v for v in W if v not in (a,b)],3):
                if any(i<m and j<m and not U[i]>>j&1 for i in (a,b)for j in (c,d,e1)):continue
                cla.append([-u(i,j) for i in (a,b) for j in (c,d,e1)])
        for i in C:
            # An active center is extreme among C and its own unit neighbors.
            for a,b,c in combinations([v for v in W if v!=i],3):
                t=[s(i,a,b),s(i,b,c),s(i,c,a)]
                g=[-u(i,j) for j in (a,b,c)if j<m]
                if g:
                    cla.append(g+t);cla.append(g+[-z for z in t])
                else:
                    for y in V:cla.extend([[-u(i,y)]+t,[-u(i,y)]+[-z for z in t]])
    return Solver(name='cadical195',bootstrap_with=cla),u
