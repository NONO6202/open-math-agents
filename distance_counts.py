"""Exact checks used in the finite-order note. Python 3, standard library only."""
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

def d(p,q):
    a,b=p[0]-q[0],p[1]-q[1]
    return a*a+a*b+b*b

def table(s):
    return Counter(d(a,b) for a,b in combinations(s,2))

O=(0,0)
H={p for p in product(range(-2,3),repeat=2) if d(p,O)<=3}
E1=H|{(-2,0),(-2,2),(0,-2)}
E2=H|{(-2,0),(0,2),(2,-2)}
F=(H-{(-1,-1),(-2,1)})|{(2,0),(0,2),(-2,2),(2,1)}
B={(0,0),(1,0),(-1,1),(0,1),(1,1),(-2,2),(-1,2),(0,2),(1,2),(-2,3),(-1,3),(0,3)}
C={(0,0),(2,0),(-1,1),(0,1),(1,1),(2,1),(-1,2),(0,2),(1,2),(-1,3),(0,3)}
samples=[B-{(1,0)},C,B-{(0,1)},B,H,F,E1,E2]
for X in samples:
    h=table(X)
    assert sum(v<=len(X) for v in h.values())>=2
    print(len(X),sorted(h.items()))
assert len({tuple(sorted(table(x).items())) for x in samples[:3]})==3
assert all(set(table(x))=={1,3,4,7,9} for x in samples[:4])
for X in (E1,E2):
    for x in X:
        t=table(X-{x})
        assert len(t)==7 and 0<t[12]<=6 and 0<t[13]<=6

# Every 14-point lattice set of squared diameter at most 13, normalized by
# translating the leftmost point in a lowest row to zero.
S={1,3,4,7,9,12,13}
pts=[p for p in product(range(-4,5),range(5)) if (p[1] or p[0]>0) and d(O,p) in S]
def grow(X,A):
    if len(X)==14:
        yield X
        return
    for i,p in enumerate(A):
        if len(X)+len(A)-i<14:break
        yield from grow(X+[p],[q for q in A[i+1:] if d(p,q) in S])
def cover(E,k):
    if not E:return True
    return k>0 and any(cover([e for e in E if p not in e],k-1) for p in E[0])
hist=Counter()
for X in grow([O],pts):
    assert cover([e for e in combinations(X,2) if d(*e)==13],4)
    hist[table(X)[12]]+=1
assert hist=={2:117,3:390,4:192,5:90,6:42}
print('Squared length 12',hist)
from itertools import combinations_with_replacement
for a,b,c in combinations_with_replacement(sorted(S),3):
    assert a*b*c!=12*(2*(a*b+b*c+c*a)-a*a-b*b-c*c)
rhombus={(0,0),(2,2),(-2,4),(4,-2)}
assert table(rhombus)=={12:5,36:1}
sites=[p for p in product(range(-7,8),repeat=2) if all(d(p,q) in S|{36} for q in rhombus)]
assert len(sites)==5
print('Rhombus-compatible sites',sites)

# Laurent monomials in a primitive 2n-th root reduced cyclically.
# Divisibility by the monic cyclotomic polynomial decides exact equality.
def trim(p):
    while p and not p[-1]:p.pop()
    return p
def divide(p,q):
    p=trim(list(p))
    t=[0]*max(0,len(p)-len(q)+1)
    while len(p)>=len(q):
        i=len(p)-len(q)
        t[i]=p[-1]
        for j,c in enumerate(q):p[i+j]-=t[i]*c
        trim(p)
    return t,p
@lru_cache(None)
def phi(n):
    p=[-1]+[0]*(n-1)+[1]
    for j in range(1,n):
        if n%j==0:
            p,r=divide(p,phi(j))
            assert not r
    return p
def test(n):
    N=2*n
    def add(*x):return [sum(t) for t in zip(*x)]
    def sub(x,y):return [a-b for a,b in zip(x,y)]
    def mul(x,y):
        t=[0]*N
        for i,a in enumerate(x):
            if a:
                for j,b in enumerate(y):t[(i+j)%N]+=a*b
        return t
    def zero(p):return not divide(p,phi(N))[1]
    def z(k):return [int(i==k%N) for i in range(N)]
    def c(k):return add(z(k),z(-k))
    one=z(0)
    palette=[sub(c(0),c(2*i)) for i in range(1,n//2+1)]
    if n==13:palette.insert(2,one)
    valid=[]
    for parity in ([0,1] if n==14 else [0]):
        for skip in ([0,1] if n==15 else [0]):
            X=[c(2*j+parity) for j in range(skip,n//2+1-parity)]
            for sign in (1,-1):
                A=X[::sign]
                for omit in range(len(A)):
                    J=A[:omit]+A[omit+1:]
                    for indices in combinations(range(7),len(A)-1):
                        Y=[palette[i] for i in indices]
                        num=sub(Y[1],Y[0])
                        den=sub(J[0],J[1])
                        assert not zero(den)
                        if all(zero(add(mul(sub(one,y),mul(den,den)),mul(num,num),
                                        mul(sub([0]*N,x),mul(num,den)))) for x,y in zip(J,Y)):
                            assert zero(sub(num,den)) or zero(add(num,den)),(n,parity,skip,sign,omit,indices)
                            valid.append((n,parity,skip,sign,omit,1 if zero(sub(num,den)) else -1))
    return valid
v=sum((test(n) for n in (13,14,15)),[])

assert len(v)==11 and all(p==0 and (u==1 or n==14) for n,p,k,s,j,u in v)
print('Survivors',v)
