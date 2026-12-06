"""Exact extensions of small planar distance sets.
Python 3.10+. Keep assertions enabled. Source tables from g7-v1/seven-distances.
"""
from pathlib import Path
from itertools import combinations,product
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
from hashlib import sha256
from functools import lru_cache
import json
root=Path(__file__).resolve().parent
def data(name,h):
    b=(root/(name+'.json')).read_bytes()
    assert sha256(b).hexdigest()==h
    return json.loads(b)
def mod(q,p):
    return q.numerator*pow(q.denominator,-1,p)%p
def value(a,t,p):
    r=0
    for x in reversed(a):r=(r*t+x)%p
    return r
@lru_cache(None)
def rootmod(f):
    if not f:return 1000000007,0
    for p in range(100003,102000,2):
        if any(p%i==0 for i in range(3,isqrt(p)+1,2)):continue
        a=[mod(x,p) for x in f]
        for t in range(p):
            if not value(a,t,p):return p,t
    raise ValueError(f)
def matrix(pat,L):
    size={28:8,36:9,45:10,55:11,66:12}[len(pat)]
    a=[[0]*size for _ in range(size)]
    for (i,j),c in zip(combinations(range(size),2),pat):a[i][j]=a[j][i]=L[c]
    return a
def search(pat,sol,rootmod=rootmod,force_bis=False,order19=False,pivot=0):
    size={28:8,36:9,45:10,55:11,66:12}[len(pat)]
    assert len(pat)==size*(size-1)//2
    assert not order19 or size in (9,10)
    assert not pivot or size==9
    limit=9 if order19 else (7 if size==8 or pivot else 8)
    goal=19 if order19 else (pivot if pivot else 17)
    V=range(size)
    pairs=list(combinations(V,2))
    triples=list(combinations(V,3))
    f=tuple(map(Q,sol['f'] or ()))
    p,t=rootmod(f)
    # Exact arithmetic in the field of the published squared lengths.
    class A:
        def __init__(self,v):
            self.v=tuple(v) if isinstance(v,(list,tuple)) else (v,)+(0,)*(len(f)-2)
        def __add__(self,b):
            if not isinstance(b,A):b=A(b)
            return A([a+d for a,d in zip(self.v,b.v)])
        __radd__=__add__
        def __neg__(self):return A([-a for a in self.v])
        def __sub__(self,b):return self+(-b)
        def __rsub__(self,b):return b+(-self)
        def __mul__(self,b):
            if not isinstance(b,A):return A([x*b for x in self.v])
            v=[0]*(2*len(self.v)-1)
            for i,x in enumerate(self.v):
                for j,y in enumerate(b.v):v[i+j]+=x*y
            while len(v)>=len(f):
                h=v.pop()
                for i,x in enumerate(f[:-1]):v[len(v)-len(f)+1+i]-=h*x
            return A(v)
        __rmul__=__mul__
        def __eq__(self,b):return not any((self-b).v)
    if f:
        L=[A([Q(x) for x in a]) for a in sol['lengths']]
        M=[value([mod(x,p) for x in a.v],t,p) for a in L]
    else:
        L=list(map(Q,sol['lengths'])); M=[mod(x,p) for x in L]
    D=matrix(pat,L);d=matrix(pat,M)
    assert len(set(M))==len(L) and 0 not in M
    # Homogeneous coordinates of y-i in the basis of j-i, k-i.
    def cof(D,T):
        i,j,l=T; a=D[i][j];b=D[i][l];c=a+b-D[j][l]
        return a,b,c,4*a*b-c*c
    def exact(T,r,s,u):
        i,j,l=T;a,b,c,h=cof(D,T)
        g=a+r-s;v=b+r-u
        X=2*b*g-c*v;Y=2*a*v-c*g
        return (i,j,l,X,Y,h)
    # Record the two numerator coordinates of the actual point in a
    # fixed dual basis, using squared-distance differences.
    def coords(e):
        i,j,l,X,Y,h=e
        def sc(r,w):return D[I][r]+D[I][w]-D[r][w]
        return tuple(h*sc(i,w)+X*(sc(j,w)-sc(i,w))+Y*(sc(l,w)-sc(i,w)) for w in (J,K))+(h,)
    good=[]
    for T in triples:
        h=cof(d,T)[-1]%p
        if h:good.append(T)
        else:
            assert cof(D,T)[-1]==0
    I,J,K=good[0]
    seeds={tuple(d[i]):(i,i,i,0,0,1) for i in V}
    keep={}; old=set(M)
    def record(B,e):
        prev=seeds.get(B) or keep.get(B)
        if prev is not None:
            x,y,h=coords(e);u,v,w=coords(prev)
            assert x*w==u*h and y*w==v*h,(pat,p,B)
        else:keep[B]=e
    def sweep(T,choices):
        i,j,l=T;a,b,c,h=cof(d,T); inv=pow(h,-1,p)
        U=[(a+d[i][v]-d[j][v])%p for v in V]
        W=[(b+d[i][v]-d[l][v])%p for v in V]
        for r,s,u,rule in choices:
            g=a+r-s;v=b+r-u
            X=(2*b*g-c*v)*inv%p;Y=(2*a*v-c*g)*inv%p
            R=(X*g+Y*v)*pow2%p
            if rule is not None and R!=r:continue
            B=tuple((R+d[i][w]-X*U[w]-Y*W[w])%p for w in V)
            if len(set(B)-old)>limit-len(L):continue
            record(B,exact(T,*(rule if rule is not None else (0,0,0))))
    pow2=pow(2,-1,p)
    for T in good:sweep(T,[(0,0,0,None)])
    need=size-2*(limit-len(L))
    use_bis=need==1 or (order19 and need<=2) or ((size==8 or order19 or pivot) and (force_bis or any(
        not any(set(T)<=set(row) for T in good) for row in combinations(V,need))))
    if use_bis:
        from sympy.ntheory import sqrt_mod
        N=next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)
        for B,e in list(keep.items()):
            if old.intersection(B):
                i,j,l,X,Y,h=e
                a,b,c,_=cof(D,(i,j,l))
                for w in V:
                    if B[w] in old:
                        assert X*a+Y*b+2*h*(D[i][w]-L[M.index(B[w])])==2*X*(a+D[i][w]-D[j][w])+2*Y*(b+D[i][w]-D[l][w])
                del keep[B]
        def form(i,j,k,r):
            b=D[i][j];A=D[k][j]-D[k][i]
            C=[D[w][i]-D[w][j]+A for w in V]
            m=next(w for w in V if 4*b*D[k][w]!=C[w]*C[w])
            Z=4*b*D[k][m]-C[m]*C[m]
            U=[(2*b*(r+D[k][w])-A*C[w])*Z for w in V]
            W=[C[w]*C[m]-2*b*(D[k][w]+D[k][m]-D[w][m]) for w in V]
            return U,W,2*b*Z,(4*b*r-A*A)*Z
        def red(v):
            if isinstance(v,A):return value([mod(x,p) for x in v.v],t,p)
            return mod(v,p)
        for (i,j),k,r in product(pairs,V,L):
            b=d[i][j];aa=d[k][j]-d[k][i];rr=red(r)
            cc=[d[w][i]-d[w][j]+aa for w in V]
            m=next(w for w in V if (4*b*d[k][w]-cc[w]*cc[w])%p)
            zz=(4*b*d[k][m]-cc[m]*cc[m])%p
            u0=[(2*b*(rr+d[k][w])-aa*cc[w])*zz%p for w in V]
            w0=[(cc[w]*cc[m]-2*b*(d[k][w]+d[k][m]-d[w][m]))%p for w in V]
            inv=pow(2*b*zz,-1,p);g=(4*b*rr-aa*aa)*zz%p
            z=sqrt_mod(g,p)
            s,t1=(int(z),0) if z is not None else (0,int(sqrt_mod(g*pow(N,-1,p)%p,p)))
            for sign in (-1,1):
                B=tuple((u+sign*w*s)*inv%p+p*((sign*w*t1*inv)%p) for u,w in zip(u0,w0))
                if len(set(B)-old)>limit-len(L):continue
                U,W,B0,G=form(i,j,k,r)
                assert g or G==0
                def check(u,w):
                    assert u*u==w*w*G
                    if not g or not red(w):assert u==0 and (w==0 or G==0)
                for v in V:
                    if B[v] in old or not B[v]:
                        check(U[v]-B0*(L[M.index(B[v])] if B[v] else 0),W[v])
                if 0 in B:continue
                for v,w in pairs:
                    if B[v]==B[w]:check(U[v]-U[w],W[v]-W[w])
                keep[B]=None
        todo=set()
    else:
        todo=set(combinations(V,need))
    masks={T:{r for r in todo if set(T).issubset(r)} for T in good}
    tests=[(M[a],M[b],M[c],(L[a],L[b],L[c]))for a,b,c in product(range(len(M)),repeat=3)]
    while todo:
        T=max(good,key=lambda T:len(masks[T]&todo))
        hit=masks[T]&todo
        if not hit:break
        todo-=hit;sweep(T,tests)
    if size in (8,11,12):assert not todo
    for row in todo:
        if need==3:
            i,j,l=row
            from sympy.ntheory import sqrt_mod
            b=d[i][j];iv=pow(2*b,-1,p)
            U=[(b+d[i][w]-d[j][w])*iv%p for w in V]
            H=[(d[i][w]-b*U[w]**2)%p for w in V]
            o=next(w for w in V if H[w]);h=H[o]
            for r,s in product(M,repeat=2):
                u=(b+r-s)*iv%p;g=(r-b*u*u)%p
                if (g+b*(u-U[l])**2)%p not in old:continue
                roots=sqrt_mod(g*h,p,all_roots=True)
                for root in roots or [None]:
                    C=[((r+d[i][w]-2*b*u*U[w])%p,((d[w][o]-d[i][w]-d[i][o]+2*b*U[w]*U[o])*pow(h,-1,p))%p) for w in V]
                    if root is not None:C=[((a+c*int(root))%p,0)for a,c in C]
                    if len(set(C)-{(v,0) for v in old})>3:continue
                    if len({C[w] for w in V if H[w]})>3:continue
                    if root is not None:
                        found=False
                        for w in V:
                            if not H[w] or C[w][0] not in old:continue
                            t0=C[w][0];T=(i,j,w)
                            rr,ss,tt=[L[M.index(q)]for q in (r,s,t0)]
                            a0,b0,c0,h0=cof(D,T)
                            g0=a0+rr-ss;v0=b0+rr-tt
                            _,_,_,X,Y,_=exact(T,rr,ss,tt)
                            if X*g0+Y*v0==2*h0*rr and (root or 4*D[i][j]*rr==(D[i][j]+rr-ss)*(D[i][j]+rr-ss)):
                                found=True;break
                        if found:continue
                    if f: raise ValueError(('field',pat,row,r,s,root))
                    rr,ss=L[M.index(r)],L[M.index(s)]
                    bb=D[i][j];uu=(bb+rr-ss)/(2*bb);gg=rr-bb*uu*uu
                    if gg<0:continue
                    vv=(bb+D[i][o]-D[j][o])/(2*bb);hh=D[i][o]-bb*vv*vv
                    t0=Q(isqrt((gg*hh).numerator),isqrt((gg*hh).denominator))
                    assert t0*t0==gg*hh
                    for sign in (-1,1):
                        z=rr+D[i][o]-2*bb*uu*vv+sign*2*t0
                        sweep((i,j,o),[(r,s,mod(z,p),(rr,ss,z))])
            continue
        assert len(row)==need and (size==10 or not f)
        if f:
            # Every surviving pair of radii occurs at a seed. The other
            # circle intersection is its reflection in the line of the row.
            i,j=row[:2];b=d[i][j]
            for r,s in product(M,repeat=2):
                u=(b+r-s)*pow(b,-1,p)%p
                if any((r+d[i][w]-(b+d[i][w]-d[j][w])*u*pow2)%p not in M for w in row):continue
                l=next(w for w in V if d[i][w]==r and d[j][w]==s)
                B=tuple((2*(r+d[i][w])-u*(b+d[i][w]-d[j][w])-d[l][w])%p for w in V)
                if len(set(B)-old)<=limit-len(L):
                    record(B,(i,j,l,D[i][j]+D[i][l]-D[j][l],-D[i][j],D[i][j]))
            continue
        i,j=max(combinations(row,2),key=lambda r:D[r[0]][r[1]])
        b=D[i][j]
        def base(r,s):return (b+r-s)/(2*b)
        l=next(x for x in V if x not in row and cof(D,(i,j,x))[-1]!=0)
        v=base(D[i][l],D[j][l]); h=D[i][l]-b*v*v
        for r,s in product(L,repeat=2):
            u=base(r,s);g=r-b*u*u
            if g<0 or any(g+b*(u-base(D[i][w],D[j][w]))**2 not in L for w in row):continue
            w=Q(isqrt((g*h).numerator),isqrt((g*h).denominator))
            assert w*w==g*h
            for sign in (-1,1):
                z=r+D[i][l]-2*b*u*v+sign*2*w
                sweep((i,j,l),[(mod(r,p),mod(s,p),mod(z,p),(r,s,z))])
    # Distances of any two surviving candidates by polarization.
    if size in (11,12):return len(keep)
    if size==8 or pivot:
        # Every extra point must use a missing length.
        for B,e in list(keep.items()):
            if len(set(B)|old)<7:
                if e is None:
                    del keep[B];continue
                i,j,l,X,Y,h=e
                a,b,c,_=cof(D,(i,j,l))
                def num(w):return h*h*D[i][w]-h*(X*(a+D[i][w]-D[j][w])+Y*(b+D[i][w]-D[l][w]))
                for w in V:
                    if B[w] not in old:
                        assert num(w)==num(B.index(B[w]))
                        continue
                    R=X*X*a+Y*Y*b+X*Y*c+h*h*(D[i][w]-L[M.index(B[w])])
                    assert R==h*(X*(a+D[i][w]-D[j][w])+Y*(b+D[i][w]-D[l][w]))
                del keep[B]
    pts=list(keep)
    a,b,c,h=cof(d,(I,J,K));inv=pow(h,-1,p)
    def delta(B,C):
        x=B[I]-B[J]-C[I]+C[J];y=B[I]-B[K]-C[I]+C[K]
        if use_bis:
            u,v=[B[I]//p-B[w]//p-C[I]//p+C[w]//p for w in (J,K)]
            e=(b*(x*x+N*u*u)+a*(y*y+N*v*v)-c*(x*y+N*u*v))*inv%p
            return e+p*((2*b*x*u+2*a*y*v-c*(x*v+y*u))*inv%p)
        return (b*x*x+a*y*y-c*x*y)*inv%p
    edges=[[delta(B,C) for C in pts] for B in pts]
    extra=[set(B)-old for B in pts]
    cnt=Counter()
    def hexagon(taken,hist):
        assert sorted(hist.values())==[3,9,12,12,27,30,36,42]
        unit=max(hist,key=hist.get)
        def D0(i,j):
            if i<j:i,j=j,i
            if i<size:return d[i][j]
            if j<size:return pts[taken[i-size]][j]
            return edges[taken[i-size]][taken[j-size]]
        E=[{j for j in range(19) if i!=j and D0(i,j)==unit} for i in range(19)]
        i,j,l=next((i,j,l) for i in range(19) for j in E[i] for l in E[i]&E[j])
        pos={i:(0,0),j:(1,0),l:(0,1)}
        while len(pos)<19:
            a,b,c,x=next((a,b,c,x) for a in pos for b in E[a]&pos.keys()
                          for c in E[a]&E[b]&pos.keys() for x in (E[a]&E[b])-pos.keys())
            pos[x]=tuple(u+v-w for u,v,w in zip(pos[a],pos[b],pos[c]))
        def norm(u,v):
            x,y=u[0]-v[0],u[1]-v[1]
            return x*x+x*y+y*y
        assert len(set(pos.values()))==19
        assert any(max(norm(x,y) for y in pos.values())==4 for x in pos.values())
    def visit(taken,avail,pal):
        if (size==8 and len(taken) in (3,4,5)) or (pivot and len(taken)==pivot-9):
            assert len(pal)==7
            def D0(i,j):
                if i<j:i,j=j,i
                if i<size:return d[i][j]
                if j<size:return pts[taken[i-size]][j]
                return edges[taken[i-size]][taken[j-size]]
            if pivot:
                if any(len({D0(i,j) for i,j in combinations(B,2)})<=6 for B in combinations(range(pivot),10)):
                    cnt['covered']+=1
                else:
                    assert pivot==12
                    from twelve_ext import verify
                    A=sorted(pal)
                    verify(p,A,[A.index(D0(i,j))for i,j in combinations(range(12),2)])
                    cnt['ext']+=1
                return
            if any(len({D0(i,j) for i,j in combinations(B,2)})<=6
                   for B in combinations(range(8+len(taken)),9)):
                if len(taken)==5:
                    cnt['covered']+=1;return
                cnt['witness12' if len(taken)==4 else 'witness11']+=1
            elif len(taken)==3:
                from mod11 import extend
                A=sorted(pal)
                assert A[-1]<p
                pat11=[A.index(D0(i,j)) for i,j in combinations(range(11),2)]
                assert not extend(p,A,pat11)[1]
                cnt['tested11']+=1
            else:
                assert len(taken)==4
                Z=[(u,v) for u in range(4) for v in range(4) if u in (1,2) or v in (1,2)]
                def N(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2
                order=sorted(Z,key=lambda v:sum((2*x-3)**2 for x in v))
                def fit(ids,key):
                    if len(ids)==12:return True
                    pt=order[len(ids)]
                    for i in range(12):
                        if i in ids:continue
                        h=key.copy()
                        if all(h.setdefault(N(pt,order[l]),D0(i,j))==D0(i,j) for l,j in enumerate(ids)) and len(set(h.values()))==len(h):
                            if fit(ids+[i],h):return True
                    return False
                assert fit([],{})
                cnt['grid']+=1
        if len(taken)>=goal-size:
            n=len(taken)+size
            hist=Counter(d[i][j] for i,j in pairs)
            for q,i in enumerate(taken):
                hist.update(pts[i]);hist.update(edges[i][j] for j in taken[:q])
            assert sum(hist.values())==n*(n-1)//2
            score=sum(v//(n+1) for v in hist.values())
            if order19:
                excess=sum(max(v-20,0)for v in hist.values())-20*(9-len(hist))
                assert excess>9,(excess,sorted(hist.values()))
                cnt[n]+=1
                return
            if n==17 and size==9:
                cap=sum(max(v-20,0)for v in hist.values())-20*(8-len(hist))
                assert cap>9,(cap,sorted(hist.values()))
            cnt[n,score]+=1
            assert n<=19 and score<=5
            if n==19:hexagon(taken,hist)
        for q,i in enumerate(avail):
            if len(taken)+len(avail)-q<(3 if size==8 else goal-size):break
            cur=pal|extra[i]|{edges[i][j] for j in taken}
            if len(cur)>limit:continue
            Y=taken+[i]
            A0=[j for j in avail[q+1:] if len(cur|extra[j]|{edges[j][u]for u in Y})<=limit]
            visit(Y,A0,cur)
    visit([],list(range(len(pts))),old)
    return len(pts),cnt
if __name__=='__main__':
    P=data('L10','39a9595682162a7e9e5ec48d65c6a1f42210856668349bd4ced5fadf8cd6cc3f')['patterns']
    S=data('solutions','0009b7ebf3dce76c4d57d6e4f11688f239736307eed1a6a7b57964b41139b3b6')
    assert len(P)==len(S)==228
    import sys
    large=sys.argv[1:]==['19']
    assert large or not sys.argv[1:]
    total=Counter();m=0
    for i,group in enumerate(S):
        for sol in group:
            n,cnt=search(P[i],sol,order19=large)
            m+=n;total+=cnt
        if i%10==0:print(i,m,total,flush=True)
    if large:assert m==6628 and total=={19:58015}
    else:assert total=={(17,4):7476,(17,5):4656,(18,4):392,(18,5):2326,(19,5):267}
    print('complete',m,total)
