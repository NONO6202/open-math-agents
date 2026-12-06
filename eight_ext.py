from core_ext import mod,search,data,matrix
from sympy import symbols,solve
import re
P=data('L8','c0f18561de78660a488a6899d267d9ab01cdf6da5c2fe78eddcb8f4b7748fc93')['patterns']
S=data('solutions8','bdd363c96fbb1bd31113872c99b0502d9dafb2b0626e8a526eb594bdd77a9738')['by_pattern']
assert len(P)==len(S)==1565
from itertools import combinations,product
V=range(8)
triples=list(combinations(V,3))
from sympy import Poly,QQ,Symbol,gcd
from functools import lru_cache
x=Symbol('x')
def pol(s):return Poly(s,x,domain=QQ)
from sympy import nextprime
import warnings
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore',category=SymPyDeprecationWarning)

def rootmod(f):
 p=10**8
 for _ in range(160):
  p=int(nextprime(p))
  w=Poly.from_list([mod(q,p) for q in reversed(f)],gens=x,modulus=p)
  roots=w.ground_roots()
  if roots:return p,int(next(iter(roots)))%p
 raise ValueError(f)


from collections import Counter
def normalize(v,h):
 z=gcd(v,h);a=v.exquo(z);b=h.exquo(z)
 return a.mul_ground(1/b.LC()),b.monic()

def flexible(index,values):
    L=values
    budget=7-len(L)
    need=8-2*budget
    D=matrix(P[index],L)
    def cof(T):
     i,j,l=T;a=D[i][j];b=D[i][l];c=a+b-D[j][l]
     return a,b,c,4*a*b-c*c
    @lru_cache(None)
    def factors(v):
     return frozenset(z.monic() for z,e in v.factor_list()[1])
    ban=set()
    for a in L:ban.update(factors(a))
    for a,b in combinations(L,2):ban.update(factors(a-b))
    F=set()
    def add(v):
     if v:F.update(factors(v)-ban)
    good=[]
    for T in triples:
     h=cof(T)[-1]
     if h:
      add(h);good.append(T)
    todo=set(combinations(V,need));hits={T:{row for row in todo if set(T)<=set(row)} for T in good}
    chosen=[]
    while todo:
     T=max(good,key=lambda T:len(hits[T]&todo))
     if not hits[T]&todo:break
     chosen.append(T);todo-=hits[T]
    print('base',len(F),len(chosen),len(todo),flush=True)
    assert not todo

    generics=set()
    for T in good:
     i,j,l=T;a,b,c,h=cof(T)
     for r,s,u in ([(pol(0),)*3]+(list(product(L,repeat=3))if T in chosen else [])):
      g=a+r-s;v=b+r-u
      X=2*b*g-c*v;Y=2*a*v-c*g
      rr=X*g+Y*v
      if r and rr!=2*h*r:
       add(rr-2*h*r);continue
      R=[rr+2*h*D[i][w]-2*X*(a+D[i][w]-D[j][w])-2*Y*(b+D[i][w]-D[l][w]) for w in V]
      if any(not z for z in R):continue
      orig={2*h*y for y in L}; new=[]
      for y in R:
       if y not in orig and y not in new:new.append(y)
      if len(new)<=budget:
       if len(new)==budget:generics.add(tuple(normalize(z,2*h) for z in R))
       continue
      for y in new[:budget+1]:
       for w in orig:add(y-w)
      for y,w in combinations(new[:budget+1],2):add(y-w)


    old={(y,pol(1)) for y in L}
    M=[frozenset(g)-old for g in generics]
    for (a,b),(c,d) in combinations(set.union(set(),*M)|old,2):add(a*d-b*c)
    print('RESULT',index,len(F),len(M),Counter(M).most_common(1)[0][1] if M else 0,flush=True)
    assert max(Counter(M).values(),default=0)<=2
    return F
def params(ind):
    g=S[ind]['basis']
    assert all(re.fullmatch('[0-9x +*/-]+',s)for s in g)
    X=symbols('x0:6')
    A=[Poly(s,*X,domain=QQ).as_expr()for s in g]
    C=next(q for q in A if q.as_poly().total_degree()==2)
    u,v=sorted(C.free_symbols,key=str)
    L=[1]+[next((z for q in A if q!=C and w in q.free_symbols for z in solve(q,w)),w) if w not in (u,v) else w for w in X[1:max(P[ind])+1]]
    assert all(not q.subs(dict(zip(X,L))).expand() for q in A if q!=C)
    assert C.as_poly(u,v,domain=QQ).is_irreducible
    base=next((a,b)for k in range(0,50) for b in [k,-k] for a in solve(C.subs(v,b),u) if a.is_Rational)
    a,b=base
    t=symbols('t')
    cp=Poly(C.subs({u:a+t,v:b+t*x}),t)
    den=cp.nth(2)
    out=[pol((den*z).subs({u:a-cp.nth(1)/den,v:b-x*cp.nth(1)/den}).cancel()) for z in L]
    assert max(z.degree() for z in out)<=2
    return out,[z.nth(2) for z in out]

fixed=Counter();count=0
for i,g in enumerate(S):
    for sol in g.get('solutions',[]):
        n,c=search(P[i],sol,force_bis=max(P[i])<5)
        count+=n;fixed+=c
print('fixed',count,fixed,flush=True)
assert count==9990 and fixed=={'covered':2323,'grid':10,'witness12':5035,'witness11':5969,'tested11':3413}
num=points=covered=grid=wit=0
all_counts=Counter()
for i,g in enumerate(S):
    if 'basis' not in g:continue
    L,inf=params(i)
    F=flexible(i,L)
    total=Counter();cnt=0
    if len(set(inf))==len(L) and 0 not in inf:
        n,c=search(P[i],{'f':None,'lengths':list(map(str,inf))})
        total+=c;cnt+=n
    for f in sorted(F,key=lambda f:(f.degree(),f.all_coeffs())):
        sol={'f':list(map(str,reversed(f.all_coeffs()))),'lengths':[[str(t.rem(f).nth(k)) for k in range(f.degree())] for t in L]}
        n,c=search(P[i],sol,rootmod)
        total+=c;cnt+=n
    print('PASS',i,len(F),cnt,total,flush=True)
    all_counts+=total
    num+=len(F);points+=cnt;covered+=total['covered'];grid+=total['grid'];wit+=total['witness12']
print('families',num,points,all_counts)
assert (num,points,covered,grid,wit)==(4905,13797,96,8,188)
Z=[(u,v) for u in range(4) for v in range(4) if u in (1,2) or v in (1,2)]
L=[1,2,4,5,8,9,10]
pat=[L.index((a-c)**2+(b-d)**2) for (a,b),(c,d) in combinations(Z,2)]
assert search(pat,{'f':None,'lengths':list(map(str,L))})==4
print('square lattice: four candidates')
