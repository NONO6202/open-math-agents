import sys
pivot=int(sys.argv[1]) if len(sys.argv)>1 else 0
assert pivot in (0,12,13)
from core_ext import data, matrix, search, mod
from itertools import combinations,product
P=data('L9','3a7bb14d49d597d6a7a6824e99582a7acf3008ac24f8557e169463875c65b49d')['patterns']
S=data('solutions9','0e7088ce81a0f313a44b77cfcf09688c2b7ada618068b8e285f4e265a596feb2')['by_pattern']
assert len(P)==len(S)==635
V=range(9)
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
    L=list(map(pol,values))
    budget=(7 if pivot else 8)-len(L)
    need=9-2*budget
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
    assert (len(F),len(chosen))==((0,3 if pivot else 15) if index==520 else (4,12 if pivot else 84))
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
       generics.add(tuple(normalize(z,2*h) for z in R))
       continue
      for y in new[:budget+1]:
       for w in orig:add(y-w)
      for y,w in combinations(new[:budget+1],2):add(y-w)

    if pivot:
     assert not generics
    elif index==520:
     assert len(generics)==7
    else:
     old={(y,pol(1)) for y in L}
     M=[frozenset(g)-old for g in generics]
     assert len(M)==19 and all(len(s)==3 for s in M) and max(Counter(M).values())==3
     assert len(F)==460
     for (a,b),(c,d) in combinations(set.union(set(),*M)|old,2):add(a*d-b*c)
    total=Counter();cand=0
    for j,f in enumerate(sorted(F,key=lambda h:(h.degree(),h.all_coeffs()))):
     sol={'f':list(map(str,reversed(f.all_coeffs()))),'lengths':[[str(t.rem(f).nth(i))for i in range(f.degree())] for t in L]}
     n,c=search(P[index],sol,rootmod,pivot=pivot)
     total+=c;cand+=n
     if j%20==0:print(j,cand,total,flush=True)
    print('passed',len(F),cand,total)

    return len(F),cand,total

def fixed(s):
 total=Counter();points=0
 for i,group in enumerate(S):
  if max(P[i])==s-1:
   for sol in group.get('solutions',[]):
    m,c=search(P[i],sol,pivot=pivot)
    total+=c;points+=m
 print('fixed',s,points,total,flush=True)
 return points,total

assert {i for i,g in enumerate(S) if 'solutions' not in g}=={124,520}
assert min(map(max,P))==3
if pivot==12:
 from twelve_ext import seen,square
 assert sum(fixed(i)[1].total()for i in (4,5,6))==4861
 assert flexible(520,[4,(x-1)**2,(x+1)**2,x*x+3,3*x*x+1,4*x*x])[2].total()==4
 assert flexible(124,[x*x+3,x*x+6*x+21,x*x+6*x+9,12,x*x+12*x+39])[2].total()==4
 assert len(seen)==264
 square()
 print('Verified 264 reduced classes and the square lattice')
elif pivot==13:
 assert fixed(4)==(74,{'covered':1})
 assert fixed(5)==(405,{'covered':87})
 assert fixed(6)==(3622,{'covered':1897})
 assert flexible(520,[4,(x-1)**2,(x+1)**2,x*x+3,3*x*x+1,4*x*x])==(207,41,{})
 assert flexible(124,[x*x+3,x*x+6*x+21,x*x+6*x+9,12,x*x+12*x+39])==(383,150,{})
else:
 assert fixed(4)==(387,{(17,4):236,(17,5):169,(18,4):8,(18,5):72,(19,5):7})
 assert fixed(5)==(1187,{(17,4):4766,(17,5):2749,(18,4):239,(18,5):1251,(19,5):131})
 assert fixed(6)==(10263,{(17,4):20233,(17,5):9215,(18,5):4706,(18,4):1201,(19,5):527})
 assert flexible(520,[4,(x-1)**2,(x+1)**2,x*x+3,3*x*x+1,4*x*x])==(483,3525,{(17,4):18,(18,5):2})
 assert flexible(124,[x*x+3,x*x+6*x+21,x*x+6*x+9,12,x*x+12*x+39])==(492,9390,{(17,4):24,(17,5):12,(18,5):4})
