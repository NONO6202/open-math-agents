"""Regular and threefold symmetric nine-cycle extensions."""
from flint import fmpz_poly as Poly
from itertools import combinations
t=Poly([0,1]);o=Poly([1]);z=Poly([])
def add(A,B):return A[0]+B[0],A[1]+B[1]
def sub(A,B):return A[0]-B[0],A[1]-B[1]
def dot(A,B):return A[0]*B[0]+3*A[1]*B[1]
def mul(A,B):return A[0]*B[0]-3*A[1]*B[1],A[1]*B[0]+A[0]*B[1]
def half(P):return tuple(v//2 for v in P)
den=1+3*t*t
u=1-3*t*t
turns=[(4*den,z),(-4*u,8*t),mul((2*o,-2*o),(u,2*t))]
P=[None]*9;v=(z,z)
for i in range(9):
 P[4*i%9]=v;v=add(v,turns[i%3])
 if i%3==2:turns=[half(mul((-o,o),a)) for a in turns]
assert v==(z,z)
V=range(9)
def d(i,j):
 h=sub(P[i],P[j]);return dot(h,h)
E=list(combinations(V,2))
L=[]
for e in E:
 if d(*e) not in L:L.append(d(*e))
assert len(L)==7 and all(d(i,(i+4)%9)==(4*den)**2 for i in V)
U=d(0,3);D=d(0,4)
def find(a,b,c,T):
 e=sub(P[b],P[a]);N=-3*e[1],e[0];f=d(b,c)-d(a,c);h=d(a,b)
 H=4*h*T-f*f
 R=[(h*(T+d(c,i))+f*dot(e,sub(P[c],P[i])),dot(N,sub(P[c],P[i])))for i in V]
 def norm(x,y):
    j=x[0]-y[0];k=x[1]-y[1]
    return 3*j*j-k*k*H
 hit=[]
 for x in R:
    p=o
    for l in L:p*=norm(x,(h*l,z))
    hit.append(p)
 out=None
 for i,j,k in combinations(V,3):
    p=hit[i]*hit[j]*hit[k]*norm(R[i],R[j])*norm(R[i],R[k])*norm(R[j],R[k])
    if not p:continue
    out=p if out is None else out.gcd(p)
 assert out is not None,(a,b,c)
 return {tuple(p.coeffs())for p,r in out.factor()[1] if p.degree()>0}

import sympy as s
from core_ext import search
y=s.Symbol('y')
def sp(p):return s.Poly.from_list(list(map(int,p))[::-1],y,domain=s.QQ)
def flexible():
 pat=[L.index(d(*p))for p in E];F=set()
 for a,b in E:
    if d(a,b)==U:
        assert any(i not in (a,b) and d(i,a)==U and d(i,b)==U for i in V)
    else:F.update(find(a,b,a,U))
 for i in V:F.update(find((i-8)%9,(i+8)%9,i,D))
 assert len(F)==28
 cases=set()
 for w in sorted(F):
    g=sp(w).monic()
    polys=[sp(v.coeffs()).rem(g)for v in L]
    if any(not a for a in polys)or len(set(polys))<7:continue
    for order in ([0,5,1,4,6,2,3],[0,5,1,6,4,2,3]):
        diffs=[polys[order[0]]]+[polys[b]-polys[a]for a,b in zip(order,order[1:])]
        for (lo,hi),_ in g.intervals(eps=s.Rational(1,10**14)):
            if hi<=0 or lo>=1:continue
            if all(p.eval(lo)>0 or p.eval(hi)>0 or lo<hi and p.count_roots(lo,hi)for p in diffs):
                cases.add(tuple(w))
 assert cases=={(-1,6,9)}
 for w in sorted(cases):
    g=sp(w).monic()
    polys=[sp(v.coeffs()).rem(g)for v in L]
    sol={'f':[str(a)for a in g.all_coeffs()[::-1]],'lengths':[[str(a.nth(i))for i in range(g.degree())]for a in polys]}
    print(w,search(pat,sol,order19=True),flush=True)

def regular():
 r=s.Symbol("r")
 
 for mode,c in [('corner',2/r-r),('leaf',(1-r)**2-2)]:
  p=s.together(c**3-3*c-1).as_numer_denom()[0]
  for f,k in s.factor_list(p,r)[1]:
     g=s.Poly(f,r,domain=s.QQ).monic()
     assert g.degree()==6 and k==1
     def red(a):
         n,d=s.together(a).as_numer_denom()
         return (s.Poly(n,r,domain=s.QQ)*s.invert(s.Poly(d,r,domain=s.QQ),g)).rem(g)
     A=[2,red(c*c-2).as_expr()]
     for i in range(3):A.append(red(A[1]*A[-1]-A[-2]).as_expr())
     pat=[];L=[]
     for i,j in combinations(range(10),2):
         val=red(2-A[min(j-i,9-j+i)] if j!=9 else 1+r*r-r*A[min(i,9-i)])
         if val not in L:L.append(val)
         pat.append(L.index(val))
     sol={'f':[str(a) for a in g.all_coeffs()[::-1]],'lengths':[[str(a.nth(i))for i in range(g.degree())]for a in L]}
     print(len(L),search(pat,sol,order19=True),flush=True)

if __name__=='__main__':
 regular()
 flexible()
