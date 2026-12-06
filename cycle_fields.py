"""Exact cubic relations and field extensions for diameter cycles."""
from itertools import combinations,combinations_with_replacement
import flint,math
def profile(W):
 if W=='128998211289982128998128991289128121':return 4,0,'regular'
 if W in ('135995421489984245995135991489245131','125995431489984345995125991489345121',
          '138998522589983234994138992589234132','138998422489983235995138992489235132'):
    return 7,0,'flexible'
 n=9;s=''.join(sorted(set(W)));q=len(s)
 ctx=flint.fmpz_mpoly_ctx.get(tuple('abcdefghi'[:q]))
 X=ctx.gens();L={z:sum(X[:i+1]) for i,z in enumerate(s)}
 D={p:L[x] for p,x in zip(combinations(range(n),2),W)}
 def d(i,j):return D[min(i,j),max(i,j)]if i!=j else 0
 def g(i,j):return d(0,i)+d(0,j)-d(i,j)
 T=list(combinations(range(1,n),3));R={}
 for (a,b,c),(i,j,k) in combinations_with_replacement(T,2):
    H=g(a,i)*(g(b,j)*g(c,k)-g(b,k)*g(c,j))-g(a,j)*(g(b,i)*g(c,k)-g(b,k)*g(c,i))+g(a,k)*(g(b,i)*g(c,j)-g(b,j)*g(c,i))
    if H:R[str(H)]=H
 cols=sorted((sum(X)**3).to_dict())
 rows=[f.to_dict() for f in R.values()]
 A=flint.fmpz_mat([[f.get(t,0)for t in cols]for f in rows])
 M,r=A.nullspace()
 K=flint.fmpz_mat([[M[i,j]for j in range(r)]for i in range(len(cols))])
 def proj(f):
    P=f.to_dict()
    return list(flint.fmpz_mat([[P.get(c,0) for c in cols]])*K)
 def ker(T):
    N,r0=T.nullspace()
    if not r0:return flint.fmpz_mat(T.ncols(),0)
    c=[math.gcd(*(int(N[i,j])for i in range(T.ncols())))for j in range(r0)]
    return flint.fmpz_mat([[N[i,j]//c[j]for j in range(r0)]for i in range(T.ncols())])
 def update(Ts):
    nonlocal K,r
    for Q in Ts:
        M=ker(Q.transpose())
        if not M.ncols():continue
        for T in Ts:
            J=M.transpose()*T
            if J.is_zero():continue
            K=K*ker(J);r=K.ncols()
            return True
    return False
 Z=[x*y for i,x in enumerate(X)for y in X[i:]]
 def coeffs(P):return flint.fmpz_mat([proj(t) for t in P])
 HH=[4*d(i,j)*d(i,k)-(d(i,j)+d(i,k)-d(j,k))**2 for i,j,k in combinations(range(n),3)]
 for _ in range(r+1):
    if not r:return q,r,'sat'
    if update([coeffs([x*z for z in Z])for x in X]):continue
    U=[coeffs([x*z for x in X])for z in Z]
    for h in HH:
        M=ker(coeffs([h*x for x in X]).transpose())
        if not M.ncols():continue
        for T in U:
            J=M.transpose()*T
            if J.is_zero():continue
            K=K*ker(J);r=K.ncols();break
        else:continue
        break
    else:break
 seen=set()
 def bad(v):
    g=math.gcd(*v)
    if not g:return True
    u=tuple(int(x)//g for x in v)
    if tuple(-x for x in u)in seen:return True
    seen.add(u)
    return False
 if not r or any(bad([K[i,j]for j in range(r)])for i in range(len(cols))):return q,r,'sign'
 for i,j,k in combinations(range(n),3):
    h=4*d(i,j)*d(i,k)-(d(i,j)+d(i,k)-d(j,k))**2
    for x in X:
        if bad(proj(x*h)):return q,r,'area'
 import sympy as sp
 def sm(t):return sp.Matrix(t.nrows(),t.ncols(),[int(v) for v in t])
 T=[sm(coeffs([x*z for z in Z]))for x in X]
 A=sum(T,sp.zeros(*T[0].shape))
 piv=A.T.rref()[1]
 assert len(piv)==r,W
 inv=A[list(piv),:].inv()
 ops=[inv*B[list(piv),:] for B in T]
 P=sum(((i+1)*B for i,B in enumerate(ops)),sp.zeros(r,r))
 f=P.charpoly().as_poly()
 assert q>=6 and f.gcd(f.diff()).degree()==0, W
 B=sp.Matrix.hstack(*[(P**i).reshape(r*r,1)for i in range(r)])
 lengths=[]
 op=sp.zeros(r,r)
 for M0 in ops:
    op+=M0
    cf=B.gauss_jordan_solve(op.reshape(r*r,1))[0]
    lengths.append(sp.Poly.from_list(list(cf)[::-1],f.gen,domain=sp.QQ))
 from core_ext import search
 pat=[s.index(c)for c in W]
 results=[]
 for g,_ in sp.factor_list(f)[1]:
    g=g.monic()
    polys=[a.rem(g) for a in lengths]
    if any(not a for a in polys) or len(set(polys))<q:continue
    diffs=[polys[0]]+[b-a for a,b in zip(polys,polys[1:])]
    viable=False
    for (lo,hi),mult in g.intervals(eps=sp.Rational(1,10**14)):
        if all(p.eval(lo)>0 or p.eval(hi)>0 or lo<hi and p.count_roots(lo,hi) for p in diffs):viable=True
    if not viable:continue
    sol={'f':[str(a)for a in g.all_coeffs()[::-1]],'lengths':[[str(a.nth(i))for i in range(g.degree())]for a in polys]}
    results.append((g.degree(),search(pat,sol,order19=True)))
 return q,r,results

if __name__=='__main__':
 import sys
 from collections import Counter
 checks=Counter()
 for line in sys.stdin:
    if not line.startswith('LEAF '):continue
    W=line.split()[1]
    q,r,out=profile(W)
    checks[q,out if isinstance(out,str) else 'fields']+=1
    print(W,q,r,out,flush=True)
 assert checks
 print(checks)
