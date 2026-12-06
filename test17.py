from long_pairs import enum,setups,check,ids,combinations,lru_cache
def sat17(m,e,tau,clean):
    M=range(17)
    F=(1<<17)-1
    N=[0]*17
    for i,j in e:
        N[i]|=1<<j;N[j]|=1<<i
    solver,u=check(m,e,tau,17,clean)
    if not solver.solve():return solver,u
    def indeps(G,limit):
        def walk(a,t):
            if a.bit_count()+t.bit_count()<limit:return
            if not a:yield t;return
            bit=a&-a;b=bit.bit_length()-1
            yield from walk(a^bit,t)
            yield from walk(a&~(bit|G[b]),t|bit)
        yield from walk(F,0)
    @lru_cache(None)
    def has8(a):
        if a.bit_count()<8:return False
        return keep8(a,8)
    @lru_cache(None)
    def keep8(a,left):
        if not left:return True
        if a.bit_count()<left:return False
        b=a&-a;i=b.bit_length()-1
        return keep8(a&~(b|N[i]),left-1) or keep8(a^b,left)
    for T in set(indep for indep in indeps(N,11) if indep.bit_count()==11):
        for A in combinations(ids(T),8):
            solver.add_clause([u(i,j)for i,j in combinations(A,2)])
    for sub in combinations(M,11):
        T=sum(1<<j for j in sub)
        if has8(T):solver.add_clause([u(i,j)for i,j in combinations(sub,2)])
    for sub in combinations(M,13):solver.add_clause([u(i,j)for i,j in combinations(sub,2)])
    return solver,u

def graphs(tau,m):
    for e in enum(m,tau,17):
        info=setups(m,e,tau,17)
        if info is not None:yield e,info

if __name__=='__main__':
 import sys
 tau,m=map(int,sys.argv[1:3])
 clean=len(sys.argv)>3 and sys.argv[3]=='clean'
 assert 2*tau-1<=m<=13 and (not clean or m==11)
 candidates=[]
 total=0
 for idx,(e,info) in enumerate(graphs(tau,m)):
    total+=1
    solver,u=sat17(m,e,tau,clean)
    if solver.solve():candidates.append(idx)
    solver.delete()
 print(tau,m,clean,total,len(candidates),candidates)
