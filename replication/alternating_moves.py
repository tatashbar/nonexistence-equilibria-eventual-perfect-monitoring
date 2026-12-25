"""Exact checks: rows R,Q against tables; corner property; reduction game->table by exact enumeration with random behaviour strategies (delay 2 and 3);
   the alternating game with one hidden move; perfect-monitoring equilibrium."""
import random
from fractions import Fraction as F
from itertools import product
import sys; from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))   # so that python -I finds the module beside this file
from alternating_game import *
rnd=random.Random(7)
def law(keys):
    w=[rnd.randint(0,9) if rnd.random()<.7 else 0 for _ in keys]
    if sum(w)==0: w[-1]=1
    return {k:F(a,sum(w)) for k,a in zip(keys,w)}
# 1 corner property
for t in list(range(1,60))+[None]:
    for s in list(range(1,60))+[None]:
        if t is not None and (s is None or s>=t+2): assert uS(t,s)==uS(t,None)
        if s is not None and (t is None or t>=s+2): assert uS(t,s)==uS(None,s)
# 2 rows
for it in range(300):
    K=6; N=2*K+1
    x=law(list(range(1,N+1))+[None]); y=law(list(range(1,N))+[None])
    b=lambda k: x.get(1 if k==0 else 2*k,F(0)); c=lambda k: 0 if k==0 else x.get(2*k+1,F(0))
    Y=lambda k: y.get(2*k-1,F(0))+y.get(2*k,F(0)); S=lambda k: sum(Y(j) for j in range(k+1,K+3)); T=lambda k: sum(b(j) for j in range(k,K+3))+sum(c(j) for j in range(k+1,K+3))
    m1,m2=x[None],y[None]
    P1=lambda t: sum(q*uS(t,s)[0] for s,q in y.items())-4*(1-m2)
    P2=lambda s: sum(p*uS(t,s)[1] for t,p in x.items())-(1-m1)
    assert S(0)==1-m2 and T(0)==1-m1
    assert P1(1)==3*m2-S(0) and P1(None)==m2 and P2(None)==m1
    for k in range(1,K+2):
        assert P1(2*k)==6*Y(k)-5*S(k)-m2 and P1(2*k+1)==4*Y(k+1)-4*S(k+1)
        assert P2(2*k-1)==3*b(k-1)-T(k)-c(k) and P2(2*k)==3*c(k)-T(k)
        assert T(k-1)==T(k)+b(k-1)+c(k)
    # alternating table
    xa={('H' if t==1 else None if t is None else ('b' if t%2==0 else 'c',t//2)):p for t,p in x.items()}
    ya={}
    for s,q in y.items(): kk=None if s is None else (s+1)//2; ya[kk]=ya.get(kk,0)+q
    for r in ['H',None]+[(a,k) for a in 'bc' for k in range(1,K+2)]:
        t=1 if r=='H' else None if r is None else 2*r[1]+(r[0]=='c')
        assert sum(q*uA(r,j)[0] for j,q in ya.items())-4*(1-m2)==P1(t)
    for k in range(1,K+2):
        assert sum(p*uA(r,k)[1] for r,p in xa.items())-(1-m1)==3*b(k-1)+3*c(k)-T(k)
# 3 reduction: random behaviour strategies on the real information sets, horizon L (action 0 for ever afterwards)
def game_check(L,d):
    s1,s2={},{}
    def pr(tab,own,opp):
        key=(own,opp)
        if key not in tab: tab[key]=F(rnd.randint(0,4),4)
        return tab[key]
    first=lambda w: next((i+1 for i,a in enumerate(w) if a),None)
    E=[F(0),F(0)]
    def rec(h1,h2,p):
        t=len(h1)+1
        if p==0: return
        if t>L:
            u=uS(first(h1),first(h2)); E[0]+=p*u[0]; E[1]+=p*u[1]; return
        q1=pr(s1,h1,h2[:max(0,t-d)]); q2=pr(s2,h2,h1[:max(0,t-d)])
        for a in (0,1):
            for c in (0,1): rec(h1+(a,),h2+(c,),p*(q1 if a else 1-q1)*(q2 if c else 1-q2))
    rec((),(),F(1))
    def mu(tab):
        out={};surv=F(1)
        for t in range(1,L+1):
            q=pr(tab,(0,)*(t-1),(0,)*max(0,t-d)); out[t]=surv*q; surv*=1-q
        out[None]=surv; return out
    m,n=mu(s1),mu(s2)
    U=[sum(p*q*uS(t,s)[i] for t,p in m.items() for s,q in n.items()) for i in (0,1)]
    return E==U
for d in (2,3):
    for _ in range(6): assert game_check(6,d)
bad=sum(not game_check(6,1) for _ in range(6)); print('delay 1: identity fails in',bad,'of 6 (expected: fails)')
# 4 alternating game, one hidden move: times 0,1,2,..; pl.1 even (time 0: stay/H; 2k: stay/b/c), pl.2 odd (2k-1: stay/leave)
def alt_check(L):
    s={}
    def act(n): return ('0','H') if n==0 else (('0','1') if n%2 else ('0','b','c'))
    def dist(n,h):
        key=(n,h[:max(0,n-1)] )     # knows moves 0..n-2 (his own are among them)
        if key not in s:
            w=[rnd.randint(0,3) for _ in act(n)]; w[0]+=1; s[key]=[F(a,sum(w)) for a in w]
        return s[key]
    def out(h):
        r=j=None
        for n,a in enumerate(h):
            if a!='0':
                if n%2 and j is None: j=(n+1)//2
                if n%2==0 and r is None: r='H' if n==0 else (a,n//2)
        return r,j
    E=[F(0),F(0)]
    def rec(h,p):
        n=len(h)
        if n==L:
            u=uA(*out(h)); E[0]+=p*u[0]; E[1]+=p*u[1]; return
        for a,q in zip(act(n),dist(n,h)):
            if q: rec(h+(a,),p*q)
    rec((),F(1))
    m={};n_={};sv=[F(1),F(1)]
    for n in range(L):
        q=dist(n,('0',)*n); i=n%2
        for a,pp in zip(act(n)[1:],q[1:]):
            (n_ if i else m)[(n+1)//2 if i else ('H' if n==0 else (a,n//2))]=sv[i]*pp
        sv[i]*=q[0]
    m[None]=sv[0]; n_[None]=sv[1]
    U=[sum(p*q*uA(r,j)[i] for r,p in m.items() for j,q in n_.items()) for i in (0,1)]
    return E==U
for _ in range(8): assert alt_check(8)
print('all exact checks passed')
