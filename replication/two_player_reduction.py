"""Lemma 3 and Proposition 10 tested exactly on full game trees with random REACTIVE behaviour strategies.
Hazard of leaving depends on everything the player knows; many cells get probability 0 or 1. After stage L nobody moves any more."""
import sys; from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))   # so that python -I finds the module beside this file
from two_player_game import *; import random, itertools
random.seed(7)
def hz():
    r=random.random()
    return F(0) if r<.3 else F(1) if r<.42 else F(random.randint(1,9),10)
class Strat:               # lazily drawn hazard for each information cell
    def __init__(s): s.h={}
    def __call__(s,cell): return s.h.setdefault(cell,hz())
def play(strats,L,d,force=None):
    """exact law of full histories; force={i:None or fixed sequence}: those players are replaced by the fixed sequence"""
    n=len(strats); H={((),)*n:F(1)}
    for t in range(1,L+1):
        G={}
        for h,p in H.items():
            q=[]
            for i in range(n):
                if force and i in force: q.append(F(force[i][t-1])); continue
                q.append(strats[i]((i,h[i],tuple(h[j][:max(0,t-d)] for j in range(n) if j!=i))))
            for a in itertools.product((0,1),repeat=n):
                w=p
                for i in range(n): w*= q[i] if a[i] else 1-q[i]
                if w: 
                    k=tuple(h[i]+(a[i],) for i in range(n)); G[k]=G.get(k,0)+w
        H=G
    return H
first=lambda seq: seq.index(1)+1 if 1 in seq else INF
def marg(H,i):
    m={}
    for h,p in H.items(): m[first(h[i])]=m.get(first(h[i]),0)+p
    return m
def run2(d,L,reps):
    viol=0
    for _ in range(reps):
        s=[Strat(),Strat()]; z=(0,)*L
        H=play(s,L,d); E=[sum(p*u(first(h[0]),first(h[1]))[i] for h,p in H.items()) for i in(0,1)]
        m1=marg(play(s,L,d,{1:z}),0); m2=marg(play(s,L,d,{0:z}),1)
        E0=[sum(p*q*u(t,r)[i] for t,p in m1.items() for r,q in m2.items()) for i in(0,1)]
        viol+= E!=E0
    return viol
print("2 players, exact equality of both payoffs with the product formula:")
for d,L,r in [(2,5,60),(3,5,60)]: v=run2(d,L,r); print("  delay",d,"stages",L,"games",r,"violations",v); assert v==0
v=run2(1,4,60); print("  negative control delay 1: violations",v,"of 60"); assert v>0
ub=lambda t,s:(F(u(t,s)[0]+1,11),F(u(t,s)[1],4))
def run3(reps,L,d):
    worst=[F(0),F(0)]; small=0
    for _ in range(reps):
        s=[Strat(),Strat(),Strat()]
        if random.random()<.6:                     # make the dummy rarely move
            class D(Strat):
                def __call__(self,c): return self.h.setdefault(c,random.choice([F(0),F(0),F(1,20),F(1,7)]))
            s[2]=D()
        z0=(0,)*L; H=play(s,L,d)
        q=sum(p for h,p in H.items() if 1 in h[2])
        E=[sum(p*ub(first(h[0]),first(h[1]))[i] for h,p in H.items()) for i in(0,1)]
        lawz={}
        for h,p in play(s,L,d,{0:z0,1:z0}).items(): lawz[h[2]]=lawz.get(h[2],0)+p
        A={zz:marg(play(s,L,d,{1:z0,2:zz}),0) for zz in set(lawz)|{z0}}; B={zz:marg(play(s,L,d,{0:z0,2:zz}),1) for zz in set(lawz)|{z0}}
        val=lambda a,b:[sum(p*r*ub(t,v)[i] for t,p in a.items() for v,r in b.items()) for i in(0,1)]
        Ez=[sum(p*val(A[zz],B[zz])[i] for zz,p in lawz.items()) for i in(0,1)]
        assert E==Ez                                # payoff formula in the proof
        n1={};n2={}
        for zz,p in lawz.items():
            for t,a in A[zz].items(): n1[t]=n1.get(t,0)+p*a
            for t,a in B[zz].items(): n2[t]=n2.get(t,0)+p*a
        P=val(n1,n2);O=val(A[z0],B[z0])
        for i in(0,1):
            assert abs(Ez[i]-O[i])<=q and abs(P[i]-O[i])<=2*q
            if q: worst[0]=max(worst[0],abs(Ez[i]-O[i])/q); worst[1]=max(worst[1],abs(P[i]-O[i])/(2*q))
        t=random.randint(1,L); seq=tuple(int(r==t) for r in range(1,L+1))
        G=play(s,L,d,{0:seq}); assert sum(p*ub(first(h[0]),first(h[1]))[0] for h,p in G.items())==sum(r*ub(t,v)[0] for v,r in n2.items())
    return worst
w=run3(25,4,2); print("3 players, delay 2, 4 stages, 25 random games: payoff formula, deviation formula and both coupling bounds hold; largest ratios to the bounds: %.3f, %.3f"%tuple(map(float,w)))
