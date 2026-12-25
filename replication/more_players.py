"""Pathwise check (random pure strategies, 4 players, delay 2, horizon 9) of the claims in the proof of Proposition 10; and the equilibrium of Proposition 5."""
import random
from fractions import Fraction as F
import sys; from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))   # so that python -I finds the module beside this file
from alternating_game import uS
rnd=random.Random(3); L=9; d=2
def play(strats,frozen=()):
    h=[()for _ in strats]
    for t in range(1,L+1):
        acts=[0 if i in frozen else s(i,h[i],tuple(x[:max(0,t-d)] for x in h)) for i,s in enumerate(strats)]
        h=[x+(a,) for x,a in zip(h,acts)]
    return h
def forced(strats,i,z):      # player i alone, the other of {0,1} plays 0, dummies follow z
    h=[()for _ in strats]
    for t in range(1,L+1):
        acts=[0]*len(strats); acts[i]=strats[i](i,h[i],tuple(x[:max(0,t-d)] for x in h))
        for j in range(2,len(strats)): acts[j]=z[j][t-1]
        h=[x+(a,) for x,a in zip(h,acts)]
    return h[i]
def rs(p):
    m={}
    def s(i,own,info):
        k=(i,own,info)
        if k not in m: m[k]=int(rnd.random()<p)
        return m[k]
    return s
T=lambda w: next((k+1 for k,a in enumerate(w) if a),None); I=lambda t: 10**6 if t is None else t
nE=0
for it in range(20000):
    st=[rs(.12),rs(.12),rs(.1),rs(.1)]
    real=play(st); z=play(st,(0,1)); r=min(I(T(z[2])),I(T(z[3]))); zero=[(0,)*L]*4
    Tz=[T(forced(st,i,z)) for i in (0,1)]; T0=[T(forced(st,i,zero)) for i in (0,1)]
    assert uS(T(real[0]),T(real[1]))==uS(*Tz)
    for i in (0,1): assert Tz[i]==T0[i] or min(I(Tz[i]),I(T0[i]))>=r+2
    if min(map(I,T0))<r or r==10**6: assert uS(*Tz)==uS(*T0)
    else: nE+=1; assert any(real[2]) or any(real[3])
    t=rnd.randint(1,L)                      # deviation of player 1 to the date t
    dev=play([lambda i,own,info:int(len(own)+1==t)]+st[1:]); assert uS(t,T(dev[1]))[0]==uS(t,Tz[1])[0]
print('n-player pathwise claims ok; exceptional event seen',nE,'times')
# delay one: exact equilibrium
q,r=F(1,4),F(2,9)
assert 3==r*uS(2,1)[0]+(1-r)*1 and all(uS(1,s)[0]==3 for s in (1,2,5,None))
assert q*uS(1,1)[1]==1==q*1+(1-q)*1 and uS(2,1)[1]==0
for s in range(1,30):
    best=max(uS(t,s)[0] for t in list(range(s+1,40))+[None]); assert best==uS(s+1 if s%2 else None,s)[0]
    if s>1: assert uS(None,s)[1]<1 and uS(s+1 if s%2 else None,s)[1]<1
for t in range(1,30):
    a=t+1 if t%2==0 else None; assert max(uS(t,s)[1] for s in list(range(t+1,40))+[None])==uS(t,a)[1]
    if t>1: assert uS(t,a)[0]<1
print('delay-one equilibrium ok')
