"""Exact rational checks of the formulas and constants in the proof of Theorem 2 and of Propositions 5, 7 and 8.
The short names (corner), (R), (Q), ... are explained in the README."""
import sys; from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))   # so that python -I finds the module beside this file
from two_player_game import *; import random
random.seed(1); ok=lambda c,m: (print("ok  ",m) if c else (_ for _ in ()).throw(AssertionError(m)))
N=14; D=list(range(1,N+4))+[INF]
ok(all(u(t,s)==u(t,INF) for t in D[:-1] for s in D if s>=t+2) and all(u(t,s)==u(INF,s) for s in D[:-1] for t in D if t>=s+2),"(corner)")
def law(n,inf):
    w=[random.choice([0,0,1,2,5,30]) for _ in range(n)]+[random.choice([0,1,20]) if inf else 0]
    if sum(w)==0:w[0]=1
    S=sum(w); L={i+1:F(w[i],S) for i in range(n)}; L[INF]=F(w[n],S); return L
def quants(x,y):
    K=N//2+3; g=lambda L,t:L.get(t,F(0))
    b=[g(x,1)]+[g(x,2*k) for k in range(1,K+1)]; c=[F(0)]+[g(x,2*k+1) for k in range(1,K+1)]
    yk=[F(0)]+[g(y,2*k-1)+g(y,2*k) for k in range(1,K+1)]
    S=[sum(yk[k+1:]) for k in range(K+1)]; T=[sum(b[k:])+sum(c[k+1:]) for k in range(K+1)]
    return b,c,yk,S,T,x[INF],y[INF],K
cnt=[0]*6
for rep in range(1500):
    x=law(N,rep%3);y=law(N,rep%3!=1); b,c,yk,S,T,m1,m2,K=quants(x,y)
    P1=lambda t:sum(q*u(t,s)[0] for s,q in y.items())-4*(1-m2); P2=lambda s:sum(p*u(t,s)[1] for t,p in x.items())-(1-m1)
    assert P1(1)==3*m2-S[0]==4*m2-1 and P1(INF)==m2 and P2(INF)==m1
    Rb={};Rc={};Q={}
    for k in range(1,K):
        Rb[k]=P1(2*k);Rc[k]=P1(2*k+1);Q[2*k-1]=P2(2*k-1);Q[2*k]=P2(2*k)
        assert Rb[k]==6*yk[k]-5*S[k]-m2 and Rc[k]==4*yk[k+1]-4*S[k+1]
        assert Q[2*k-1]==3*b[k-1]-c[k]-T[k] and Q[2*k]==3*c[k]-T[k]
        assert S[k-1]==S[k]+yk[k] and T[k-1]==T[k]+c[k]+b[k-1]
    V=max([P1(1),m2]+list(Rb.values())+list(Rc.values())); W=max([m1]+list(Q.values()))
    for k in range(1,K-1):
        assert 6*yk[k]<=V+m2+5*S[k] and (k<2 or 4*yk[k]<=V+4*S[k]) and 3*c[k]<=W+T[k] and 3*b[k-1]<=W+T[k]+c[k]
        e=V-Rb[k]; assert 6*S[k-1]>=11*S[k]+V+m2-e and (k<2 or V/2+S[k]>=m2-e)
        e=V-Rc[k]; assert S[k]>=2*S[k+1]+(V-e)/4 and V/2+S[k+1]<=m2+F(3,2)*e
        e=W-max(Q[2*k-1],Q[2*k]); assert 3*(b[k-1]+c[k])>=m1+T[k]-e
ok(True,"(R),(Q),(ub),(ub2),(bb),(cc),(ss) as exact statements on 1500 random pairs of laws (N=14)")
f=lambda s:F(s)
e1,e2=F(11,10**4),F(4,10**4)
# linear-in-(m,V) bounds below are maximised at the stated corner
ok(e1/f('0.011')==f('0.1') and e2/f('0.1')==f('0.004'),"Case1 masses .1, .004")
ok(F(11,6)*f('0.0165')==f('0.03025') and F(1,6)+F(11,6)==2 and F(1,6)-F(11,12)==-F(3,4),"(1b) coefficients")
ok(F(5,4)/4+f('0.0303')<F(1,2),"(1b) <1/2: %s"%float(F(5,16)+f('0.0303')))
ok(1-f('0.1')>f('0.4'),"(1c)")
ok(F(1,2)*5-f('0.011')>f('2.4')>6*f('0.004'),"g<f impossible")
ok(F(1,6)+F(11,6)*2==F(23,6) and F(1,6)-F(11,6)*F(3,4)==-F(29,24) and F(11,6)*f('0.03025')<=f('0.0556'),"last display coefficients")
ok(F(23,6)-F(29,24)==F(63,24) and F(63,96)+f('0.0556')<=f('0.712')<f('0.746')==1-F(1,4)-f('0.004'),"Case1 contradiction %s<0.746"%float(F(63,96)+f('0.0556')))
ok(e1*6==f('0.0066') and e2*15==f('0.006') and (F(1,6)-F(1,15))/3==F(1,30),"Case2 thresholds")
ok(e1/f('0.005')==f('0.22') and (F(1,4)-f('0.22'))/4==f('0.0075')>f('0.006'),"c_n<0.005")
ok(e1/(F(1,30)-f('0.005'))<=f('0.039'),"regret b_{n-1} <= %s"%float(e1/(F(1,30)-f('0.005'))))
ok(4*(f('0.039')+F(3,4)*f('0.0066')+f('0.012'))<F(1,4) and F(3,4)*f('0.0066')<=f('0.005'),"n>=3 impossible: m2<=%s"%float(4*(f('0.039')+F(3,4)*f('0.0066')+f('0.012'))))
ok(F(1,6)+F(11,24)==F(5,8) and F(11,6)*f('0.012')==f('0.022') and F(13,8)*f('0.0066')+f('0.022')<=f('0.033') and 3-F(1,6)-F(13,8)==F(29,24) and f('0.033')/F(29,24)<F(1,4),"Case2 contradiction")
ok(e1/f('0.02')==f('0.055') and e2*4==f('0.0016') and f('0.02')*4==f('0.08'),"Case3 thresholds")
ok((f('1.12')+f('0.06'))/F(5,4)==f('0.944')<1,"at most two c")
g=lambda s,v:(11*s+v+f('0.92'))/6
ok(11*f('0.92')+f('0.92')==f('11.04') and (f('1.84')+f('0.92'))/6==f('0.46')==(f('11.04')-f('4.5')*f('1.84'))/6,"crossing 1.84/.46")
a=g(f('0.46'),1);b=g(f('1.16'),1);c=g(f('2.44'),1); ok(a>f('1.16') and b>f('2.44') and c>f('4.7'),"chain %s %s %s"%tuple(map(float,(a,b,c))))
ok(f('1.14')/f('0.75')==f('1.52'),"v<=1.52")
ok(F(11,6)*f('11.04')+f('0.92')==f('21.16') and F(11,6)*f('4.5')-1==f('7.25') and F(11,6)*f('21.16')+f('0.92')>=f('39.71') and F(11,6)*f('7.25')-1<=f('12.3') and f('12.3')*f('1.52')<=f('18.70') and (f('39.71')-f('18.70'))/6>3,"three b, two c: %s>3"%float((f('39.71')-f('18.70'))/6))
ok(F(4,3)**5<=f('4.2141') and F(1,6)+f('0.0016')+f('0.055')==F(1,6)+f('0.0566') and f('4.2141')*(F(1,6)+f('0.0566'))<f('0.942'),"growth %s"%float(F(4,3)**5*(F(1,6)+f('0.0566'))))
# burst
for w in [F(4,3),F(3,2),F(17,10),F(2)]:
  for k in [1,2,3,5]:
    m2=1/((4+9*w)/24+w/4+1); y={2*k:(4+9*w)/24*m2,2*k+1:w/4*m2,INF:m2}; x={2*k:F(3,16),2*k+1:F(4,16),INF:F(9,16)}
    uu=lambda t,s:(w,1) if t==s==INF else u(t,s); DD=list(range(2,2*k+8))+[INF]
    p1={t:sum(q*uu(t,s)[0] for s,q in y.items()) for t in DD}; p2={s:sum(q*uu(t,s)[1] for t,q in x.items()) for s in DD}
    assert max(p1.values())==p1[INF]==p1[2*k]==p1[2*k+1] and max(p2.values())==p2[INF]==p2[2*k]==p2[2*k+1]==1
    if w==2: assert m2==F(12,29) and p1[INF]==F(92,29)
ok(True,"Prop burst, k=1,2,3,5, w=4/3,3/2,17/10,2; w=2: m2=12/29, value 92/29, value 1")
bad=0
for w,k in[(F(13,10),2),(F(21,10),1),(F(13,10),1)]:
    m2=1/((4+9*w)/24+w/4+1); y={2*k:(4+9*w)/24*m2,2*k+1:w/4*m2,INF:m2}; uu=lambda t,s:(w,1) if t==s==INF else u(t,s)
    p1={t:sum(q*uu(t,s)[0] for s,q in y.items()) for t in list(range(2,2*k+8))+[INF]}; print("     outside the range: w=%s k=%d still equilibrium for player 1: %s"%(w,k,max(p1.values())==p1[INF]))
p=F(29,63); ok(p*F(92,29)+(1-p)==2 and 3<F(92,29) and p*F(12,29)<1,"Prop coin: promise 2; value recursion W=4*17/29+(12/29)(pW+1-p) contracts, fixed point 92/29: %s"%((F(68,29)+F(12,29)*(1-p))/(1-p*F(12,29))))
# perfect monitoring by backward reasoning from the table
ok(all(max(u(s+1,s)[0],u(INF,s)[0])==(10 if s%2 else 4) for s in range(1,9)) and all(max(u(t,t+1)[1],u(t,INF)[1])==(4 if t%2==0 else 1) for t in range(1,9)),"Prop perfect: best answers")
# continuation value after stage 1, (0,0) at stage 1: deviator alone vs prescribed answer
ok(all((u(t,t+1)[0] if t%2==0 else u(t,INF)[0])<=0 for t in range(2,12)) and all((u(s+1,s)[1] if s%2 else u(INF,s)[1])==0 for s in range(1,12)),"Prop perfect: late lone departures")
a,b=F(1,4),F(2,9); r1=u(1,INF)[0]; ok(u(1,1)[0]*b+r1*(1-b)==3==u(2,1)[0]*b+(1-b) and u(1,1)[1]*a+0*(1-a)==1==u(1,INF)[1]*a+(1-a),"Prop perfect: stage 1 indifference")
