"""The game, written only from the rules (i)-(iv) of Section 2 of the paper."""
from fractions import Fraction as F
INF=10**9   # stands for 'never'
def u(t,s):
    if t==INF and s==INF: return (1,1)
    if t>=s+2: return (4,0)                      # (ii)
    if s>=t+2:                                   # (iii)
        return (3,1) if t==1 else ((-1,1) if t%2==0 else (0,1))
    d=s-t                                        # (iv)
    if t==1: return {0:(3,4),1:(3,1)}[d]
    if t%2==0: return {-1:(10,0),0:(10,0),1:(-1,4)}[d]
    return {-1:(4,4),0:(8,1),1:(8,1)}[d]
