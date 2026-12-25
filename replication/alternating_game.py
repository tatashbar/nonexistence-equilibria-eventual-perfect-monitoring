"""The simultaneous game of Section 2 and the game with alternating moves (Proposition 11). T in {1,2,..} or None (never). Payoffs raw: u1 in [-1,10], u2 in [0,4]."""
def uS(t,s):
    """simultaneous binary game, stages 1,2,...; t=T_1, s=T_2"""
    if t is None: return (1,1) if s is None else (4,0)
    solo=3 if t==1 else (-1 if t%2==0 else 0)
    if s is None or s>=t+2: return (solo,1)
    if s<=t-2: return (4,0)
    if t==1: return (3,4) if s==1 else (3,1)
    if t%2==0: return (-1,4) if s==t+1 else (10,0)
    return (4,4) if s==t-1 else (8,1)
def uA(r,j):
    """alternating game: r='H',('b',k),('c',k),None ; j=1,2,.. (s_j) or None"""
    if r is None: return (1,1) if j is None else (4,0)
    if r=='H': return (3,4) if j==1 else (3,1)
    a,k=r
    if j is not None and j<k: return (4,0)
    if a=='b': return (10,0) if j==k else ((-1,4) if j==k+1 else (-1,1))
    return (4,4) if j==k else ((8,1) if j==k+1 else (0,1))
def tabS(N): return list(range(1,N+1))+[None], list(range(1,N+1))+[None], uS
def tabA(K): return ['H']+[(a,k) for k in range(1,K+1) for a in 'bc']+[None], list(range(1,K+1))+[None], uA
