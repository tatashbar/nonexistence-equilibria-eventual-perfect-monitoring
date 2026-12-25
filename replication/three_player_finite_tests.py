"""Exact finite checks for the three-player game and the finite tests. See the paper for the general statements."""
from fractions import Fraction as F
from itertools import product
from random import Random
import sys; from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))   # so that python -I finds the module beside this file
from three_player_table import table

epsilon = F(1, 10**6)
cap = 10**7
assert epsilon- F(3,cap)==F(7,10**7)
assert F(1,3000000)<=2*epsilon
b = F(2,10**7) + 2*F(1,2**24)
assert 3*b < epsilon
assert 6*b <= 2*epsilon
assert 4*F(1,4000000)==epsilon
print("Fixed-cap, tag bound, pairwise transfer constants pass.")

# Reconstruct distributions using quit coins followed by conditional responses.
# The identity is multiaffine in the six individual coin parameters. Checking
# every vertex thus suffices. Also check nondegenerate inputs independently.
def dist(q,r):
    out = {}
    for v in product(range(2),repeat=3):
        if not any(v):
            continue
        for y in product(*[('Q',) if b else ('A','B') for b in v]):
            p = F(1)
            for i,bit in enumerate(v):
                p *= q[i] if bit else 1-q[i]
                if not bit:
                    p *= r[i] if y[i]=='A' else 1-r[i]
            out[''.join(y)] = p
    return out

def row(q,r):
    return {'Q':q,'A':(1-q)*r,'B':(1-q)*(1-r)}

def formula(q,r):
    d = [row(*z) for z in zip(q,r)]
    return {y:d[0][y[0]]*d[1][y[1]]*d[2][y[2]] for y in table}

for z in product([F(0),F(1),F(1,3)], repeat=6):
    assert dist(z[:3],z[3:]) == formula(z[:3],z[3:])
print("729 local distributions verified, including every deterministic vertex.")

# Dynamic check for player 1. Opponents can use arbitrary dates.
def values(d,tail):
    ans = {}
    for c in 'QAB':
        total = 0
        for b,a in product('QAB',repeat=2):
            key = c+b+a
            v = table[key][0] if key in table else tail
            total += v*d[1][b]*d[2][a]
        ans[c] = total
    return ans

def check(rows):
    s = F(1)
    mass = []
    for d in rows:
        mass.append(s)
        following = s*(1-d[0]['Q'])*(1-d[1]['Q'])*(1-d[2]['Q'])
        if following>=F(1,cap):
            assert cap*s*(1-d[0]['Q'])>=1
        s = following
    r = u = residual = F(0)
    for d,m in reversed(list(zip(rows,mass))):
        g = values(d,r)
        w = values(d,u)
        r = max(g.values())
        u = sum(d[0][a]*w[a] for a in w)
        residual += m*sum(d[0][a]*(r-g[a]) for a in g)
    assert residual==r-u
    # Independent forward comparison with every pure time-dependent list.
    best = 0
    for plan in product('QAB',repeat=len(rows)):
        reach = F(1)
        score = F(0)
        for d,a in zip(rows,plan):
            if not reach:
                break
            for b,c in product('QAB',repeat=2):
                if 'Q' in a+b+c:
                    score += reach*d[1][b]*d[2][c]*table[a+b+c][0]
            reach *= int(a!='Q')*(1-d[1]['Q'])*(1-d[2]['Q'])
        best=max(best,score)
    assert best==r

rng = Random(29031)
def coin():
    return F(rng.randrange(8),7)
for n in range(1,6):
    for j in range(6):
        check([[row(coin(),coin()) for i in range(3)] for t in range(n)])
print("30 finite recursions pass exhaustive pure-plan and telescope checks.")

