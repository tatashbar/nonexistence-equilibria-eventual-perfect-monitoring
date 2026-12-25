"""Exact certificate for Proposition 4. It uses its own copy of the payoff rules."""
from fractions import Fraction as F
from math import inf

def payment(t, s):
    if t == s == inf:
        return 1, 1
    if t > s+1:
        return 4, 0
    if t == 1:
        return 3, (4 if s == 1 else 1)
    if t%2 == 0:
        if s <= t:
            return 10, 0
        return -1, (4 if s == t+1 else 1)
    if t == s+1:
        return 4, 4
    if s <= t+1:
        return 8, 1
    return 0, 1

def law(denominator, values):
    z = {k:F(v,denominator) for k,v in values.items()}
    assert sum(z.values()) == 1 and min(z.values()) > 0
    return z

x = law(1024, {1:256, 4:144, 5:192, 6:81, 7:108, inf:243})
y = law(984, {1:37, 4:341, 6:180, 7:90, 12:8, inf:328})
def raw1(t):
    return sum(p*payment(t,s)[0] for s,p in y.items())
def raw2(s):
    return sum(p*payment(t,s)[1] for t,p in x.items())

# At dates >= 14 every finite opposing date is at least two stages earlier.
# Hence only parity and the infinity atom can matter. A date of infinity
# itself is checked separately.
assert max((set(x)|set(y))-{inf}) == 12
assert [raw1(t)*984 for t in range(1,14)] == [
    2952,-577,2876,2952,2952,2886,2952,2796,2592,2256,2656,2344,2624]
assert raw1(14)==4*(1-y[inf])-y[inf]==F(7,3)
assert raw1(15)==4*(1-y[inf])==F(8,3)
assert raw2(14)==raw2(15)==1-x[inf]==F(781,1024)
dates = list(range(1,16))+[inf]
for s in dates:
    assert raw2(s)==(1 if s in (1,4,5,6,7,inf) else F(1,4) if s in (2,3) else F(781,1024))
for i,(row,law_i,scale,loss_date,best) in enumerate(
        [(raw1,x,11,6,3),(raw2,y,4,12,1)],1):
    assert max(map(row,dates))==best
    assert [t for t in law_i if row(t)<best]==[loss_date]
    value=sum(p*row(t) for t,p in law_i.items())
    regret=(best-value)/scale
    assert regret==F(81,167936)<F(483,10**6)
    print("Player",i,"raw value",value,"best",best,"normalised regret",regret)
print("Exact upper certificate passed, including both tail parities and infinity.")
