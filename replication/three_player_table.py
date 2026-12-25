"""Exact finite identities for the three-player game: the table inequalities and the constants of the proof of Theorem 14."""
from fractions import Fraction as F
from itertools import product

base = {
    'QAA':(1,3,0), 'QAB':(0,3,F(1,2)), 'QBA':(1,1,3),
    'QBB':(1,1,1), 'QQA':(1,0,3), 'QQB':(1,1,1), 'QQQ':(1,1,1)
}
table = {}
for s, v in base.items():
    for j in range(3):
        table[s[j:]+s[:j]]=v[j:]+v[:j]
assert set(table)=={''.join(w) for w in product('QAB',repeat=3) if 'Q' in w}
for w,v in table.items():
    f = g = 0
    for i in range(3):
        def use(letter):
            return table.get(w[:i]+letter+w[i+1:],(0,0,0))[i]-v[i]
        f += use('A') if w[i]=='B' else 0
        g += use('A')
        if w[i]=='Q':
            assert v[i]==1-int(w[(i+1)%3]=='A' and w[(i-1)%3]!='A')
        if w[i]=='B':
            assert F(1,2)<=v[i]<=1
            assert use('A')>=-F(1,2)
        if w[i]=='A':
            assert use('B')>=-2
    certificate=55*sum(v)+3*f+4*g
    assert certificate>=189
    if w in base:
        print(w, 'response:', f, 'always A:', g, 'score:',certificate)
    if w[2]=='A' and w[0]=='A':
        assert w=='AQA' and table['BQA'][0]-v[0]==F(1,2)
    if w[2]=='A' and w[1]=='Q':
        assert v[1]==int(w=='AQA')
    if w[2]=='A' and w[1]=='B':
        assert w=='QBA' and table['QAA'][1]-v[1]==2

delta = F(1,1000)
assert (189*(1-2*delta)-21*delta)/(3*55)>F('1.14')
low=F('0.01')
theta=F('0.8')
assert 1-4*delta-3*low>1-(1-theta)**2
assert F(1,2)+3*(4*delta+3*low)+delta < theta**2
eps=F(1,10**6)
cut=F('0.001')
assert eps/cut<=delta
x=F('0.07')
assert (F('1.14')-1-x-3*cut)/(2-x)>F('0.034')
E=15
assert E>=1/x
X=2*(1+3*E)
Y=F(1+3*E,2)
P=(1+X+E)/low
assert X==92 and Y==23 and P==10800
assert (1+x)*F('0.034')>3*(E+P+Y)*eps
print('checked final gap for epsilon=1/1000000')
