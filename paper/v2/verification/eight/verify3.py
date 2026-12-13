"""Full pair layers with arbitrary triples, eight points. Exact arithmetic only."""
import json
from pathlib import Path
from collections import Counter
from itertools import combinations
assert __debug__
data=json.loads(Path(__file__).with_name('gr.json').read_text())
D=data['den'];assert isinstance(D,int) and D>0
F=[0]+[x for x in range(256)if x.bit_count() in (2,3)]
N=len(F);assert N==85
triples=[x for x in F if x.bit_count()==3]
def key(x,t):
    return 64*x.bit_count()+16*(x&15).bit_count()+4*(x&t).bit_count()+(x&15&t).bit_count()
def mat(name,t=0):
    Y=data[name];assert all(type(v)==int for v in Y.values())
    s={x:key(x,t) for x in range(256)}
    def value(x,y):
        a,b=sorted((s[x],s[y]))
        return Y[str((b*256+a)*256+s[x&y])]
    return [[value(x,y)for y in F]for x in F]
def psd(A):
    # Fraction-free symmetric elimination, no pivoting
    B=[row.copy() for row in A]
    prev=1
    for k in range(N):
        p=B[k][k]
        assert p>0,(k,p)
        for i in range(k+1,N):
            for j in range(i,N):
                q,r=divmod(p*B[i][j]-B[k][i]*B[k][j],prev)
                assert r==0
                B[i][j]=q
        prev=p
def canon(A):
    # Contract a symmetric matrix with the low Gram and eliminate known entries.
    c=Counter({0:A[0][0]})
    for i,x in enumerate(F):
        if x==0:continue
        c[x]+=A[i][i]+2*A[0][i]
        for j in range(1,i):
            y=F[j];z=x&y
            if z==0:continue
            c[z if z in (x,y) else (x,y)]+=2*A[j][i]
    return c
def add(c,a,k=1):
    for x,y in a.items():c[x]+=k*y
def zero(c):
    assert not any(c.values()),[(i,v)for i,v in c.items()if v][:6]
H=mat('H');psd(H)
C={u:mat('C',u)for u in [16,32,64,128]}
L={u:mat('L',u)for u in [1,2,4,8]}
psd(C[16])
c=Counter()
for M in L.values():add(c,canon(M))
zero(c)
base=canon(H)
base[0]-=8*D
for x in F:
    if x.bit_count()==2:base[x]+=D
orbit=set()
for t in triples:
    b=(t&15).bit_count()
    A=mat('A'+str(b),t);V=mat('V'+str(b),t)
    if b not in orbit:
        psd(A);psd(V);orbit.add(b)
    a=canon(A)
    add(base,a)
    c=Counter();add(c,canon(V),4);add(c,a,-4)
    c[0]-=b*D
    c[t]+=4*D
    for j,U in C.items():add(c,canon(U),b-4*bool(t&j))
    for j,U in L.items():
        if j&t:add(c,canon(U),-4)
    zero(c)
zero(base);assert len(orbit)==4
print('All 56 triple identities and constant identity verified. 10 PSD orbits, 850 positive pivots.')
# Three-tie endpoint. Average each pack over both point groups.
endpoint=[x for x in range(1,256) if x.bit_count()<=2 or (x.bit_count()==3 and (x&7).bit_count()in (0,2))]
def typ(x):return x.bit_count(),(x&7).bit_count()
need=Counter(map(typ,endpoint));got=Counter()
packs=[(3,[3,4,24,96,128]),(10,[11,20,224]),(5,[11,20,96,128])]
for num,p in packs:
    assert all(x in endpoint for x in p)
    assert all(not x&y for x,y in combinations(p,2))
    for x in p:got[typ(x)]+=num
assert all(got[k]>=v for k,v in need.items())
assert sum(z for z,_ in packs)==18==max(sum(x>>j&1 for x in endpoint)for j in range(8))
print('Three-tie endpoint covered by symmetric packs of cost 18.')
