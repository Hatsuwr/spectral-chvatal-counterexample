"""Independent exact audit of the seven-point BASE plus cutoff-tag route.

The seven-point base alone is not a counterexample. Only standard-library
integer and rational arithmetic is used; no supplied verifier is imported.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import json

n=5;eps=Q(1,4096);k=Q(43,37)
helpers=lambda j:(0,1,2) if j<=2 else (0,1)
faces=[old|(helper<<n) for old in range(1<<n) for helper in helpers(old.bit_count())]
assert len(faces)==80 and len(set(faces))==80
for face in faces:
    for i in range(7):assert face&~(1<<i) in faces
stars=[sum(bool(face&(1<<i)) for face in faces) for i in range(7)]
assert stars==[37]*5+[32,16]
c=[sum((face&31).bit_count()==j for face in faces) for j in range(6)]
assert c==[3,15,30,20,10,2]
y=[Q(0),Q(1),Q(2),Q(74,43),Q(37,43),Q(0)]
z=[Q(0),Q(1,2),Q(1),Q(19,86),Q(-49,43),Q(0)]
assert all(z[j]==y[j]-Q(j,2) for j in range(5))

def vector(old):
    j=old.bit_count()
    x=[Q(64)*(((old>>i)&1)-((old>>l)&1)) for i in range(5) for l in range(i+1,5)]
    x.append(Q(64*j)+z[j]/64)
    return x,[y[j],z[j]/64]

def dot(a,b):return sum(x*y for x,y in zip(a,b))

vectors=[vector(s) for s in range(32)]
disjoint=0
for s,u in product(range(32),repeat=2):
    x,yy=vectors[s];xx,yyy=vectors[u]
    X,Y=dot(x,xx),dot(yy,yyy)
    assert Y>=0 and X-Y>=0
    if not s&u:assert X==Y;disjoint+=1
assert disjoint==3**5
assert vectors[0]==([Q(0)]*11,[Q(0)]*2)
assert vectors[31]==([Q(0)]*10+[Q(320)],[Q(0)]*2)

A=sum(dot(*[vectors[f&31][0]]*2) for f in faces)
B=sum(dot(*[vectors[f&31][1]]*2) for f in faces)
sx=[sum(vectors[f&31][0][i] for f in faces) for i in range(11)]
J=dot(sx,sx)
Z=sum(c[j]*z[j] for j in range(6))
ZZ=sum(c[j]*z[j]**2 for j in range(6))
SZ=sum(c[j]*j*z[j] for j in range(6))
YY=sum(c[j]*y[j]**2 for j in range(6))
assert (Z,ZZ,SZ,YY)==(Q(2625,86),Q(352875,7396),Q(3025,86),Q(372825,1849))
assert A==25*37/eps+2*SZ+eps*ZZ
assert B==YY+eps*ZZ
assert J==25*37**2/eps+2*5*37*Z+eps*Z**2
Delta=J-37*A-43*B
limiting=Q(875,43)
assert Delta==limiting+eps*(Z**2-80*ZZ)
assert Delta==Q(595108625,30294016)>Q(39,2)
assert limiting/37==80+45*(2/k-3*k)==Q(875,1591)
assert (Z**2-80*ZZ)/37>=-1500
assert limiting/37>Q(1500,4096)

scale=5504**2
assert scale==30294016
assert all((q*5504).denominator==1 for pair in vectors for v in pair for q in v)
assert (A*scale).denominator==(B*scale).denominator==(J*scale).denominator==1

# A clean sufficient cutoff threshold, using the existing geometric-tail proof.
N0=20000;p=Q(37,80);q=Q(37,43)
assert q<Q(7,8)
assert 1/(p*(p-Q(1,N0)))<5
assert Q(10,9)*Q(37,6)/(p-Q(1,N0))**2<33
assert p-Q(1,N0)>Q(1,3)
ell=N0//30
assert 30*(ell+1)*Q(7,8)**ell<Q(1,100000)
assert Q(38,N0)+Q(1,100000)<Q(1,500)
assert k+Q(1,500)<2
assert A<3800000 and B<202
assert Delta-37*B/500>4
assert 37*(A+2*B)<141000000
assert 4*comb(N0,2)>141000000

record={'base_ground':7,'old_ground':5,'helper_ground':2,'base_faces':80,'stars':stars,'rank_multiplicities':c,'epsilon':str(eps),'kappa_limit':str(k),'y':[str(x) for x in y],'z':[str(x) for x in z],'A':str(A),'B':str(B),'J':str(J),'common_scale':scale,'A0':int(A*scale),'B0':int(B*scale),'J0':int(J*scale),'Delta':str(Delta),'Delta0':int(Delta*scale),'Delta_per_t':str(Delta/37),'limiting_Delta':str(limiting),'limiting_Delta_per_t':str(limiting/37),'finite_correction':str(eps*(Z**2-80*ZZ)),'old_subset_pairs_checked':1024,'disjoint_old_pairs_checked':disjoint,'sufficient_tag_ground_threshold':N0,'tag_cutoff':'floor(37*N/80)','total_ground_threshold':N0+7,'threshold_is_minimal':False}
(Path(__file__).parent/'seven_base_exact.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2))
