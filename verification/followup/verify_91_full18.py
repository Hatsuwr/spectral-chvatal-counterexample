"""Exact arithmetic check of the 91-element full rank-18 construction.

Actual masks and integer Gram vectors are reconstructed without importing
another verifier. This check is outside the two Lean formalizations.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb,gcd
from pathlib import Path
import json

n,N,top_rank=11,76,33
orbit_count=334*10**17
gamma,epsilon=F(7,10),F(1,4096)
K=81920

def admissible(mask):
    old,helper=mask&2047,mask>>11
    return helper in (0,1) or (old.bit_count()<=4 and not(helper&1))

base=[s for s in range(1<<15) if admissible(s)]
base_set=set(base)
assert len(base)==8030
for s in base:
    for i in range(15):assert s&~(1<<i) in base_set
stars=[sum((s>>i)&1 for s in base) for i in range(15)]
assert stars==[3280]*11+[2048,2248,2248,2248]
assert max(s.bit_count() for s in base)==12

def vec(old):
    s=old.bit_count()
    Y=20*s if s<=5 else 14*(11-s)
    Z=Y-10*s if s<11 else 0
    x=tuple(K*(((old>>i)&1)-((old>>j)&1))
            for i in range(11) for j in range(i+1,11))+(K*s+Z,)
    return x,(64*Y,Z)

def dot(x,y):return sum(a*b for a,b in zip(x,y))
vectors=[vec(s) for s in range(1<<11)]
assert vectors[0]==((0,)*56,(0,0))
assert vectors[-1]==((0,)*55+(11*K,),(0,0))
A=B=0;sx=[0]*56
for face in base:
    x,y=vectors[face&2047]
    A+=dot(x,x);B+=dot(y,y)
    sx=[a+b for a,b in zip(sx,x)]
J=dot(sx,sx)

cases=0
for s in range(12):
    left=(1<<s)-1;x,y=vec(left)
    for u in range(12):
        for c in range(max(0,s+u-11),min(s,u)+1):
            right=((1<<c)-1)|(((1<<(u-c))-1)<<s)
            xx,yy=vec(right)
            X,Y=dot(x,xx),dot(y,yy)
            assert Y>=0 and X-Y>=0
            if c==0:assert X==Y
            cases+=1
assert cases==364

# A proper repetition factor would divide both N and the top-layer weight.
assert gcd(N,top_rank)==1
assert comb(N,top_rank)%N==0
available_orbits=comb(N,top_rank)//N
assert available_orbits==47291094594311067150>orbit_count
tag_counts=[comb(N,j) for j in range(top_rank)]+[N*orbit_count]
M=sum(tag_counts);P=M-1
S=sum(comb(N-1,j) for j in range(top_rank-1))+top_rank*orbit_count
assert N*S==sum(j*v for j,v in enumerate(tag_counts))
R=sum(F(v*(N-j),j) for j,v in enumerate(tag_counts) if j)
trace=A*P+B*R
score=J*P*P/trace
assert trace>0

# Count all completed coordinate stars directly from actual base degrees.
def cutoff(a,b):return sum(comb(a,j) for j in range(max(0,min(a,b)+1)))
degrees=Counter(face.bit_count() for face in base)
star_degrees=[Counter(face.bit_count() for face in base if face&(1<<i)) for i in range(15)]
full_star=cutoff(N+14,17)
original=[s*M for s in stars]+[8030*S]
covered=[sum(count*cutoff(N,18-degree) for degree,count in row.items()) for row in star_degrees]
covered.append(sum(count*cutoff(N-1,17-degree) for degree,count in degrees.items()))
increments=[full_star-v for v in covered]
completed=[old+increment for old,increment in zip(original,increments)]
assert increments[:11]==[135292888292692093]*11
assert increments[-1]==111231873389400223
maximum=max(completed)
assert completed[:11]==[maximum]*11
assert all(v<maximum for v in completed[11:])
assert maximum-completed[-1]==551263056237510662590
gap=score-maximum
assert gap>0
assert gap.numerator//gap.denominator==169105707715369096

# The previous general span argument now gives exact Gram rank 161.
x1,y1=vec(1);x6,y6=vec(63)
assert y1[0]*y6[1]-y1[1]*y6[0]==-32000
assert 11*(K+10)>0
rank=11+2*(N-1)
assert rank==161

record={'ground_size':91,'old_ground':11,'helper_ground':4,'tag_ground':N,'tag_description':'all ranks at most 32, plus the first h full cyclic orbits of rank33 subsets','full_orbits_added':orbit_count,'full_orbits_available':available_orbits,'gamma':str(gamma),'epsilon':str(epsilon),'integer_vector_scale':1280,'A0':A,'B0':B,'J0':J,'base_faces':len(base),'base_stars':stars,'tag_faces':M,'tag_star':S,'full18_star_on91':full_star,'completed_base_coordinate_stars':completed[:15],'completed_tag_star':completed[-1],'completed_old_star_increment':increments[0],'completed_tag_star_increment':increments[-1],'completed_maximum_star':maximum,'completed_old_lead_over_tag':maximum-completed[-1],'strict_gap':str(gap),'strict_gap_floor':gap.numerator//gap.denominator,'maximum_face_size':45,'witness_rank':rank,'realizable_entry_cases_checked':cases,'scope':'Separate exact certificate; not included in either existing Lean formalization.'}
(Path(__file__).parent/'exact_result.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:v for k,v in record.items() if k not in ['strict_gap','completed_base_coordinate_stars']},indent=2))
