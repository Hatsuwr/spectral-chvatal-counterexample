"""Standard-library replay of the three-largest-star calculation. Run without -O."""
from itertools import combinations,combinations_with_replacement
from math import comb
import json
def cases():
 # Minimum incidence sum of k distinct subsets of the outside 5-set
 cost=[0]
 for w in range(6):
  for _ in range(comb(5,w)):cost.append(cost[-1]+w)
 for p in combinations_with_replacement(range(17),3):
  for g in range(p[2]-p[0],33-2*p[2]):
   t=sum(p)+g
   left=5*(t-1-16)-sum(cost[a]+cost[a+g] for a in p)
   if left>=0:yield p,g,left
def family(k):
 D=set(range(32))
 for u in range(32):
  if u.bit_count()>2:continue
  for i in range(3):
   D.add(u|(32<<i))
   if k and [3,5,24][i]==u:continue
   D.add(u|(224^(32<<i)))
 return sorted(D-{0})
def psd(L):
 # Bareiss elimination on a symmetric principal submatrix.
 prev=1
 for k,row in enumerate(L):
  pivot=row[k]
  assert pivot>0
  for i in range(k+1,len(L)):
   r=L[i];a=row[i]
   for j in range(i,len(L)):
    r[j],z=divmod(pivot*r[j]-a*row[j],prev)
    assert z==0
  prev=pivot
 return len(L)
def verify(k,packet):
 F=family(k);n=len(F);d=[sum(1 for f in F if f>>i&1) for i in range(8)];t=max(d)
 assert d[5:]==[t]*3 and max(d[:5])<t and t==[48,46][k]
 D=packet['den'];assert type(D)==int and D>0
 # Z equals t times coef / D on disjoint pairs, in lexicographic order.
 Y=iter(packet['coef']);S=[[D*(t*(i==j)-1) for j in range(n)] for i in range(n)]
 for i,j in combinations(range(n),2):
  if not F[i]&F[j]:
   y=next(Y);assert type(y)==int
   S[i][j]=S[j][i]=t*y-D
 assert next(Y,'end')=='end'
 B=[[i for i,f in enumerate(F) if f>>j&1] for j in (5,6,7)]
 pins=[32,64,128]
 if k==0:
  B.append([i for i,f in enumerate(F) if (f>>5).bit_count()==2])
  pins.append(96)
 # B restricted to pins is triangular with unit diagonal.
 assert all(len(b)==t and F.index(pins[j]) in b and not any(F.index(f) in b for f in pins[:j]) for j,b in enumerate(B))
 assert all(sum(r[j] for j in b)==0 for r in S for b in B)
 ind=[i for i,f in enumerate(F) if f not in pins]
 count=psd([[S[i][j] for j in ind] for i in ind])
 print('nonempty faces',n,'star degrees',d,'zero columns in contact basis',len(B),'positive pivots',count)
if __name__=='__main__':
 assert __debug__
 C=list(cases())
 print('pair sizes, gap, slack',C)
 assert C==[((14,15,15),1,0),((15,15,15),0,2),((15,15,15),1,1),((16,16,16),0,5)]
 P=json.load(open('three.json'));assert len(P)==2
 for k in range(2):verify(k,P[k])
