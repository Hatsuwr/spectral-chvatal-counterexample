"""Exact checks for a separate cycle-89 parameter variant and completion.

This variant uses gamma=24/35 and epsilon=1/7396. It is separate from the
original cycle-89 witness and outside both the 92-element and split-89
Lean formalizations. Standard library only; PSD follows from the explicit
rational Gram construction. All mathematical comparisons here are exact.
"""
from fractions import Fraction as Q
from math import comb, lcm

OLD = 11
HELPERS = 4
TAG = 74
GAMMA = Q(24, 35)
EPS = Q(1, 86**2)
LOW = {0, 1, 2, 4, 6, 8, 10, 12, 14}
HIGH = {0, 1}
EXCLUDED17 = {5, 9}  # exactly {a,c} or exactly {a,d}


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def allowed(old, helper):
    return helper in (LOW if old.bit_count() <= 4 else HIGH)


# Check nested helper fibers and hereditary property exactly.
assert HIGH <= LOW
for fiber in (LOW, HIGH):
    for h in fiber:
        sub = h
        while True:
            assert sub in fiber
            if not sub:
                break
            sub = (sub - 1) & h

base_ranks = [0] * 16
base_star_ranks = [[0] * 16 for _ in range(15)]
old_rank_count = [0] * 12
max_base_rank = 0
for old in range(1 << OLD):
    for helper in range(1 << HELPERS):
        if not allowed(old, helper):
            continue
        mask = old | (helper << OLD)
        size = mask.bit_count()
        base_ranks[size] += 1
        old_rank_count[old.bit_count()] += 1
        max_base_rank = max(max_base_rank, size)
        for i in range(15):
            base_star_ranks[i][size] += (mask >> i) & 1

assert sum(base_ranks) == 8030
assert [sum(row) for row in base_star_ranks] == [3280] * 11 + [2048,2248,2248,2248]
assert max_base_rank == 12

y = [Q(j) if j <= 5 else GAMMA * (11 - j) for j in range(12)]
z = [y[j] - Q(j,2) if j < 11 else Q(0) for j in range(12)]

# X,Y entries depend only on old ranks and the old intersection size.
for i in range(12):
    for j in range(12):
        Y = y[i]*y[j] + EPS*z[i]*z[j]
        assert Y >= 0
        for overlap in range(max(0,i+j-11), min(i,j)+1):
            X = 11*overlap/EPS + i*z[j] + j*z[i] + EPS*z[i]*z[j]
            assert X >= Y
            if overlap == 0:
                assert X == Y

# Trace sums and centered total sum, reconstructed from enumerated row counts.
t = 3280
Z = sum(old_rank_count[j]*z[j] for j in range(12))
SZ = sum(old_rank_count[j]*j*z[j] for j in range(12))
ZZ = sum(old_rank_count[j]*z[j]**2 for j in range(12))
YY = sum(old_rank_count[j]*y[j]**2 for j in range(12))
A = 11**2*t/EPS + 2*SZ + EPS*ZZ
B = YY + EPS*ZZ
J = 11**2*t*t/EPS + 2*11*t*Z + EPS*Z**2
SCALE = 6020**2
assert (A*SCALE, B*SCALE, J*SCALE) == (
    106379706024062218, 3751177208746, 348943381298449902756)

top = sum(Q(74,r)*comb(31,r-1)*comb(41,r-1) for r in range(1,22))
assert top.denominator == 1
tag_counts = [comb(74,j) for j in range(32)] + [int(top)]
M = sum(tag_counts)
P = M - 1
R = sum(Q(c*(74-j),j) for j,c in enumerate(tag_counts) if j)
tag_incidence = sum(j*c for j,c in enumerate(tag_counts))
assert tag_incidence % 74 == 0
tag_star = tag_incidence // 74
assert M == 2727735499580241228837
assert tag_star == 1114166703161960135424
assert 8030*tag_star < 3280*M

# Short integer audit for the stronger score, including empty-tag rows.
L = lcm(*range(1,33))
assert L == 144403552893600
LR = sum(c*(74-j)*(L//j) for j,c in enumerate(tag_counts) if j)
assert LR == 574490383458299394835026953689267922
D, U = 10**7, 14584873
assert U*L*P-D*LR == 303731456064212500079985707095100800 > 0
A0, B0, J0 = A*SCALE, B*SCALE, J*SCALE
audit_slack = J0*D**2-(3280*D+48)*(A0*D+B0*U)
assert audit_slack == 351063978081350324835616 > D**2
assert P > 10**21
assert 3281*(A0+2*B0) == 349056430689791928510 < 10**21

trace = A*P + B*R
score = J*P*P/trace
gap = score - 3280*M
assert gap > Q(48,10**7)*M
assert int(gap/M*10**15) == 4841917382

# Largest-star changes under full16 and the specified17 completion.
# Original tag ranks needed here are <=17 and therefore are all present.
original_stars = [sum(row)*M for row in base_star_ranks] + [8030*tag_star]
all_star16 = sum(comb(88,j) for j in range(16))
addition16 = []
for row in base_star_ranks:
    already = sum(c*sum(choose(74,j) for j in range(max(0,17-size)))
                  for size,c in enumerate(row) if c)
    addition16.append(all_star16-already)
already = sum(c*sum(choose(73,j) for j in range(max(0,16-size)))
              for size,c in enumerate(base_ranks) if c)
addition16.append(all_star16-already)

addition17 = [0] * 16
for old in range(1 << 11):
    for helper in range(16):
        if helper in EXCLUDED17 or allowed(old,helper):
            continue
        tag_rank = 17-old.bit_count()-helper.bit_count()
        copies = choose(74,tag_rank)
        mask = old | (helper << 11)
        for i in range(15):
            addition17[i] += ((mask >> i) & 1)*copies
        addition17[15] += choose(73,tag_rank-1)

new_stars = [o+a+b for o,a,b in zip(original_stars,addition16,addition17)]
star_rise = max(new_stars)-3280*M
assert addition16[0] == 3447358586371054
assert star_rise == 18784413346719760 - 2*comb(84,14)
assert star_rise == 12436944469659520
assert new_stars[:11] == [max(new_stars)]*11
assert Q(48,10**7)*M-star_rise == Q(410116205203523686511,625000)
assert max(new_stars) < score

# Original seed has no face with either excluded helper trace.
assert 5 not in LOW | HIGH and 9 not in LOW | HIGH
missing17 = 2*comb(85,15)
missing17_fraction = Q(missing17,comb(89,17))
assert missing17_fraction == Q(57936,1220813)
assert 1-missing17_fraction > Q(95,100)

# Check the previous-witness partial17 alternative independently:
# full16 plus every17-set with at least three helpers.
old_extra = (4*comb(84,13)+comb(84,12)
             -sum(comb(10,j)*comb(74,13-j) for j in range(4)))
assert old_extra == 2017822225608546
assert old_extra + addition16[0] == 5465180811979600
assert old_extra + addition16[0] < M*Q(2163190965,10**15)

print("PASS: separate rational cycle89 parameter variant")
print("PASS: harmonic bound and short integer score audit")
print("gamma =", GAMMA, "epsilon =", EPS, "common scale =", SCALE)
print("A0,B0,J0 =", A*SCALE, B*SCALE, J*SCALE)
print("floor(10^15 * excess per tag face) =", int(gap/M*10**15))
print("completed largest-star rise =", star_rise)
print("remaining guaranteed strict margin =", Q(48,10**7)*M-star_rise)
print("retained17 fraction =", 1-missing17_fraction)
print("maximum face rank =44; witness rank =157 (explicit Gram argument)")
print("PASS: original-witness partial17 alternative")

# Numerical-free spot checks of the general seed threshold inequality.
# The theorem is proved algebraically, not by this finite list.
for d in range(2,20):
    for k in range(1,10):
        for delta in [Q(1,100),Q(1,3),Q(1),Q(7,2),Q(100)]:
            N = max((2*d+1)*k, d*k+((d-1)*k//delta))
            assert N >= (2*d+1)*k
            assert Q((d-1)*k,N-d*k+1) < delta
print("PASS: endpoint checks for the general seed-threshold formula")

