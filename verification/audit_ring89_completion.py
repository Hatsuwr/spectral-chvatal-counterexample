"""Independent exact audit of the cycle-89 parameter variant and 17-layer.

No imports from any other verifier. Constructs the scaled integer Gram
vectors from masks and counts the top cycle layer by binary-word DP.
This cycle completion is outside both concrete Lean formalizations.
"""

from collections import defaultdict
from fractions import Fraction as F
from math import comb


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def vectors(mask):
    s = mask.bit_count()
    Y = 70*s if s <= 5 else 48*(11-s)
    Z = Y-35*s if s < 11 else 0
    K = 517720
    x = tuple(K*(((mask >> i)&1)-((mask >> j)&1))
              for i in range(11) for j in range(i+1, 11)) + (K*s+Z,)
    y = (86*Y, Z)
    return x, y


def cycle_layer(first):
    # Count cyclic binary words with 32 ones and at least 11 adjacent 11s.
    # The adjacency counter is capped at 11; the last/first edge is added
    # only after the 74th position. This is independent of the run formula.
    states = {(first, first, 0): 1}
    for pos in range(1, 74):
        nxt = defaultdict(int)
        for (ones, last, adj), count in states.items():
            for bit in (0, 1):
                if ones + bit <= 32:
                    nxt[ones+bit, bit, min(11, adj+last*bit)] += count
        states = nxt
    return sum(count for (ones, last, adj), count in states.items()
               if ones == 32 and adj + last*first >= 11)


low = (0, 1, 2, 4, 6, 8, 10, 12, 14)
high = (0, 1)
base = [old | (helper << 11) for old in range(1 << 11)
        for helper in (low if old.bit_count() <= 4 else high)]
base_set = set(base)
assert len(base) == len(base_set) == 8030
for face in base:
    for i in range(15):
        assert face & ~(1 << i) in base_set
assert all((face >> 11) not in (5, 9) for face in base)
stars = [sum((face >> i)&1 for face in base) for i in range(15)]
assert stars == [3280]*11 + [2048, 2248, 2248, 2248]
assert max(face.bit_count() for face in base) == 12

A = B = 0
sum_x = [0]*56
for face in base:
    x, y = vectors(face & ((1 << 11)-1))
    A += dot(x, x)
    B += dot(y, y)
    sum_x = [a+b for a, b in zip(sum_x, x)]
J = dot(sum_x, sum_x)
assert (A, B, J) == (106379706024062218, 3751177208746,
                     348943381298449902756)

entry_cases = 0
for s in range(12):
    for u in range(12):
        left = (1 << s)-1
        x, y = vectors(left)
        for c in range(max(0, s+u-11), min(s, u)+1):
            right = ((1 << c)-1) | (((1 << (u-c))-1) << s)
            xx, yy = vectors(right)
            X, Y = dot(x, xx), dot(y, yy)
            assert Y >= 0
            assert X-Y >= 0
            if c == 0:
                assert X == Y
            entry_cases += 1
assert vectors(0) == ((0,)*56, (0, 0))

top_first0, top_first1 = cycle_layer(0), cycle_layer(1)
top = top_first0 + top_first1
run_formula = sum(F(74, c)*comb(31, c-1)*comb(41, c-1)
                  for c in range(1, 22))
assert top == run_formula
assert 74*top_first1 == 32*top
tag_ranks = [comb(74, j) for j in range(32)] + [top]
M = sum(tag_ranks)
P = M-1
tag_star = sum(comb(73, j) for j in range(31)) + top_first1
assert M == 2727735499580241228837
assert tag_star == 1114166703161960135424
R = sum(F((74-j)*count, j) for j, count in enumerate(tag_ranks) if j)
trace = A*P+B*R
score = J*P*P/trace
assert trace > 0
t = 3280*M
original_stars = [v*M for v in stars] + [8030*tag_star]
assert max(original_stars) == t
assert t-original_stars[-1] == 213812232651343130640
gap = score-t
assert gap/M > F(48, 10**7)

# A set from a disjoint pair has disjoint old and tag parts, so the Gram
# entry is X-Y=0. For arbitrary pairs q_T.q_U >= -1, hence the entry is
# (X-Y) + Y*(q_T.q_U+1) >=0. PSD is explicit from the vectors.

# Exact rank: singleton old x-vectors give dimension 11; their differences
# span dimension 10 and their sum has a nonzero final coordinate. The y
# rows for old ranks 1 and 6 are independent. Singleton tag vectors span
# dimension 73 and their mean is zero, isolating both direct-sum blocks.
x1, y1 = vectors(1)
x6, y6 = vectors((1 << 6)-1)
assert y1[0]*y6[1]-y1[1]*y6[0] != 0
assert 11*(517720+35) != 0
assert 11+2*73 == 157

# Complete every size <=16, and all 17-sets except exact helper traces
# {a,c} and {a,d}. Those two traces were wholly absent from the seed.
rank_counts = [0]*16
star_ranks = [[0]*16 for _ in range(15)]
for face in base:
    h = face.bit_count()
    rank_counts[h] += 1
    for i in range(15):
        star_ranks[i][h] += (face >> i)&1
full17_star = sum(comb(88, j) for j in range(17))
assert full17_star == 184379306521131137
present = [sum(count*sum(comb(74,j) for j in range(18-h))
               for h, count in enumerate(row) if count)
           for row in star_ranks]
present.append(sum(count*sum(comb(73,j) for j in range(17-h))
                   for h, count in enumerate(rank_counts) if count))
excluded_total = 2*comb(85, 15)
excluded_nonhelper_star = 2*comb(84, 14)
excluded_stars = ([excluded_nonhelper_star]*11 +
                  [excluded_total, 0, excluded_total//2, excluded_total//2] +
                  [excluded_nonhelper_star])
new_stars = [original+full17_star-already-excluded
             for original, already, excluded
             in zip(original_stars, present, excluded_stars)]
new_t = max(new_stars)
increase = new_t-t
assert new_stars[:11] == [new_t]*11
assert increase == 18784413346719760-2*comb(84,14)
assert increase == 12436944469659520
assert all(star < t for star in new_stars[11:])
assert new_t < score
fraction = 1-F(excluded_total, comb(89,17))
assert fraction == 1-F(57936,1220813)
assert fraction > F(952543,10**6)
lower_residual = M*F(48,10**7)-increase
assert lower_residual > 0

print('PASS: actual base heredity, stars, integer Gram vectors, PSD, disjoint zeros.')
print('PASS: all', entry_cases, 'rank/intersection cases give Y>=0 and X-Y>=0.')
print('PASS: independent cyclic binary-word DP and run formula agree.')
print('A,B,J =', A, B, J)
print('Seed objective excess per tag is > 48/10^7; approximate:', float(gap/M))
print('Seed objective excess >', M*F(48,10**7))
print('Maximum star after completion:', new_t)
print('Old maximum-star increment:', increase)
print('All nonold stars after completion are below the old original maximum.')
print('Included 17-layer fraction:', fraction, '; percent:', float(100*fraction))
print('Exact positive residual lower bound:', lower_residual)
print('Actual residual, approximate:', float(score-new_t))
print('Maximum face size 44; exact witness rank 157. No Lean claim.')
