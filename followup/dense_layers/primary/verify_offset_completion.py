# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Hatsuwr and contributors
"""Exact constants for the shifted-cutoff completion theorem.

Reconstructs the already audited changed-tag 89-point seed's moments and stars,
then checks the new integer power comparison for offset 23.  The generic Gram,
rank, and completion arguments are written proofs in RESULTS.md.  This replay
does not claim a new Lean formalization or optimize over all possible seeds.
Standard library only; no network access or repository mutations.
"""
from fractions import Fraction as F
from math import comb, ceil
from pathlib import Path
import json

w = [comb(11,j)*(9 if j <= 4 else 2) for j in range(12)]
assert sum(w) == 8030
assert sum(j*w[j] for j in range(12)) == 11*3280
assert 2**11 == 2048 < 3280
assert 4*sum(comb(11,j) for j in range(5)) == 2248 < 3280

old_top = sum((F(74,c)*comb(31,c-1)*comb(41,c-1)
               for c in range(1,22)),F(0))
boundary = F(74,22)*comb(31,21)*comb(41,21)
period37 = F(37,11)*comb(15,10)*comb(20,10)
available_orbits = (boundary-period37)/74
assert old_top.denominator == 1
assert available_orbits == 542565955877329956 > 10**16

Y = [70*j if j <= 5 else 48*(11-j) for j in range(12)]
Z = [Y[j]-35*j if j < 11 else 0 for j in range(12)]
K = 517720
A = sum(w[j]*(11*K*K*j+2*K*j*Z[j]+Z[j]**2) for j in range(12))
B = sum(w[j]*(86**2*Y[j]**2+Z[j]**2) for j in range(12))
J = sum(w[j]*(K*j+Z[j]) for j in range(12))**2
assert (A,B,J) == (106379706024062218,3751177208746,348943381298449902756)

tag_counts = [comb(74,j) for j in range(32)] + [int(old_top)+74*10**16]
M = sum(tag_counts)
P = M-1
R = sum((F((74-j)*a,j) for j,a in enumerate(tag_counts) if j),F(0))
tag_star = F(sum(j*a for j,a in enumerate(tag_counts)),74)
assert M == 2728475499580241228837
assert tag_star == 1114486703161960135424
m,t = 8030*M,3280*M
assert t-8030*tag_star == 71412232651343130640 > 0
score = F(J*P*P,A*P+B*R)
gap = score-t
margin = 25705207451307348
assert gap > margin and gap.numerator//gap.denominator == margin
assert margin == 18784413346719760+6920794104587588

beta = F(328,803)
a = beta/(1-beta)
assert F(t,m) == beta
offset23_bound = a**23*(1+a)**88
assert offset23_bound < F(91,100)*margin < margin
assert 100*328**23*803**88 < 91*margin*475**111

# The original unchanged cycle seed gives offset27 as a separate corroboration.
M0 = M-74*10**16
old_margin = F(2163190965,10**15)*M0
assert old_margin == F(1180122557520347823748139171541,200000000000000)
eps = F(1,16384)
y = [F(j) if j <= 5 else F(9,13)*(11-j) for j in range(12)]
z = [y[j]-F(j,2) if j < 11 else F(0) for j in range(12)]
A_old = sum(w[j]*(11*j/eps+2*j*z[j]+eps*z[j]**2) for j in range(12))
B_old = sum(w[j]*(y[j]**2+eps*z[j]**2) for j in range(12))
z_sum = sum(w[j]*z[j] for j in range(12))
J_old = 121*3280**2/eps+22*3280*z_sum+eps*z_sum**2
counts_old = tag_counts[:-1]+[int(old_top)]
R_old = sum((F((74-j)*v,j) for j,v in enumerate(counts_old) if j),F(0))
s_old = J_old*(M0-1)**2/(A_old*(M0-1)+B_old*R_old)
assert s_old-3280*M0 > old_margin
assert a**27*(1+a)**88 < F(9,10)*old_margin

# Separate active-marker example: exact positive margin and critical density.
A_active,B_active,J_active = 2663526504917432,170795198904,8737183938838892944
active_Delta = J_active-3280*A_active-4750*B_active
beta_crit = F(3280*B_active,J_active-3280*A_active+3280*B_active)
assert active_Delta == 5725514921984 > 0
assert beta_crit == F(3183001434120,7825062284779) < beta
active_limit_margin = F(J_active,A_active+B_active*(1-beta)/beta)-3280
assert active_limit_margin == F(21340555618304,9928611606049967) > 0

def new_ground_bound(r):
    return 89+(803*(r+22)+327)//328

comparison = [{"skeleton_rank":r,"old_ground_bound":3*r+85,
               "offset23_ground_bound":new_ground_bound(r),
               "old_max_face":r+43,"offset23_max_face":r+66}
              for r in [2,50,100,106,107,125,200,1000]]

report = {
    "status":"PASS",
    "seed_ground":89,"seed_max_face":44,"certificate_rank":157,
    "seed_tag_faces":M,"seed_face_count":m,"seed_largest_star":t,
    "seed_star_fraction":str(beta),"seed_score":str(score),
    "seed_gap":str(gap),"seed_gap_lower":margin,
    "offset":23,"offset_bound":str(offset23_bound),
    "offset_bound_divided_by_margin_display_only":float(offset23_bound/margin),
    "strict_integer_inequality":
      "100*328^23*803^88 < 91*25705207451307348*475^111",
    "new_ground_bound":"89 + ceil(803*(r+22)/328)",
    "maximum_face_bound":"r+66",
    "asymptotic_skeleton_density":str(beta),
    "original_seed_offset27_margin":str(old_margin),
    "active_beta_critical":str(beta_crit),
    "active_limiting_margin_at_beta_328_over_803":str(active_limit_margin),
    "comparison":comparison,
    "scope":"Sufficient construction and bounds; no optimality or minimum-ground-size claim. Outside existing Lean theorems."
}
Path(__file__).with_name("exact_constants.json").write_text(json.dumps(report,indent=2)+"\n")
print("PASS: changed-tag seed before completion has exact largest star 3280*M")
print("PASS: its score excess is strictly greater than",margin)
print("PASS: offset23 power bound is strictly below 91/100 of that margin")
print("Bound: n >= 89 + ceil(803*(r+22)/328); maxface <= r+66; rank157")
print("PASS: original-seed offset27 and active-tag limit constants")

