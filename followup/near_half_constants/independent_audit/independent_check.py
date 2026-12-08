#!/usr/bin/env python3
"""Closed-form independent audit of the explicit near-half construction.

Uses two incomplete-binomial moments, not the supplied rank-loop verifier.
No old faces, active tag faces, or large-cutoff binomial sums are enumerated.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json


def main():
    j = 128
    v = 2*j+1
    half = 4**j
    central = comb(2*j, j)
    u = Q(central, half)
    m = 5*half
    t = Q(5*half-central, 2)
    assert t.denominator == 1
    p, kappa = t/m, (m-t)/t
    eta = Q(1, 1024*v*v)
    assert eta == Q(1, 8224**2)
    assert 0 < u < Q(1,20)

    # Sum binom(v,i), i*binom(v,i), i^2*binom(v,i) for 1<=i<=j.
    L0 = half-1
    L1 = Q(v*(half-central), 2)
    L2 = Q(v*half*(v+1)-2*v*v*central, 4)
    # Pair rank i with rank v-i, with multiplicities 3 and 2.
    # Both old-empty and full-old rows have z=0, so L0 excludes i=0.
    high_z_slope = 1/kappa + Q(1,2)
    Z = (Q(5,2)+2/kappa)*L1-v*L0
    Z2 = Q(3,4)*L2+2*(high_z_slope**2*L2-v*high_z_slope*L1+Q(v*v,4)*L0)
    Y2 = (3+2/kappa**2)*L2
    IZ = (Q(1,2)-2/kappa)*L2+2*v*(1+1/kappa)*L1-v*v*L0
    A = v*v*t/eta+2*IZ+eta*Z2
    B = Y2+eta*Z2
    J = v*v*t*t/eta+2*v*t*Z+eta*Z*Z
    Delta = J-t*A-(m-t)*B
    leading = m*m*p*v*(v*u*u*(49+u)-25*(1+u))/(10*(25-u*u))
    assert leading-eta*(m*Z2-Z*Z) == Delta > 0
    # Uniform entrywise conditions cover every rank and intersection case.
    assert 1/kappa >= Q(99,101)
    assert Q(99,101)**2-Q(1,4096) > 0
    assert v/eta-v*v > 0 and eta <= 1

    K = 10_000_000
    b = (p*K).numerator//(p*K).denominator
    assert b == 4_950_180
    a = Q(b, K-b+1)
    ell = b//2
    E = Q(K,b)-1/p+Q(2*K,b*b)*a/(1-a)+6*K/((1-a)*ell)**3
    assert E < Q(1,20_000)
    assert Delta/(t*B) > Q(7,20_000)
    # A coarser rational error than the supplied verifier still proves a
    # large margin. This is a count lower bound, not an evaluated tag count.
    ecoarse = Q(1,20_000)
    Pbound = K*(K-1)*(K-2)//6
    gap = Pbound*(Delta-t*B*ecoarse)/(A+B*(kappa+ecoarse))-t
    assert gap/t > 300_000_000 and gap > 1
    d, h, rank = K+v+2, b+v+1, v+2*(K-1)
    beta, alpha = Q(197,400), Q(49,100)
    assert alpha < beta < p < Q(1,2)
    offset = 24*d
    C = h+offset-1
    n0 = 9797*d-400
    assert 400*197**24 < 203**25
    assert (beta-alpha)*n0 == beta*d+offset-1
    assert (d,h,rank,C,n0) == (10_000_259,4_950_438,20_000_255,244_956_653,97_972_537_023)
    assert (alpha*n0).numerator//(alpha*n0).denominator >= 2

    # Scalar arithmetic used in the written all-real-epsilon proof.
    emax = Q(1,100)
    assert Q(1,75)+emax**2 < Q(3,25)**2
    assert Q(2,75)+3*emax**2 < Q(27,1000)
    assert Q(2,1)/Q(19,40)**2+8/Q(19,40) == Q(9280,361) < 26
    assert Q(19,40)*20/4-1 >= Q(20,20)
    leading_floor = Q(99,200)*(49*Q(7,11)-25*Q(21,20))/250
    assert leading_floor == Q(21483,2200000)
    assert leading_floor-Q(1,4096) > Q(1,128)
    error_factor = Q(26,4096)+Q(48000,4096**2)
    assert error_factor < Q(1,64)
    assert Q(1,128)-Q(1,384) == Q(1,192)
    assert 514*192 == 98688
    assert 256**3 > 24*2*98688
    assert Q(1,4)+Q(1,4096) < Q(1,3)
    assert Q(1,4)+Q(1,4096) < 1
    Kcoef = 40960*Q(27,1000)*Q(3,25)+emax**3
    assert Kcoef < 133
    assert 2*133+Q(27,1000)*emax < 267
    assert 133+Q(27,1000)*emax+2*emax**3 < 134
    assert Q(133,2)+Q(27,1000)*emax+emax**3 < 67
    assert Q(134,4)+emax**4 < 34
    assert 34+67*emax < 35
    assert 134+268*emax < 137
    assert 1+Q(3,4)+Q(3,4)**2/2 > 2

    # Adopted entirely finite-product substitute for the inherited Wallis
    # lower bound in the actual j>=128 range (indeed for every j>=32).
    w32 = 65*Q(comb(64,32),4**32)**2
    finite_product_floor = w32*Q(127,128)
    assert finite_product_floor > Q(7,11)

    result = {
        "status": "PASS",
        "method": "Two incomplete-binomial closed moments; no supplied verifier imported",
        "concrete": {"j":j,"v":v,"eta":str(eta),"p":str(p),"m":str(m),"t":str(t),
            "A":str(A),"B":str(B),"J":str(J),"Delta":str(Delta),
            "K":K,"b":b,"moment_error_upper":str(E),
            "simpler_certificates": {"moment_error_less_than":"1/20000", "Delta_over_tB_greater_than":"7/20000",
                                    "coarse_seed_gap_over_t_greater_than":300_000_000},
            "d":d,"h":h,"rank":rank,"beta":str(beta),"offset":offset,"C":C,"n0":n0},
        "uniform_arithmetic": {"epsilon_range":"0<epsilon<=1/100",
            "bulk_error_coefficient":str(Q(9280,361)),"leading_slack_floor":str(leading_floor),
            "moment_error_factor":str(error_factor),"K_upper_coefficient":str(Kcoef),
            "rank_upper":"ceil(267 epsilon^-3)","face_additive_upper":"ceil(35 epsilon^-4)",
            "sufficient_all_n_threshold":"ceil(137 epsilon^-5)",
            "scope":"Written inequalities prove the real-parameter statement; scalar checks do not enumerate epsilon."},
        "finite_product_lower_for_j_at_least_32":str(finite_product_floor),
        "not_claimed":["optimality","minimal n or rank","alpha=1/2 endpoint","new Lean formalization"]}
    out = Path(__file__).resolve().parent/"independent_results.json"
    out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"status":"PASS","rank":rank,"C":C,"n0":n0,
                      "coarse_seed_gap_over_base_star":float(gap/t),
                      "general_bounds":"267 epsilon^-3, 35 epsilon^-4, 137 epsilon^-5"},indent=2))


if __name__ == "__main__":
    main()
