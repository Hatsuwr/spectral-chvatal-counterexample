"""Exact constants for a sufficient 49%-skeleton counterexample construction.

Standard library only. Sums over old RANKS, never over old faces or tag faces.
No binomial coefficient at the enormous active cutoff is evaluated.
All proof checks are rational/integer; floating values are display-only.
Run: python verify_constants.py
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json

SOURCE_HASHES = {
    'publication_research/github_dense_layers_candidate/repository/followup/dense_layers/BACKGROUND.md':
        'ef0e8841bcb2e357c21312583a7415e665970a0629b0da78d10794ee91055620',
    'publication_research/github_dense_layers_candidate/repository/followup/dense_layers/primary/RESULTS.md':
        '4e5db4356c4becbc2e904f9cba63b35291d1004b20ec1b3cdad6ecfbf24b8b6e',
}


def ceiling(x):
    return -((-x.numerator)//x.denominator)


def moments(j):
    v = 2*j+1
    u = F(comb(2*j,j),4**j)
    m = 5*4**j
    t = (5*4**j-comb(2*j,j))//2
    p,kappa = F(t,m),F(m-t,t)
    eta = F(1,(32*v)**2)
    w,y,z = [],[],[]
    for i in range(v+1):
        wi=(3 if i<=j else 2)*comb(v,i)
        yi=F(i) if i<=j else F(v-i)/kappa
        zi=yi-F(i,2) if i<v else F(0)
        w.append(wi);y.append(yi);z.append(zi)
    assert sum(w)==m and sum(i*wi for i,wi in enumerate(w))==v*t
    Z=sum(wi*zi for wi,zi in zip(w,z))
    Z2=sum(wi*zi*zi for wi,zi in zip(w,z))
    Y2=sum(wi*yi*yi for wi,yi in zip(w,y))
    IZ=sum(i*wi*zi for i,(wi,zi) in enumerate(zip(w,z)))
    A=F(v*v*t)/eta+2*IZ+eta*Z2
    B=Y2+eta*Z2
    J=F(v*v*t*t)/eta+2*v*t*Z+eta*Z*Z
    V=m*Z2-Z*Z
    Delta0=2*t*(v*Z-IZ)-(m-t)*Y2
    closed0=F(t)*v*4**j/(2*(25-u*u))*(v*u*u*(49+u)-25*(1+u))
    assert Delta0==closed0
    Delta=Delta0-eta*V
    assert Delta==J-t*A-(m-t)*B and V>=0 and Delta>0
    ymin=min(y[1:v]);Zmax=max(abs(q) for q in z);Umax=max(abs(y[i]-i) for i in range(1,v))
    assert ymin*ymin-eta*Zmax*Zmax>0
    assert F(v)/eta-Umax*Umax>0
    assert eta<=1
    # Full-old versus proper rows; the other entry cases follow the stated
    # overlap identity. These are v-1 scalar checks, not face enumeration.
    assert all(F(i)/eta+z[i]>0 for i in range(1,v))
    assert y[1]*z[j+1]-z[1]*y[j+1]!=0  # rank Y=2
    return locals()


def concrete_49_percent():
    dct=moments(128)
    v,u,m,t,p,kappa,eta,A,B,J,Delta=[dct[k] for k in ('v','u','m','t','p','kappa','eta','A','B','J','Delta')]
    K=10_000_000
    b=(p*K).numerator//(p*K).denominator
    a=F(b,K-b+1)
    ell=b//2
    # Deficit tail <= a^ell <= exp(-(1-a)ell)
    # <= 6/((1-a)ell)^3. This avoids huge integer powers.
    tail=F(6*K)/((1-a)*ell)**3
    error=F(K,b)-1/p+F(2*K,b*b)*a/(1-a)+tail
    numerator_lower=Delta-t*B*error
    denominator_upper=A+B*(kappa+error)
    P_lower=comb(K,3)
    gap_lower=F(P_lower)*numerator_lower/denominator_upper-t
    assert b>=3 and a<1 and error>0
    assert numerator_lower>0 and gap_lower>1
    alpha,beta=F(49,100),F(197,400)
    assert alpha<beta<p<F(1,2)
    d=v+2+K
    h=v+1+b
    q=v+2*(K-1)
    c=24*d
    C=h+c-1
    n0=9797*d-400
    assert 400*197**24<203**25
    assert (beta-alpha)*n0==beta*d+c-1
    assert alpha*n0>=2
    assert (d,h,q,c,C,n0)==(10000259,4950438,20000255,240006216,244956653,97972537023)
    return {
        'status':'PASS','alpha':str(alpha),'j':128,'old_points':v,'base_ground_points':v+2,
        'base_faces':str(m),'base_star':str(t),'u':str(u),'star_fraction_p':str(p),
        'gram_eta':str(eta),'A':str(A),'B':str(B),'J':str(J),'Delta':str(Delta),
        'active_tag_ground_K':K,'active_cutoff_b':b,
        'reciprocal_moment_error_upper':str(error),
        'deficit_tail_contribution_upper':str(tail),
        'nonempty_tag_count_lower':str(P_lower),'seed_score_minus_largest_star_lower':str(gap_lower),
        'seed_ground_d':d,'seed_maximum_face_h':h,'certificate_rank_q':q,
        'completion_beta':str(beta),'completion_offset_c':c,'maximum_face_additive_C':C,
        'sufficient_final_ground_n0':n0,
        'display_only':{'p':float(p),'Delta_over_tB':float(Delta/(t*B)),
                        'moment_error_upper':float(error),'error_fraction_of_slack':float(t*B*error/Delta),
                        'seed_gap_lower_over_base_star':float(gap_lower/t)},
        'scope':'One explicit sufficient construction. No minimum-rank, minimum-ground-size, or optimality claim.'}


def general_bound_arithmetic():
    # For 0<epsilon<=1/100, proof derives j>=134 and u<1/20.
    epsmax=F(1,100)
    jceil_coefficient=F(1,75)+epsmax**2
    v_coefficient=F(2,75)+3*epsmax**2
    assert jceil_coefficient<F(3,25)**2
    assert v_coefficient<F(27,1000)
    # Finite central-binomial product bound: for j>=32,
    # (2j+1)u_j^2 > (65 u_32^2)*(127/128) > 7/11.
    w32=65*F(comb(64,32),4**32)**2
    assert w32*F(127,128)>F(7,11)
    # Combine this with u<=1/20, followed by eta*V bound.
    bracket_lower=F(343,11)-F(105,4)
    assert bracket_lower==F(217,44)
    leading_coefficient=F(99,200)*bracket_lower/250
    assert leading_coefficient==F(21483,2200000)
    assert leading_coefficient-F(1,4096)>F(1,128)
    assert F(99,101)**2>F(1,4096)
    # Bulk + polynomial tail with K>=4096v/g and vg>=1.
    moment_coefficient=F(26,4096)+F(48000,4096**2)
    assert moment_coefficient<F(1,64)
    assert F(1,128)-F(1,384)==F(1,192)
    assert 192*514==98688
    assert 256**3>24*2*98688
    # Closed asymptotic-order bounds, with all ceiling errors included.
    Kcoef=40960*F(27,1000)*F(3,25)+epsmax**3
    assert Kcoef<133
    assert 2*133+F(27,1000)*epsmax<267
    assert 133+F(27,1000)*epsmax+2*epsmax**3<134
    assert F(133,2)+F(27,1000)*epsmax+epsmax**3<67
    assert F(134,4)+epsmax**4<34
    assert 34+67*epsmax<35
    assert 134+268*epsmax<137
    # exp(3/4)>1+3/4+(3/4)^2/2>2 gives the offset decay.
    assert 1+F(3,4)+F(3,4)**2/2>2
    return {'status':'PASS','range':'0<epsilon<=1/100; alpha=1/2-epsilon',
            'recipe':{'j':'ceil(1/(75 epsilon^2))','v':'2j+1','u':'binom(2j,j)/4^j',
                      'p':'(5-u)/10','g':'u/5','eta':'1/(1024 v^2)',
                      'K':'ceil(4096 v/g)','b':'floor(p K)','d':'K+v+2','h':'v+1+b',
                      'q':'v+2(K-1)','beta':'1/2-3 epsilon/4','c':'ceil(d/(4 epsilon))'},
            'sufficient_bounds':{'fixed_certificate_rank':'q <= ceil(267 epsilon^-3)',
                                 'maximum_face':'floor(alpha n)+ceil(35 epsilon^-4)',
                                 'final_ground':'every n >= ceil(137 epsilon^-5)'},
            'verified_rational_inequalities':{'leading_slack_coefficient':str(leading_coefficient),
                                             'central_product_lower':str(w32*F(127,128)),
                                             'moment_error_coefficient':str(moment_coefficient),
                                             'K_upper_coefficient':str(Kcoef)},
            'scope':'Rational arithmetic corroborates the constants in the written uniform inequalities; it is not enumeration over epsilon.'}


def main():
    here=Path(__file__).resolve().parent
    result={'concrete_49_percent':concrete_49_percent(),'general_bounds':general_bound_arithmetic(),
            'method':'closed rank sums and rational inequalities only; no face or large-cutoff enumeration',
            'source_hashes':SOURCE_HASHES}
    (here/'exact_constants.json').write_text(json.dumps(result,indent=2)+'\n')
    c=result['concrete_49_percent']
    print(json.dumps({k:c[k] for k in ('status','certificate_rank_q','maximum_face_additive_C','sufficient_final_ground_n0','active_tag_ground_K','active_cutoff_b')},indent=2))
    print(json.dumps(result['general_bounds']['sufficient_bounds'],indent=2))


if __name__=='__main__':
    main()
