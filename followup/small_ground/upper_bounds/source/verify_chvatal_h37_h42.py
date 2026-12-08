"""Exact rank-level certificates for spectral Chvatal H (37) and theta-prime (42).
Only Python standard library; no SDP solver. Run without -O.

The two ground blocks are O and T, of sizes n,N. Every old rank <= cut
is allowed all tags through low_max. Higher old ranks are allowed tags
through high_full plus K full-length cyclic orbits of rank high_full+1.
Choose the first K full-length orbits in lexicographic order of their
least binary representatives. The orbit count is checked exactly.
The accompanying handoff proves the lift from these counts to the Gram.
"""
from fractions import Fraction as Q
from math import comb, gcd, isqrt


def verify(n,N,cut,low_max,high_full,K,w,nonnegative,margin):
    b=high_full+1
    assert 0<b<=low_max<N
    # In these two cases gcd(N,b) is 1 or 2. For gcd=2, a non-full
    # orbit consists of words formed by repeating a word of length N/2.
    g=gcd(N,b)
    assert g in (1,2)
    short=0 if g==1 else comb(N//2,b//2)
    full=comb(N,b)-short
    assert full%N==0 and 0<K<=full//N
    hlow=[comb(N,j) if j<=low_max else 0 for j in range(N)]
    hhigh=[comb(N,j) if j<=high_full else (K*N if j==b else 0) for j in range(N)]
    assert all(a>=b for a,b in zip(hlow,hhigh))
    # A full orbit is cyclically invariant; hence each tag point lies
    # in the same number of tag faces at each permitted old rank.
    assert sum(j*h for j,h in enumerate(hlow))%N==0
    assert sum(j*h for j,h in enumerate(hhigh))%N==0
    m=0; oldstar=Q(0); tagstar=Q(0);score=Q(0); params=[]
    for i in range(n+1):
        for j,h in enumerate(hlow if i<=cut else hhigh):
            if not h:continue
            c=comb(n,i)*h
            m+=c;oldstar+=Q(i,n)*c;tagstar+=Q(j,N)*c
            if i==0 or j==0:continue
            k=Q(N,j)-1
            beta=Q(i) if 2*i<=n else Q(n-i)/k
            if nonnegative and 2*i>n:
                # A rational lower approximation to sqrt(n(2i-n)(1+w)/w).
                rad=Q(n*(2*i-n))*(1+w)/w
                B=Q(isqrt((rad*10**6).numerator//(rad*10**6).denominator),1000)
                assert B>=0 and B*B<=rad
                beta=min(Q(i),max(beta,i-B))
            A2=(i+w*beta)**2/(1+w)
            d=A2+i*(n-i)+k*w*beta**2
            assert A2>0 and d>0 and beta>=0
            score+=c*A2/d
            params.append((i,j,beta))
    assert oldstar.denominator==tagstar.denominator==1
    t=max(oldstar,tagstar)
    for i,j,beta in params:
        for r,s,gamma in params:
            # Gram kernel before positive scaling:
            # n*ell - w/(1+w)*(i-beta)*(r-gamma)
            #       + w*beta*gamma*N*tag_intersection/(j*s).
            correction=-w/(1+w)*(i-beta)*(r-gamma)
            # Independent algebraic replay of the scalar/difference formula.
            assert correction == -i*r+(i+w*beta)*(r+w*gamma)/(1+w)-w*beta*gamma
            if i+r<=n and j+s<=N:
                assert correction==0
            if nonnegative:
                min_old=max(0,i+r-n)
                min_tag=max(0,j+s-N)
                assert n*min_old+correction+w*beta*gamma*Q(N*min_tag,j*s)>=0
    assert score>t+margin
    print(f'{n+N} ground points; nonnegative certificate: {nonnegative}')
    print(f'  faces including empty: {m}; largest star: {int(t)}')
    print(f'  old star: {int(oldstar)}; tag star: {int(tagstar)}')
    print(f'  exact strict excess > {margin}; approximate excess: {float(score-t):.12f}')
    print(f'  relative excess (decimal only): {float(score/t-1):.12g}')
    print(f'  rank: {n+N-1} (see proof using singleton rows)')
    return m,t,score

if __name__=='__main__':
    verify(15,22,6,11,7,1733,Q(25),False,200000)
    verify(13,29,6,16,12,499593,Q(7),True,72000000)
    print('Both exact strict score and Gram-kernel checks passed.')
