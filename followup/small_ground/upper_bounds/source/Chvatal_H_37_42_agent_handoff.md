# Spectral Chvátal H: 37-point counterexample and 42-point nonnegative counterexample

Research handoff for independent verification. This builds on David LaPierre's manuscript (December 7, 2026) and the preceding 74-point ChatGPT construction. New work here is the one-coordinate auxiliary Gram block, rank-dependent optimal rescaling and a nonproduct two-block downset. All the numerical strictness claims in the table below have been checked by Python's exact `Fraction` arithmetic; neither new result has been independently peer-reviewed or formalized in Lean.

## 1. Results

| Quantity | H counterexample | Stronger theta-prime counterexample |
|---|---:|---:|
| Old points n | 15 | 13 |
| Tag points N | 22 | 29 |
| Total ground size | **37** | **42** |
| Old cutoff c | 6 | 6 |
| Low-old full tag cutoff | 11 | 16 |
| High-old full tag cutoff | 7 | 12 |
| High-old partial boundary rank | 8 | 13 |
| Full-length cyclic orbits selected | 1733 | 499593 |
| Gram parameter w | 25 | 7 |
| Downset faces (including empty) | 31646745326 | 2258366910464 |
| Old star | 12623462950 | 1001506450546 |
| Tag star | 12623454280 | 1001506447360 |
| Certified absolute excess over largest star | >200000 | >72000000 |
| Approximate absolute excess | 204721.442115 | 72771890.296691 |
| Approximate relative excess | 1.62175342e-5 | 7.26624279e-5 |
| Certificate rank | 36 | 41 |
| Entrywise nonnegative | No | Yes |
| Maximum face size | 23 | 26 |

The 37-point certificate refutes the original H, using the weighted Hoffman transfer in §6. It does not refute theta-prime because some Gram entries are negative. The 42-point certificate does refute theta-prime. Neither construction is claimed to be minimal. The earlier exhaustive lower bound through five ground elements, if accepted, gives 6 <= n_min <= 37 for H and 6 <= n_min_prime <= 42 for the stronger problem. No new lower bound is established here.

## 2. Explicit hereditary families

Take disjoint old and tag blocks O=[n] and T=[N]. Put all old subsets F of each rank i into the construction, with the following permissible tag traces U:

- If i <= c, include all U with |U| <= low_max.
- If i > c, include all U with |U| <= high_full, together with the first K full-length cyclic rotation orbits at rank high_full+1.

Use the lexicographically least binary word in each full-length orbit to order those orbits (0<1). All orbits have N distinct members. The lower tag family contains the higher tag family because the higher family's partial boundary lies below or at low_max. Each is hereditary. Thus the complete two-block family is a downset, and its used ground is exactly n+N. No helper points are needed. Permutations of O and cyclic rotations of T preserve the family, and act transitively on each block separately.

For the 37-point example, rank-eight words of length 22 have period 22 or 11, because gcd(22,8)=2. Exactly C(11,4) are repetitions of a length-11 word, so there are [C(22,8)-C(11,4)]/22=14520 full-length rank-eight orbits. Choosing 1733 of these is possible. For the 42-point example gcd(29,13)=1, so every rank-13 orbit has length 29; there are C(29,13)/29=2340135 such orbits, more than 499593.

Let h_ij be the number of permitted rank-j tags above any given old set of rank i. Thus h_ij is a full binomial coefficient, zero, or KN at the partial boundary. The number of faces of rank type (i,j) is c_ij=C(n,i) h_ij. The two kinds of stars have sizes

$$t_O=\sum_{i,j}c_{ij}\frac{i}{n},\qquad t_T=\sum_{i,j}c_{ij}\frac{j}{N}.$$

The largest star is t=max(t_O,t_T). These formulas include the empty face in the family count but not in any star. The exact script checks both values. No enumeration of the full downset is needed.

## 3. Gram construction

For a face F union U of old rank i and tag rank j, assign the zero vector if i=0 or j=0. Otherwise define

$$k_j=N/j-1,\quad b_{ij}=\begin{cases}i & 2i\le n,\\(n-i)/k_j & 2i>n.\end{cases}$$

For the 37-point certificate use this directly. For the 42-point certificate change only the high-old-rank values as specified in §4. All included nonzero types have 0<j<N, so k_j>0.

Put

$$A_{ij}=\frac{i+w b_{ij}}{\sqrt{1+w}},\qquad B_{ij}=\sqrt w\,b_{ij}.$$

Write old and tag centered difference vectors as

$$p_F=(\mathbf1_{a\in F}-\mathbf1_{b\in F})_{a<b\in O},\qquad q_U=((\mathbf1_{a\in U}-\mathbf1_{b\in U})/j)_{a<b\in T}.$$

Their norms and inner products satisfy

$$\langle p_F,p_H\rangle=n|F\cap H|-ir,\qquad \|p_F\|^2=i(n-i),$$
$$\langle q_U,q_V\rangle=\frac{N|U\cap V|}{js}-1,\qquad \|q_U\|^2=k_j,$$

where r=|H| and s=|V|. These identities follow by expanding the pairwise-difference sum. Define

$$v_{F,U}=p_F\oplus A_{ij}\oplus B_{ij}q_U.$$

Its squared norm is

$$d_{ij}=A_{ij}^2+i(n-i)+k_j B_{ij}^2.$$

Scale each vector by A_ij/d_ij, i.e. g=(A/d)v. Keep axis rows zero, omit the all-empty index, and let G be the Gram matrix of g. By construction G is PSD over the reals. All scalars A,d on nonzero types are strictly positive.

### 3.1 Rationality and zero entries

For two active types (i,j),(r,s), let b=b_ij and e=b_rs, ell=|F intersect H| and tau=|U intersect V|. Expansion gives the **rational** unscaled kernel

$$\langle v_{F,U},v_{H,V}\rangle=n\ell-\frac{w}{1+w}(i-b)(r-e)+wbe\frac{N\tau}{js}.$$

Although some displayed Gram coordinates involve square roots, all Gram entries are rational: the scaling product A_ij A_rs/(d_ij d_rs) is rational as well. If the full faces are disjoint, ell=tau=0 and i+r<=n. At least one old rank is at most n/2, so at least one of i-b and r-e vanishes, proving the required orthogonality. Zero rows present no exception. This algebra also explains why the two coordinates of the earlier auxiliary Gram block can be reduced to one.

### 3.2 Why the high-rank formula is natural

Subject to the disjointness relation enforced by low old ranks, the high-rank b can be chosen freely. For fixed i,j, the positive rescaled contribution is A^2/d. Maximizing it is equivalent to maximizing

$$(i+w b)^2/[i(n-i)+k_j w b^2].$$

For 0<i<n, differentiating (or Cauchy-Schwarz) gives b=(n-i)/k_j. For i=n, b=0 gives contribution 1. This optimization does not by itself impose entrywise nonnegativity; see next section.

## 4. Entrywise nonnegative version

For the 42-point example set w=7, and for high old ranks i>n/2 define the rational bound

$$L_i=\frac{\lfloor 1000\sqrt{n(2i-n)(1+w)/w}\rfloor}{1000},$$

and replace b by

$$b_{ij}=\min\{i,\max\{(n-i)/k_j,\ i-L_i\}\}.$$

This ensures 0<=b<=i and 0<=i-b<=L_i. The low ranks still use b=i. In the unscaled kernel the tag-intersection term is always nonnegative. If either old rank is low, the correction vanishes. If both are high, then ell>=i+r-n>0, and

$$\frac{w}{1+w}(i-b)(r-e)\le n\sqrt{(2i-n)(2r-n)}\le n(i+r-n)\le n\ell.$$

The second inequality is the arithmetic-geometric mean inequality. Hence every kernel entry is nonnegative. Scaling by positive numbers preserves this. The verifier independently checks the kernel for every pair of rank types at the smallest possible old and tag intersections; this proves the full statement because the coefficients of both intersections are nonnegative. The integer square root in the program avoids floating-point decisions.

For the 37-point example, the unmodified b permits negative entries. For example, old rank 8 with old overlap 1 and tag rank 1 with disjoint tags gives a strictly negative kernel. Those rows are included. This is permitted for ordinary theta but not theta-prime.

## 5. Exact normalized objective and rank

For each fixed (i,j), the old difference block sums to zero by old permutation symmetry; the tag difference block sums to zero by cyclic transitivity at that rank. Because scales depend only on ranks and the family contains all combinations of old sets and the corresponding allowed tags, the same cancellations hold for g. Its scalar coordinate is A^2/d and its squared norm is also A^2/d. Therefore, defining

$$S=\sum_{i\ge1,j\ge1}c_{ij}\frac{A_{ij}^2}{d_{ij}},$$

we have tr G=S and ||sum g||^2=S^2. Normalize W=G/S. It has trace one, is PSD and is zero on all disjoint pairs. Its objective <J,W> equals S. The exact verifier uses fractions throughout and proves S>t+200000 for the 37-point example and S>t+72000000 for the 42-point example. The reported decimal excesses are only for orientation.

The old difference space has dimension n-1, the scalar block dimension one and the tag difference space dimension N-1, so rank is at most n+N-1. For both families all pairs consisting of an old singleton and a tag singleton occur. Their scale and coefficients are nonzero and equal within that type, with b=1. Differences of these rows with a fixed tag isolate and span the old difference space; differences with a fixed old singleton span the tag difference space. Summing all singleton-pair rows isolates a nonzero scalar. Thus rank is exactly n+N-1: 36 and 41 respectively. Zero-padding and normalization preserve rank.

## 6. Weighted Hoffman transfer

Let d be the number of all faces, including empty. Extend W by zero at the empty index. For any real symmetric admissible H supported on disjoint pairs of the full family and with H1=1, let s=-lambda_min(H)>=0. The inequality s>=0 follows from the zero diagonal at a nonempty vertex. By splitting along 1 and its orthogonal complement,

$$H+sI-(1+s)J/d\succeq0.$$

Pairing with W yields 0<=s-(1+s)S/d because <H,W>=0, tr W=1. Therefore every admissible Hoffman bound ds/(1+s) is at least S>t. This proves a strict gap even after optimizing the weighted Hoffman matrix, without relying on a reverse theta/Hoffman equivalence. Ordinary Chvatal gives alpha=t. For the 42-point example, W also satisfies entrywise nonnegativity, proving theta-prime>t.

## 7. Verification, limitations, and directions

- The exact script below was executed successfully. It checks star counts, available full-length orbits, positivity of norms, every pair of active rank types for disjointness and (where claimed) nonnegativity, and the strict rational score inequalities. The proofs above establish the lift from rank types to all faces.
- Numerical parameter scans preceded these exact checks. They explored a subset of two-block cutoff families and Gram parameters, not all possible downsets or feasible SDP matrices. The 37- and 42-point bounds are upper bounds only, not proofs of minimum sizes.
- Potential further gains: normalize directions so that the old and tag coefficients lie on the line a alpha+b beta=1 with a^2+b^2=1; optimize free rank types in both blocks whenever their rank pairs cannot be disjoint; include some currently zero axis rows (requires new compatibility checks); vary both cutoff boundaries or use more rank layers; and add additional irreducible Gram blocks. None of these suggestions is asserted as a further verified reduction here.
- Seek independent derivation and Lean formalization before publication. The project and prior work are David LaPierre's; the new certificates were developed by a ChatGPT agent in this conversation. Exact arithmetic replays are not independent human review.

## 8. Self-contained verification program

Save as `verify_chvatal_h37_h42.py` and run with Python 3, without `-O` (which disables assertions). No third-party dependencies.

```python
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
```
