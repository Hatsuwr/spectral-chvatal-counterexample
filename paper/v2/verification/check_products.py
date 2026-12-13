"""Exact arithmetic for the three original products and the fixed-pair bounds.
Run python check_products.py with Python 3.10+ and the standard library.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("Use Python without -O or -OO.")


def cycle_boundary():
    # Count labeled words by first bit, last bit, weight and adjacent 11 pairs.
    states = {(b,b,b,0): 1 for b in (0,1)}
    for length in range(2,75):
        nxt = Counter()
        for (a,b,k,j), mult in states.items():
            for c in (0,1):
                if k+c <= 32 <= k+c+74-length:
                    nxt[a,c,k+c,j+b*c] += mult
        states = nxt
    assert sum(states.values()) == comb(74,32)
    boundary = sum(x for (a,b,k,j),x in states.items() if j+a*b >= 11)
    assert boundary == sum(Q(74,j)*comb(31,j-1)*comb(41,j-1) for j in range(1,22))
    return boundary


def product(name, v, helpers, cutoff, low, high, c, d, root, N, layers,
            expected, rank, gap_bound):
    """gamma=c/d, epsilon=1/root^2. Scale the base Gram vectors by 2*d*root."""
    D = {u | (h << v) for u in range(1 << v)
         for h in (low if u.bit_count() <= cutoff else high)}
    assert all(x & ~(1 << i) in D for x in D for i in range(v+helpers))
    counts = Counter((x & ((1 << v)-1)).bit_count() for x in D)
    stars = [sum((x >> i) & 1 for x in D) for i in range(v+helpers)]
    m, t = len(D), max(stars)
    assert (m,t) == expected and stars[:v] == [t]*v
    K = 2*d*root**2
    y = [2*d*i if 2*i < v else 2*c*(v-i) for i in range(v+1)]
    z = [y[i]-d*i for i in range(v)] + [0]
    r = v//2+1
    assert K+z[1] > 0 and y[1]*z[r] != y[r]*z[1]
    assert rank == v+2*(N-1) and layers[1] == N
    A = B = radial = 0
    for i, mult in counts.items():
        # The old-star counts are equal, so every contrast column sums to zero.
        f = K*i+z[i]
        radial += mult*f
        A += mult*(K*K*i*(v-i)+f*f)
        B += mult*((root*y[i])**2+z[i]**2)
        for j in counts:
            Y = root**2*y[i]*y[j]+z[i]*z[j]
            for k in range(max(0,i+j-v),min(i,j)+1):
                X = K*K*(v*k-i*j)+f*(K*j+z[j])
                assert X >= Y >= 0
                if k == 0:
                    assert X == Y
    J = radial**2
    # Each layer is invariant under a transitive action on tag points.
    # Incidence is therefore constant and the marker sum vanishes per layer.
    assert all(i*h % N == 0 and h <= comb(N,i) for i,h in enumerate(layers))
    M = sum(layers)
    P = M-1
    U = sum(i*h//N for i,h in enumerate(layers))
    R = sum(Q(h*(N-i),i) for i,h in enumerate(layers) if i)
    assert m*U < t*M
    score = J*P**2/(A*P+B*R)
    gap = score-t*M
    assert gap > gap_bound*M
    print(name, "base stars", stars, "tag count", M, "tag star", U,
          "product star", t*M, "rank", rank, "gap per tag (display)", float(gap/M))
    if N == 78:
        assert stars[v:] == [1124,1124,562]
        assert (A,B,J) == (126290108388015,8077038255,218250183064396681)
        assert M == 32139719038260738763842 and P > 10**22
        assert U == sum(comb(77,i) for i in range(33))
        assert Q(U,M) < Q(2011,5000) < Q(t,m)
        assert R/P < Q(14957,10000) and t*(A+B*R/P)/P < 1
        assert 10000*(J-t*A)-14957*t*B == 1023748509520
        assert t*M == 55537434498114556583918976
        assert m*M-1 == 138072232988368133729465231
        maximal = sum(all((x | (1 << j)) not in D for j in range(v+helpers)
                          if not (x >> j & 1)) for x in D)
        assert maximal*layers[-1] == 7206336798387426000353780
        fixed_pair(A,B,J,t,m)
    if N == 74:
        assert M == 2727735499580241228837 and gap_bound*M > Q(3,2)**88


def fixed_pair(A,B,J,t,m):
    p = Q(t,m)
    assert p == Q(72,179) and 1/(p*(p-Q(1,2400))) < 7
    assert Q(10,9)*Q(72,35)/(p-Q(1,2400))**2 < 15
    assert 2430*Q(7,10)**80 < Q(1,10**5)
    assert Q(22,2400)+Q(1,10**5) < Q(19,2000)
    slack = J-t*A-(m-t)*B
    assert slack == 133935667921
    net = slack-t*B*Q(19,2000)
    assert net == Q(33575198173,25) and net*comb(2400,3) > t*(A+2*B)

    # Evaluate the piecewise-linear cutoff envelope at the crossing point.
    assert 2*A-77**2*B == 204691456962135
    margins = {}
    for N in range(1,78):
        target = max(1, p*N)
        size = weight = reciprocal = 0
        mu, nu = 1, N-1
        for j in range(1,N+1):
            h = comb(N,j)
            size += h
            weight += j*h
            reciprocal += Q(h*(N-j),j)
            old_mu, old_nu = mu, nu
            mu, nu = Q(weight,size), reciprocal/size
            if mu >= target:
                value = nu if j == 1 else old_nu+(nu-old_nu)*(target-old_mu)/(mu-old_mu)
                margins[N] = max(t, Q(m,N)*target)*(A+B*value)-J
                break
    assert len(margins) == 77 and min(margins.values()) == margins[77]
    assert margins[77] == Q(279310532174925245022258564180519317447,
                            657973983163140518799737302165) > 424500875
    print("Fixed pair: cutoff threshold constants and all 77 secant comparisons passed.")


if __name__ == "__main__":
    product("92", 11,3,4, (0,1,2,3,4),(0,), 2,3,64, 78,
            [comb(78,i) for i in range(34)], (4296,1728), 165, Q(9785412,10**12))
    split = sum(comb(36,j)*comb(36,33-j) for j in range(34) if max(j,33-j) >= 23)
    product("89 split", 13,4,5, set(range(16))-{13,14,15},(0,1,2), 5,7,128, 72,
            [comb(72,i) for i in range(33)]+[split], (48376,20228), 155, Q(2788699012,10**15))
    product("89 cycle", 11,4,4, set(range(0,16,2))|{1},(0,1), 9,13,128, 74,
            [comb(74,i) for i in range(32)]+[cycle_boundary()], (8030,3280), 157,
            Q(2163190965,10**15))
