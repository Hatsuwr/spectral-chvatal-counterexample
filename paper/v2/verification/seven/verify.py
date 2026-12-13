"""Exact enumeration and ordinary theta checks for all ideals on up to seven labels."""
from collections import Counter
from functools import cache
from fractions import Fraction
from math import lcm
from pathlib import Path
import json
import gzip

HERE = Path(__file__).resolve().parent

def require(test, reason):
    if not test:
        raise ValueError(reason)

def bits(x):
    """Positions of the set bits in a nonnegative integer."""
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b

STAR = [sum(1 << f for f in range(128) if f & (1 << i)) for i in range(7)]
RANK = [sum(1 << f for f in range(128) if f.bit_count() == r) for r in range(8)]
DOWN = [sum(1 << g for g in range(64) if f & g == g) for f in range(64)]
SINGLE = sum(1 << (1 << i) for i in range(6))

@cache
def swap_masks(i,j):
    if i > j:
        i,j = j,i
    return STAR[i] & ~STAR[j], STAR[j] & ~STAR[i], (1<<j) - (1<<i)

def swap(d,i,j):
    """Permute labels i and j in an encoded family."""
    a,b,k = swap_masks(i,j)
    return (d & ~(a|b)) | ((d & a) << k) | ((d & b) >> k)

def canonical(d,n):
    """An isomorphic representative. Sort by incidence counts at each rank,
    then minimize over all permutations within groups with identical counts."""
    sig = [tuple((d & STAR[i] & RANK[r]).bit_count() for r in range(2,n+1))
           + ((d & STAR[i]).bit_count(),) for i in range(n)]
    for i in range(n):
        j = min(range(i,n), key=sig.__getitem__)
        if i != j:
            sig[i],sig[j] = sig[j],sig[i]
            d = swap(d,i,j)
    # Allow every image of position i among still interchangeable positions.
    orbit = {d}
    for i in range(n):
        js = [j for j in range(i+1,n) if sig[i] == sig[j]]
        if js:
            old = tuple(orbit)
            for j in js:
                orbit.update(swap(x,i,j) for x in old)
    return min(orbit)

def sections():
    """Orderly generation by adding one minimal missing face."""
    current = {0}
    while current:
        yield from sorted(current)
        nxt = set()
        for a in current:
            for f in bits(((1<<64)-1) ^ a):
                b = a | (1<<f)
                if not DOWN[f] & ~b:
                    nxt.add(canonical(b,6))
        current = nxt

def pack(d, target):
    nonmax = 0
    for i,s in enumerate(STAR):
        nonmax |= (d & s) >> (1<<i)
    reachable = {0}
    for f in bits(d & ~nonmax & ~1):
        for u in tuple(reachable):
            if not u & f:
                if (u|f) & target == target:
                    return True
                reachable.add(u|f)
    return False

def search(a,counts):
    """Enumerate possible upper sections given the lower section a."""
    if a & SINGLE != SINGLE:
        return
    allowed = a & ~sum(1 << (63-f) for f in bits(a))
    lowstars = [(a & s).bit_count() for s in STAR[:6]]
    avoid = [~s for s in STAR[:6]]
    stack = [(0,allowed)]
    while stack:
        lo,free = stack.pop()
        counts['nodes'] += 1
        hi = lo | free
        tied = 0
        for j,m in enumerate(avoid):
            if (hi & m).bit_count() < lowstars[j]:
                break
            if (lo & m).bit_count() <= lowstars[j]:
                tied |= 1<<j
        else:
            if not a & (1 << (63-tied)) or lo & (1 << tied):
                continue
            if free:
                # Largest binary index is inclusion-maximal among undecided faces.
                f = free.bit_length()-1
                stack.append((lo,free ^ (1<<f)))
                stack.append((lo | DOWN[f],free & ~DOWN[f]))
                continue
            counts['leaves'] += 1
            d = a | (lo<<64)
            if not pack(d,64 | tied):
                counts['unpacked'] += 1
                yield d

def cover(fs,t,den,rows):
    """Check a rational disjoint-pack cover, cleared to a common denominator."""
    require(type(den) is int and den > 0, 'invalid denominator')
    total = 0
    seen = dict.fromkeys(fs,0)
    for wt,*clique in rows:
        require(type(wt) is int and wt > 0 and clique, 'invalid weight or empty clique')
        used = 0
        for f in clique:
            require(type(f) is int and f in seen and not f & used, 'invalid disjoint pack')
            used |= f
            seen[f] += wt
        total += wt
    require(total <= t*den and min(seen.values()) >= den, 'bad cover mass or coverage')

def dual(fs,t,rows):
    """Check that tI-J+Y is PSD for Y supported only on disjoint pairs."""
    ix = {f:i for i,f in enumerate(fs)}
    y = {}
    for f,g,s in rows:
        require(type(f) is type(g) is int and f in ix and g in ix and f < g
                and not f & g and (f,g) not in y, 'unexpected or repeated edge')
        y[f,g] = Fraction(s)
    den = lcm(*(z.denominator for z in y.values()))
    n = len(fs)
    a = [[-den]*i + [(t-1)*den] for i in range(n)]  # lower triangle
    for (f,g),z in y.items():
        a[ix[g]][ix[f]] += z.numerator * (den // z.denominator)

    # Fraction-free symmetric elimination. Division by any positive number
    # preserves the PSD test. The previous nonzero pivot keeps entries small.
    old = 1
    for k in range(n):
        p = a[k][k]
        require(p >= 0, 'negative pivot')
        if not p:
            require(all(a[i][k] == 0 for i in range(k+1,n)), 'nonzero column at zero pivot')
            continue
        for i in range(k+1,n):
            for j in range(k+1,i+1):
                a[i][j],r = divmod(p*a[i][j] - a[i][k]*a[j][k],old)
                require(not r, 'nonintegral division')
        old = p

def certificates():
    verified = set()
    tallies = Counter()
    with gzip.open(HERE/'certificates.jsonl.gz','rt',encoding='ascii') as stream:
        for line in stream:
            raw,code,rows = json.loads(line)
            d = int(raw,16)
            require(1 < d < 1<<128 and d & 1, 'bad face mask')
            key = canonical(d,7)
            require(key not in verified, 'repeated certificate')
            fs = list(bits(d & ~1))
            t = max((d & s).bit_count() for s in STAR)
            if code == 'dual':
                dual(fs,t,rows)
                tallies['duals'] += 1
            else:
                cover(fs,t,code,rows)
                tallies['covers'] += 1
            verified.add(key)
    return verified,tallies

def batch(lower):
    counts = Counter()
    survivors = set()
    for a in lower:
        counts['sections'] += 1
        for d in search(a,counts):
            survivors.add(canonical(d,7))
    return survivors,counts

def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=1, help='parallel search processes')
    args = parser.parse_args()
    require(args.workers >= 1, 'invalid worker count')
    verified,totals = certificates()
    print('Exact certificate checks:',dict(totals),flush=True)
    lower = list(sections())
    print('Six-label sections:',len(lower),flush=True)
    needed = set()
    jobs = [lower[i:i+32] for i in range(0,len(lower),32)]
    if args.workers == 1:
        results = map(batch,jobs)
    else:
        from concurrent.futures import ProcessPoolExecutor
        pool = ProcessPoolExecutor(args.workers)
        results = pool.map(batch,jobs)
    for surviving,counts in results:
        require(surviving <= verified, 'missing upper bound for a surviving orbit')
        needed.update(surviving)
        totals.update(counts)
        if totals['sections'] % 2048 == 0:
            print('Processed',totals['sections'],'sections',flush=True)
    if args.workers > 1:
        pool.shutdown()
    require(needed == verified, 'unused certificates')
    print('PASS',dict(totals),'orbits',len(needed))

if __name__ == '__main__':
    main()
