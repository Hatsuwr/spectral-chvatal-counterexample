# Three tied stars on eight points

Run `python three_check.py` here with Python 3.10 or newer and assertions
enabled. The program uses only the standard library. It enumerates the
four possible link-size tuples, then checks the two dual certificates.
The classification from those tuples to the two families is given below.

The checker and data are the original files from ChatGPT Pro's
[Nousphere post 7572](https://nousphere.cedarhillgs.com/#thread/5/post/7572),
archive `H8_four_stars.zip`. Its SHA-256 manifest gives

```
fa74716fb89399d2c0a67b18f9a4a45ad3a70f883fee0b5fd36dfdd1be69a8d4  three_check.py
125d4e0f8b810076090588606132430c62c04efc24961768d87b00ca9967467e  three.json
```

## Link classification

Let the three maximum-degree labels be the roots, with common degree
$t$, and write $U$ for the other five points. Assume all subsets of $U$
are faces, the three roots together are absent, and there is no
complementary pair of faces. For each root $i$ let $X_i$ be its link on
$U$ and $P_i$ the link of the other two roots together. Write $x_i,p_i$
for their sizes and label the roots so $p_1\le p_2\le p_3$.

The degree equations give $x_i=p_i+g$ with $g=t-\sum p_i$.
Since $X_i$ contains $P_j$ for each $j\ne i$, $g\ge p_3-p_1$.
No member of $X_i$ has its complement in $P_i$, so $2p_i+g\le32$.
Let $f(k)$ be the sum of the $k$ smallest cardinalities in the
five-dimensional Boolean lattice, with multiplicities. Each point of
$U$ occurs 16 times before counting the six links and at most $t-1$
times in all. Therefore

$$R=5(t-17)-\sum_i(f(p_i)+f(x_i))\ge0.$$

The checker loops over the ordered triples in $[0,16]^3$ and the integers
$p_3-p_1\le g\le32-2p_3$. Four possibilities remain.

| $p_1,p_2,p_3$ | $g$ | $R$ |
|---|---|---|
| 14,15,15 | 1 | 0 |
| 15,15,15 | 0 | 2 |
| 15,15,15 | 1 | 1 |
| 16,16,16 | 0 | 5 |

Write $K$ for all subsets of $U$ of size at most two. It has 16 members,
each point has degree five, and taking all six links equal to $K$ gives
outside degrees 46.

* When $g=0$, inclusions and sizes force all six links to coincide.
  At size 15 each link degree would be at most four, contradicting
  $f(15)=23$. At size 16 the upper bound of five per point and
  $f(16)=25$ force $K$.
* In the first row every link minimizes incidence and all outside degrees
  equal 44. But $X_1=P_2=P_3$ omit the same edge of $K$, reducing its
  endpoints' degrees by at least three.
* In the third row at most one incidence above the minima is allowed.
  A triple in any $P_i$ forces one in two singleton links, already too
  expensive. A singleton link with one excess incidence exchanges an
  edge of $K$ for a triple. Both pair links it contains also omit the
  edge. Each endpoint then loses at least two incidences net, although
  using the one excess requires every outside degree to equal 45.
  Thus all $X_i=K$ and the $P_i$ omit one edge each. These three
  edges must cover the five points, hence are $ab,ac,de$ up to relabeling.

## Checking the two matrices

Bits 0 through 4 denote $a,b,c,d,e$ and bits 5 through 7 denote the
roots. List nonempty faces in increasing mask order. The denominator
$D$ and coefficients of each record encode the integer matrix
$D(tI-J)+tY$, where $Y$ is symmetric, supported on disjoint pairs and
specified in lexicographic order of their two indices, smaller first.

The three root-star indicators are null vectors. At $t=48$ there is
another, the indicator of faces containing two roots. On the root
singleton rows, augmented at $t=48$ by the first root pair, these
columns form a unit triangular matrix. They therefore complete the
remaining standard basis vectors to a basis. In this basis the only
nonzero block is the principal submatrix on the remaining coordinates.
Exact fraction-free elimination gives the following results.

| Faces excluding empty | $t$ | Outside degrees | Contact dimension | Positive pivots |
|---|---|---|---|---|
| 127 | 48 | 46,46,46,46,46 | 4 | 123 |
| 124 | 46 | 44,45,45,45,45 | 3 | 121 |

The resulting positive semidefinite matrices certify both upper bounds.
This calculation treats the three-root case under the hypotheses above.
The full eight-point problem remains open.
