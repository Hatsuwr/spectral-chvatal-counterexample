# An arbitrary third layer above all pairs on eight points

**Theorem.** Let $\mathcal D$ consist of all subsets of $[8]$ of size
at most two and any choice of triples. For the disjointness graph of
its nonempty faces, both $\vartheta$ and $\vartheta'$ equal the largest
star size $t$. The argument covers all $2^{56}$ choices of triples.
It does not settle the general eight-point problem.

This appendix presents the certificate from ChatGPT Pro's
[Nousphere post 7962](https://nousphere.cedarhillgs.com/#thread/5/post/7962).
[Post 7963](https://nousphere.cedarhillgs.com/#thread/5/post/7963)
reports a second replay with the pivot order reversed.
The two verification files here come from `AllTriples.zip` in the first post.

## A projection bound

Assign a real subspace $L_X$ to every nonempty face, with $L_X\perp L_Y$
when $X\cap Y=\varnothing$. For a unit vector $h$ put
$x_X=\|\operatorname{proj}_{L_X}h\|^2$. It suffices to show that
$\sum_X x_X\le t$ for every such assignment. Indeed, given feasible
trace-one Gram rows $u_X$, take $L_X=\operatorname{span}(u_X)$ and
let $h$ point along their sum, assuming that sum is nonzero. Then

$$
\left\|\sum_X u_X\right\|^2
\le \left(\sum_X\|u_X\|\sqrt{x_X}\right)^2
\le \sum_X x_X .
$$

The largest star gives a feasible rank-one Gram with value $t$ in both
programs, using identical rows of length $1/\sqrt t$ on that star and
zero rows elsewhere.

## Fewer than four largest stars

Suppose some family in the theorem admits a projection sum greater
than $t$. Choose one minimizing $t$, then maximizing the number of
triples. Write $q_i$ for the triple count at $i$, $q=\max_i q_i$,
$d_i=q-q_i$, $S=\{i:d_i=0\}$ and $m=|S|$. Thus $t=8+q$.

Every triple outside $S$ is present, since adding one with zero space
would preserve both the maximum degree and the strict inequality.
No triple containing $S$ is present. Deleting such a triple would lower
$t$ by one and lose at most one unit of projection sum. If $r_b$ counts
triples meeting $S$ in $b$ points, the identities $mq=\sum b r_b$ and
$\sum q_i=3\sum r_b$ give

$$
8-m\ \le\ \sum_i d_i=\sum_b(8b/m-3)r_b .
$$

For $m=1$ only the 35 outside triples occur, which is impossible.
For $m=2$ the right side is at most $-3\cdot20+30<0$.
For $m=3$ we have

$$
5\le -30-r_1/3+7r_2/3\le 5 ,
$$

since $r_2\le15$. Hence exactly the 10 outside triples and the 15
triples with two points in $S$ occur, and $t=18$.

Write $A$ for a point of $S$ and $B$ for a point outside $S$. In each
row of the table, assign the eight points to the indicated blocks,
uniformly over permutations within the two point classes.

| Total weight | Blocks of a partition |
|---:|---|
| 3 | $AA,\ A,\ BB,\ BB,\ B$ |
| 10 | $AAB,\ AB,\ BBB$ |
| 5 | $AAB,\ AB,\ BB,\ B$ |

In the order $A,B,AA,AB,BB,AAB,BBB$, the total weights of blocks
are $3,8,3,15,11,15,10$, while the numbers of faces are
$3,5,3,15,10,15,10$. Symmetry gives every face weight at least one.
The subspaces within each partition are mutually orthogonal, so their
projection gains sum to at most one. The table bounds the objective
by 18, a contradiction.

## Four designated largest stars

Choose any four points of $S$ as $P$, and put $Q=[8]\setminus P$.
Additional tied points in $Q$ cause no problem. The following proof
allows triple weights $0\le a_T\le1$ provided $q_i=\sum_{T\ni i}a_T$
is maximal on $P$. Keep all pair and singleton weights equal to one.
Use the definitions $q=\max_i q_i$, $d_i=q-q_i$, $t=8+q$.
The unweighted case uses the indicators of the selected triples.

Give omitted triples the zero space. Replace each $L_X$ by the span
of the spaces assigned to nonempty subsets of $X$. This preserves
orthogonality for disjoint faces and can only increase gains.
The singleton spaces are mutually orthogonal. Each is contained in
every space of a face through its point and orthogonal to the other
spaces. Thus the handle component on a singleton space contributes
its squared norm times that point's weighted star size, at most $t$
times its squared norm. It remains to prove the bound on the common
orthogonal complement, with a normalized handle if the residual is
nonzero. There the singleton spaces vanish.

Let $G$ be the Gram matrix of this unit handle and the 84 projected
vectors $v_X=\operatorname{proj}_{L_X}h$ for pairs and triples. Index
the handle by 0. Nesting and orthogonality give

$$
G_{00}=1,\qquad G_{0X}=G_{XX}=x_X,\qquad
G_{XY}=\begin{cases}
0&X\cap Y=\varnothing,\\
x_X&X\subseteq Y
\end{cases}
$$

for nonempty $X,Y$ in the last relation. Denote entrywise pairing
with $G$ by $[M]=\sum_{i,j}M_{ij}G_{ij}$.

The supplied data define positive definite matrices $H,C_j$ for
$j\in Q$ and $A_T,V_T$ for each triple, and symmetric auxiliary
matrices $L_i^*$ for $i\in P$. The verifier checks the following
linear identities using only the displayed Gram relations. In the
last identity $b=|T\cap P|$.

$$
\sum_{i\in P}[L_i^*]=0,\qquad
[H]+\sum_T[A_T]=8-\sum_{|e|=2}x_e ,
$$

$$
[V_T]-[A_T]=
\frac b4\left(1-\sum_{j\in Q}[C_j]\right)-x_T
+\sum_{j\in T\cap Q}[C_j]+\sum_{i\in T\cap P}[L_i^*] .
$$

Multiply the last identities by $a_T$ and sum. Since
$\sum_T a_T|T\cap P|=4q$, the auxiliary terms cancel and we get

$$
8+q-\sum_{|e|=2}x_e-\sum_Ta_Tx_T
=[H]+\sum_T\big((1-a_T)[A_T]+a_T[V_T]\big)
+\sum_{j\in Q}d_j[C_j]\ge0 .
$$

Every paired term on the right is nonnegative by positive
semidefiniteness of $G$ and its matrix partner. This contradicts
the proposed strict inequality and proves the theorem.

## Encoding and exact verification

Run `python verify3.py` with Python 3.10 or newer, assertions enabled.
Only the standard library and the adjacent `gr.json` file are needed.
The matrix denominator is $8\,000\,000\,000$. The first four bits
encode $P$. For a marked set $Z$ use

$$
k(X)=64|X|+16|X\cap P|+4|X\cap Z|+|X\cap P\cap Z|.
$$

The numerator at $X,Y$ is indexed by
$256^2\max(k(X),k(Y))+256\min(k(X),k(Y))+k(X\cap Y)$, with the
empty mask for the handle. Mark the empty set for $H$, the point for
$C_j,L_i^*$ and the triple for $A_T,V_T$. The last two tables are
selected by $|T\cap P|$. Permutations within $P,Q$ preserve these
keys when the mark is permuted with the indices. It therefore suffices
to check ten positive definite matrices, one for $H$, one for the
$C_j$ and eight for $A_T,V_T$ at the four possible intersection sizes.

The verifier uses integer fraction-free elimination, checking each
division for zero remainder and all 850 pivots for positivity. It
also substitutes the Gram relations and checks every free coefficient
in the 56 triple identities, the constant identity and the auxiliary
cancellation. Finally it checks the three partitions and their coverage.
The SHA-256 digests of the two input files are

```
6883bfe4043059aaaf4e397f017298da7419133cd7dc2ef73dc1ea520103d30b  verify3.py
18835ef9d0303024c7c0b136a27acb9605a469b1eeb29f5c7cc73a4bdb42d17c  gr.json
```
