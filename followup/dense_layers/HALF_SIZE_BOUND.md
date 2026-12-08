# A universal half-size theta bound and the passive-route boundary

Copyright (c) 2026 Hatsuwr and contributors. This research note is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

## Conclusion and prior result

Let D be a finite hereditary family with $m=|D|\ge2$, and let $G_+(D)$ have the nonempty faces as vertices, adjacent when disjoint. Then
$$
\vartheta'(G_+(D))\le\vartheta(G_+(D))
\le\lfloor m/2\rfloor\le m/2.                       \tag{1}
$$

The proposed Harris–Hall matrix argument correctly proves the m/2 bound. The integer strengthening follows directly from Berge's standard disjoint-pair partition theorem, stated as Theorem 4 and proved as Theorem 13 in the arXiv v1 version of Frankl–Kupavskii [1]. Their Theorem 5 also supplies the bipartite disjoint matching used below. This note makes no novelty claim for (1).

## 1. Audit of the Harris–Hall proof

Work in the full Boolean cube on a finite ground set V. Write
$$
D^\star=\{V\setminus A:A\in D\}.
$$
This is the family of complements, not the set-theoretic complement of D. It is increasing and has size m.

For every increasing family U, the Harris–Kleitman correlation inequality gives
$$
\frac{|D\cap U|}{m}\le\frac{|U|}{2^{|V|}}
\le\frac{|D^\star\cap U|}{m}.                        \tag{2}
$$
The first inequality is for an increasing and a decreasing event; the second is for two increasing events. The finite-cube inequality is recalled in [1, Theorem 2]; Harris's original paper is [2].

For any subfamily $\mathcal A\subseteq D$, let $U=\mathcal A^\uparrow$. In the bipartite graph with two copies of D and edges joining disjoint sets, complementation identifies its neighborhood with $D^\star\cap U$. Consequently
$$
|N(\mathcal A)|=|D^\star\cap U|
\ge|D\cap U|\ge|\mathcal A|.
$$
Hall's theorem [3] gives a permutation $\pi:D\to D$ with $A\cap\pi(A)=\varnothing$ for every A.

Let P be its permutation matrix and put $H=(P+P^\top)/2$. Then H is symmetric, nonnegative, and doubly stochastic; its support consists of disjoint pairs. The only possible diagonal support is the empty face. Since P is orthogonal,
$$
x^\top Hx=x^\top Px\ge-\|x\|^2.
$$
Also $H\mathbf1=\mathbf1$. Decomposing along $\mathbf1$ and its orthogonal complement therefore proves
$$
K=I+H-\frac2m\mathbf1\mathbf1^\top\succeq0.           \tag{3}
$$

Take any feasible trace-one PSD theta matrix W on $G_+(D)$ and pad it by a zero empty row and column. The disjoint-pair constraints, together with that zero row, imply $\langle H,W\rangle=0$, including a possible empty-face loop. Pairing the PSD matrices in (3) gives
$$
0\le\langle K,W\rangle
 =1-\frac2m\langle\mathbf1\mathbf1^\top,W\rangle.
$$
This proves the m/2 bound. Entrywise nonnegativity of W is not used.

No hidden diagonal or empty-face assumption is missing: padding the empty row is essential and is explicitly present.

## 2. The stronger integer bound from Berge's theorem

Berge's theorem says that when m is even, D can be partitioned into disjoint pairs; when m is odd, $D\setminus\{\varnothing\}$ can be so partitioned [1, Theorem 4].

After deleting the empty face, this gives a clique partition of $G_+(D)$ with exactly $\lfloor m/2\rfloor$ blocks. In the even case one block is a singleton, coming from the pair containing the empty face; in the odd case every block is a disjoint pair.

For completeness, the resulting theta bound is elementary. Represent W as the Gram matrix of vectors $u_A$. Within each block the vectors are orthogonal. If $v_i$ is their sum in block i and $k=\lfloor m/2\rfloor$, then
$$
\left\|\sum_Au_A\right\|^2
=\left\|\sum_{i=1}^{k}v_i\right\|^2
\le k\sum_i\|v_i\|^2
=k\sum_A\|u_A\|^2=k.
$$
The left side is the theta objective and the last equality is trace normalization. This proves (1). Full cubes show that the m/2 bound can be attained.

## 3. Consequence for one fixed passive seed

Let a fixed seed D have m faces, largest star t, and a strict certificate of score $s>t$. For any tag downset E with M faces and largest star U, its passive product witness has score sM, while the exact largest product star is
$$
\max\{tM,mU\}.
$$
Thus this particular witness is strict exactly when
$$
\frac UM<\frac sm.                                  \tag{4}
$$
Zero-extension after skeleton completion leaves the score unchanged and can only increase stars.

By (1), $s/m\le1/2$. Therefore the density restriction in the shifted-cutoff theorem is naturally bounded by one half. But this universal non-strict inequality alone does not settle a hypothetical equality case $s/m=1/2$, and it does not prove a global half-skeleton impossibility theorem.

For any **fixed seed with $s/m<1/2$**, cutoffs with $k_N/N\to1/2$ do fail for all sufficiently large N. Indeed, for
$$
E_N=\{T\subseteq[N]:|T|\le k_N\},
$$
its tag-star density is
$$
\frac{U_N}{M_N}
=\frac1N\,\mathbb E[|T|]\longrightarrow1/2.           \tag{5}
$$
One way to verify (5), even if the cutoff approaches one half from below at a non-central scale, is to fix eta>0. Eventually the cutoff contains the layer at $(1/2-\eta/2)N$; the total mass at ranks at most $(1/2-\eta)N$, relative to that layer, decays exponentially by the strict entropy gap. Hence the rank divided by N tends to one half. Equation (4) then fails eventually, already before completion.

## 4. The explicit cycle seed

For the changed-tag 89-point seed used in the offset-23 theorem, exact rational data give
$$
\frac sm=0.408468245257918789\ldots<\frac{41}{100}.
$$
The displayed decimal is descriptive. A short exact proof of the upper bound uses
$$
A=106379706024062218,\qquad
J=348943381298449902756,
$$
the base count 8030, and
$$
100J<41\cdot8030A.
$$
Since the seed's score is $JP^2/(AP+BR)$, with $P=M-1$ and $B,R\ge0$,
$$
\frac{s}{8030M}
\le\frac{J}{8030A}\frac PM
<\frac{41}{100}.
$$

For the standard half cutoff $k_N=\lfloor N/2\rfloor$, there is even a simple finite guarantee. Put
$$
u_j=\binom{2j}j/4^j.
$$
Direct binomial symmetry gives
$$
\frac{U_N}{M_N}
=
\begin{cases}
[2(1+u_j)]^{-1},&N=2j,\\
(1-u_j)/2,&N=2j+1.
\end{cases}
$$
The sequence $u_j$ decreases. The exact comparisons
$$
u_7=\frac{429}{2048}<\frac9{41},\qquad
u_{10}=\frac{46189}{262144}<\frac9{50}
$$
show that $U_N/M_N>41/100$ for every even $N\ge14$ and every odd $N\ge21$. In particular, **every standard half cutoff with $N\ge20$ already defeats this fixed passive witness before completion**. This finite statement is sufficient, and no claim about other Gram matrices on the same families is made.

The earlier near-half-density corollary uses a different seed for each target density alpha. The present fixed-seed obstruction is compatible with that nonuniform construction.

## Primary references

[1] Peter Frankl and Andrey Kupavskii, “Perfect matchings in down-sets,” arXiv:2201.03865 (2022); published in Discrete Mathematics (2023), DOI 10.1016/j.disc.2023.113323. The theorem numbering here refers to arXiv v1: Theorems 2, 4, 5 and the proof of Theorem 13.
https://arxiv.org/html/2201.03865v1
https://doi.org/10.1016/j.disc.2023.113323

The paper credits the one-family disjoint-pair theorem to C. Berge, unpublished manuscript (1980). The original unpublished manuscript was not independently retrieved; attribution here is through the stated and proved result in [1].

[2] T. E. Harris, “A lower bound for the critical probability in a certain percolation process,” Proceedings of the Cambridge Philosophical Society 56 (1960), 13–20.
https://doi.org/10.1017/S0305004100034241

[3] P. Hall, “On Representatives of Subsets,” Journal of the London Mathematical Society s1-10 (1935), 26–30.
https://doi.org/10.1112/jlms/s1-10.37.26

This explanatory note supplies a prior upper bound and a limitation of the specified fixed passive witness. It does not settle the general density-one-half boundary.

