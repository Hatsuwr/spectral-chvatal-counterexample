# Background and conventions

This short background supplies the definitions and prior construction used by the complete proofs below. It adapts the relevant arguments from the original manuscript and makes this follow-up self-contained.

## Families, stars, and certificates

A downset, or hereditary family, $D$ contains every subset of each of its members. Its faces are sets; its used ground elements are the individual elements occurring in those faces. Write $m=|D|$, counting the empty face, $t=\max_i|\{F\in D:i\in F\}|$, and $h=\max_{F\in D}|F|$. Thus $t$ is the largest star and $h$ is the maximum face size.

The graph $G_+(D)$ has the nonempty faces as vertices and joins two disjoint faces. A feasible theta matrix $W$ is positive semidefinite, has trace one, and has $W_{FG}=0$ on disjoint pairs. Theta-prime adds entrywise nonnegativity. Its score is $s=\sum_{F,G}W_{FG}$; its matrix rank is denoted $q$. A strict certificate means $s>t$. The number of ground elements, the number of graph vertices, the maximum face size, and the matrix rank are distinct quantities.

The proofs can pad $W$ with a zero row for the empty face. Completing a family means adjoining all missing faces through a specified size and assigning zero rows and columns to the new faces. A full $r$-skeleton is the family of every subset of size at most $r$ of the entire ground set.

## Why these certificates also obstruct the weighted Hoffman bound

Under the convention in spectral Conjecture H, an admissible weighted adjacency matrix $H$ is symmetric, satisfies $H\mathbf1=\mathbf1$, and is supported on disjoint pairs of the full family, with the empty-face loop allowed. Put $\lambda=-\lambda_{\min}(H)\ge0$. The nonempty diagonal entries are zero, so the least eigenvalue cannot be positive. Splitting the constant direction from its orthogonal complement gives
$$
H+\lambda I-\frac{1+\lambda}{m}\mathbf1\mathbf1^\top\succeq0.
$$
Pair this matrix with the zero-padded feasible $W$. The $H$ term is zero, including a possible empty-face loop, and the identity term is one. Hence
$$
s\le\frac{m\lambda}{1+\lambda}.
$$
If $s>t$, every admissible weighted Hoffman bound exceeds $t$, and so does its infimum. This is a written argument; none of the new dense-layer statements is asserted to be part of an existing Lean theorem. The original conjecture is in [Ellis, Filmus and Friedgut, Section 5](https://arxiv.org/html/2609.28404v3#S5).

## The odd two-helper family used near density one half

For $j\ge2$, use $n_0=2j+1$ old points and distinct helpers $a,b$. Above an old set $F$ with $|F|\le j$, allow helper traces $\varnothing,\{a\},\{b\}$. Above larger old sets, allow only $\varnothing,\{a\}$. This explicitly defines the hereditary base $D_j$.

With
$$
u_j=\binom{2j}{j}/4^j,\qquad
m_j=5\cdot4^j,\qquad t_j=(5-u_j)4^j/2,
$$
the old stars have size $t_j$, while the two helper stars have sizes $2\cdot4^j$ and $4^j$. Thus $p_j=t_j/m_j=(5-u_j)/10<1/2$, tending to $1/2$.

Put $\kappa=(m_j-t_j)/t_j$. For proper nonempty old ranks use $y_i=i$ when $i\le j$, $y_i=(n_0-i)/\kappa$ when $i>j$, and $z_i=y_i-i/2$. Set $y_0=z_0=y_{n_0}=z_{n_0}=0$. With a sufficiently small positive rational $\varepsilon$, the matrices, repeated over helper choices, have entries
$$
\begin{aligned}
X_{FH}&=\frac{n_0}{\varepsilon}|F\cap H|
       +|F|z_{|H|}+z_{|F|}|H|
       +\varepsilon z_{|F|}z_{|H|},\\
Y_{FH}&=y_{|F|}y_{|H|}
       +\varepsilon z_{|F|}z_{|H|}.
\end{aligned}
$$
Here $F,H$ denote old parts. All rows over the old empty set are zero. To see positive semidefiniteness explicitly, let $S$ be the old-element incidence matrix and $\ell=S\mathbf1$. Then
$$
X=\varepsilon^{-1}(n_0SS^\top-\ell\ell^\top)
  +(\ell/\sqrt\varepsilon+\sqrt\varepsilon z)
   (\ell/\sqrt\varepsilon+\sqrt\varepsilon z)^\top,
\qquad Y=yy^\top+\varepsilon zz^\top.
$$
The first bracket is positive semidefinite by Cauchy–Schwarz. Part II proves that one common rational $\varepsilon$, for each fixed base, gives $Y\ge0$, $X-Y\ge0$, disjoint-pair equality, and
$$
\Delta=J-t_jA-(m_j-t_j)B>0,
\quad A=\operatorname{tr}X,\quad B=\operatorname{tr}Y,\quad
J=\mathbf1^\top X\mathbf1.
$$

For completeness, this matched pair yields a finite actual strict seed. Use all subsets of a fresh $K$-element set through rank $\lfloor p_jK\rfloor$, including the empty set; let their number be $M$ and put $P=M-1$. For nonempty tags set
$$
q_T=\frac{\sqrt K}{|T|}\mathbf1_T-\frac1{\sqrt K}\mathbf1.
$$
These vectors sum to zero, have inner products at least $-1$, and have inner product $-1$ on disjoint tags. If $x_F,y_F$ are Gram vectors for $X,Y$, use $x_F\oplus(y_F\otimes q_T)$, with zero vectors for empty tags. This gives PSD, disjoint-zero, nonnegative Gram entries. The tag-star fraction is at most $p_j$, so the product's largest star is exactly $t_jM$.

Write $R=\sum_{T\ne\varnothing}(K-|T|)/|T|$. The normalized score is $JP^2/(AP+BR)$. The binomial cutoff argument in Part I gives $P/M\to1$ and $R/P\to(1-p_j)/p_j$. Therefore
$$
\frac{\mathrm{score}}M\longrightarrow
\frac{J}{A+B(m_j-t_j)/t_j}>t_j,
$$
where the strict inequality is equivalent to $\Delta>0$. For a sufficiently large finite $K$, this is an actual finite theta-prime seed with largest-star fraction exactly $p_j$. This justifies the order of choices used in the near-half corollary. Its rank is finite and is fixed before the eventual ground size varies.
