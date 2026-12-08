# Singleton support imposes a rank cost

This short companion observation explains the zero singleton rows in the fixed-rank dense-layer constructions. It applies to every finite family containing all of its used singletons, including every hereditary family. It is independent of the near-half construction constants and makes no claim of novelty.

## Statement

Let $n\ge1$, and let $\mathcal F\subseteq 2^{[n]}$ contain $\{i\}$ for every $i\in[n]$. Put

$$
m=|\mathcal F|,\qquad
t_i=|\{F\in\mathcal F:i\in F\}|,\qquad
t=\max_i t_i.
$$

Let $M$ be a real positive-semidefinite matrix indexed by $\mathcal F$, with $\operatorname{tr}M=1$ and $M_{FH}=0$ whenever $F\cap H=\varnothing$. Write

$$
s=\mathbf1^T M\mathbf1,\qquad
q=\operatorname{rank}M,
$$

and let $k$ be the number of positive diagonal entries $M_{\{i\},\{i\}}$ among the singleton rows. If $s>t$, then

$$
q\ge k+1.
$$

Consequently a strict certificate of rank $q$ has at least $\max(0,n-q+1)$ zero singleton diagonal entries. If every singleton diagonal is positive, its rank is at least $n+1$. Entrywise nonnegativity is not needed for these conclusions.

## Proof

Choose Gram vectors $v_F$ spanning a $q$-dimensional real Euclidean space. The $k$ nonzero singleton vectors are pairwise orthogonal, because distinct singletons are disjoint. Normalize them to orthonormal vectors $e_i$, indexed by the set $I$ of those singletons. For every $F$, write

$$
v_F=\sum_{i\in I} a_{Fi}e_i+z_F,
\qquad z_F\perp \operatorname{span}\{e_i:i\in I\}.
$$

If $i\notin F$, disjointness of $F$ and $\{i\}$ gives $a_{Fi}=0$. Cauchy--Schwarz on each star therefore gives

$$
\begin{aligned}
\left\|\sum_F\sum_{i\in I}a_{Fi}e_i\right\|^2
&=\sum_{i\in I}\left(\sum_{F\ni i}a_{Fi}\right)^2\\
&\le\sum_{i\in I}t_i\sum_{F\ni i}a_{Fi}^2\\
&\le t\sum_F\sum_{i\in I}a_{Fi}^2.
\end{aligned}
$$

If $q=k$, the singleton vectors span the entire Gram space, so every $z_F=0$. Since $\sum_F\|v_F\|^2=\operatorname{tr}M=1$, the displayed inequality implies $s\le t$, contradicting strictness. We already have $q\ge k$ from orthogonality, and hence $q\ge k+1$.

## A quantitative trace-mass version

Let

$$
R=\sum_F\|z_F\|^2.
$$

The singleton-span and orthogonal components are perpendicular even after summing over $F$. The previous bound and Cauchy--Schwarz on the $m$ vectors $z_F$ imply

$$
s\le t(1-R)+mR=t+(m-t)R.
$$

For a strict certificate, $m>t$: otherwise the universal bound $s\le m\operatorname{tr}M=m$ would preclude $s>t$. Thus

$$
R\ge\frac{s-t}{m-t}>0.
$$

This is a necessary amount of squared Gram norm outside the span of the positive singleton vectors. It is not a lower bound on every individual diagonal, and it does not identify a minimum possible rank beyond the displayed inequality.

## Consequence for the dense-layer construction

The [published dense-layer note, Part I, Section 6](https://github.com/Hatsuwr/spectral-chvatal-counterexample/blob/f034a006b1ab30cef19d1e56197fce444ab5fc64/followup/dense_layers/RESEARCH_NOTE.md) constructs a strict certificate with positive diagonal on every nonempty face and rank exactly $n+q_\alpha$, where $q_\alpha$ is fixed once a density $\alpha<1/2$ has been chosen. It mixes the original certificate, whose singleton rows vanish, with a sufficiently small positive multiple of the incidence Gram matrix. The two matrix ranges intersect trivially, so their ranks add.

The lemma supplies the matching leading-order lower bound $n+1$. For the constructed families, if $R_{\min}(\mathcal F_n)$ denotes the minimum rank among strict disjoint-zero trace-one PSD certificates positive on every nonempty diagonal, then

$$
n+1\le R_{\min}(\mathcal F_n)\le n+q_\alpha.
$$

Consequently $R_{\min}(\mathcal F_n)/n\to1$ for fixed $\alpha$ along this family. The same bounds hold when entrywise nonnegativity is additionally required, since the construction meets that stronger condition and the lower bound does not need it. This establishes the optimal leading coefficient, not the optimal additive constant. It does not extend the density range to one half or add a Lean theorem.

## License and review status

Original companion text: [CC BY 4.0](LICENSES.md) under the project's approved note license. Suggested attribution: Hatsuwr and contributors, with the public repository link and an indication of changes.

Independent proof review confirms the projection argument, the residual trace-mass bound, the rank inequality and its asymptotic consequence. Here $m$ is the number of matrix-indexed faces; including an empty face with its forced zero vector keeps the bound valid. No numerical experiment is used to establish this finite-dimensional argument. The separate [proof-review record](independent_audit/RANK_REVIEW.md) accompanies this note.
