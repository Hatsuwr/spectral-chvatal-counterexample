# Independent proof review: singleton rank limitation

## Verdict and exact scope

**PASS.** The [rank limitation](../RANK_LIMITATION.md) follows from orthogonal projection and two applications of Cauchy–Schwarz. This is a separate AI-assisted proof review, not a numerical experiment or an assertion of completed external peer review. The statement does not need hereditary closure or entrywise nonnegativity: it applies to any finite set family containing all used singleton faces and to any real PSD, trace-one, disjoint-zero matrix on that family.

The reviewed source SHA-256 is `b4342e55f7fec7eca2e0647b67018d86dceda2135640385e50a511ce8886cfb9`. The reader edition changes math delimiters and adds direct license/review links; every formula body is unchanged.

## Independent reconstruction

Let $I$ index the positive singleton diagonals, and put $k=|I|$. In a Gram representation the corresponding singleton vectors are nonzero and pairwise orthogonal. Their normalized directions $e_i$ span a $k$-dimensional subspace. Write $v_F=a_F+z_F$, with $a_F$ in that subspace and $z_F$ perpendicular to it.

If $i\notin F$, the disjoint-zero condition forces $\langle v_F,e_i\rangle=0$. Thus the coefficient on axis $i$ is supported on its coordinate star. If that star has size $t_i\le t$, Cauchy–Schwarz bounds its summed coefficient squared by $t_i$ times the sum of its coefficient squares. Summing the orthogonal axes yields

$$
\left\|\sum_F a_F\right\|^2\le t\sum_F\|a_F\|^2=t(1-R),
\qquad R=\sum_F\|z_F\|^2.
$$

The two components remain orthogonal after summation. Cauchy–Schwarz on the $m$ residual vectors therefore gives

$$
s=\left\|\sum_Fa_F\right\|^2+\left\|\sum_Fz_F\right\|^2
\le t(1-R)+mR.
$$

The universal Gram bound $s\le m\,\operatorname{tr}M=m$ shows that a strict certificate $s>t$ has $m>t$. Hence $R\ge(s-t)/(m-t)>0$. Some vector has a component outside the singleton span, so $q\ge k+1$. Equivalently, at least $\max(0,n-q+1)$ singleton diagonals vanish. If all singleton diagonals are positive, $q\ge n+1$.

## Endpoints, indexing, and consequence

- A zero diagonal gives a zero Gram vector; omitting it from the singleton span loses no nonzero direction. Signed coefficients are allowed, so no nonnegativity assumption enters either inequality.
- The parameter $m$ counts actual matrix-indexed faces. If the empty face is included, disjointness forces its diagonal and Gram vector to vanish. Counting it keeps the residual bound valid, though potentially looser.
- The rank statement is conditional on strictness. If no strict certificate exists, including the one-used-point case, the implication is vacuous.
- The nonzero residual establishes an additional dimension; the trace-mass bound does not force a separate additional dimension for each face or a lower bound on each diagonal.

For the already constructed dense-layer families, the [incidence-Gram perturbation](../../dense_layers/RESEARCH_NOTE.md), Part I §6, produces a nonnegative strict certificate positive on every nonempty diagonal with rank exactly $n+q_\alpha$. Its rank addition follows because the old certificate has zero singleton rows, while the incidence columns restrict to the identity on those rows; their ranges intersect trivially. The lower bound therefore gives

$$
n+1\le R_{\min}(\mathcal F_n)\le n+q_\alpha,
\qquad \frac{R_{\min}(\mathcal F_n)}n\longrightarrow1
$$

for each fixed density and the corresponding fixed $q_\alpha$. The minimum is well-defined because the feasible construction exists and possible matrix ranks are positive integers. The same bounds hold with entrywise nonnegativity imposed. This proves the optimal leading coefficient; it does not determine the optimal additive constant, extend the density range, or add a Lean theorem. No computation is needed to establish these implications.

Research prose: [CC BY 4.0](../LICENSES.md), attribution “Hatsuwr and contributors.”
