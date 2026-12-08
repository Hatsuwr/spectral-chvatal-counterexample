# An explicit cost for skeleton density 49/100

This quantitative follow-up makes the active-seed choice explicit in the [dense-layer theorem](../dense_layers/RESEARCH_NOTE.md), Part I §4 ([immutable source at commit f034a006](https://github.com/Hatsuwr/spectral-chvatal-counterexample/blob/f034a006b1ab30cef19d1e56197fce444ab5fc64/followup/dense_layers/RESEARCH_NOTE.md)). That theorem gives a finite ground-size threshold **after a finite strict seed is fixed**, while leaving the seed's active cutoff size existential. The [odd two-helper construction](../dense_layers/BACKGROUND.md), under “The odd two-helper family used near density one half,” likewise requires a sufficiently large active tag. The calculation below supplies a finite choice and uses the [uniform shifted-cutoff completion theorem](../dense_layers/primary/RESULTS.md), §1, to pass to all larger ground sizes. These are sufficient construction costs; no optimization or density-one-half endpoint is claimed.

This reader edition preserves the mathematical formulas in the [reviewed source snapshot](RESULTS.md). Its [independent audit](independent_audit/REVIEW.md) reconstructs the moments, entrywise conditions, exact rank, finite cutoff estimates, and quantifier order. The result is a written proof with exact arithmetic checks, outside the existing Lean statements.

## Result

**Explicit 49% theorem.** For every integer

$$
n\ge 97\,972\,537\,023,
\qquad r=\left\lfloor\frac{49n}{100}\right\rfloor,
$$

there is a hereditary family on exactly $n$ used ground elements containing every subset of size at most $r$, with maximum face size at most

$$
r+244\,956\,653,
$$

and with an entrywise-nonnegative trace-one PSD certificate of **rank exactly 20,000,255**, zero on disjoint pairs, whose score is strictly larger than the largest star.

These are deliberately conservative sufficient constants. They are not lower bounds on the cost of density 49%, and no minimum rank or ground size is claimed. The rank is the matrix rank, not the number of graph vertices or faces; the implicit family and matrix are much larger.

There is also a uniform quantitative version. For

$$
0<\epsilon\le\frac1{100},\qquad \alpha=\frac12-\epsilon,
$$

one can fix a certificate rank $q_\alpha$, independent of the eventual ground size, with

$$
q_\alpha\le\left\lceil267\epsilon^{-3}\right\rceil,
$$

so that, for **every** integer

$$
n\ge\left\lceil137\epsilon^{-5}\right\rceil,
$$

the family contains the full $\lfloor\alpha n\rfloor$-skeleton and has maximum face size at most

$$
\lfloor\alpha n\rfloor+\left\lceil35\epsilon^{-4}\right\rceil.
$$

The exact constructed rank is given below; the displayed polynomial is an upper bound for it. This result concerns densities strictly below one half and asserts nothing at the boundary.

## 1. The inherited odd base, with an explicit Gram parameter

For an integer $j$, put

$$
v=2j+1,\quad
u=\frac{\binom{2j}{j}}{4^j},\quad
m=5\cdot4^j,\quad
t=\frac{5\cdot4^j-\binom{2j}{j}}2,
\quad p=\frac tm=\frac{5-u}{10},\quad
\kappa_0=\frac{m-t}{t}.
$$

There are $v$ old coordinates and two helpers. Above an old set of rank at most $j$, allow helper traces $\varnothing,\{a\},\{b\}$; above higher ranks allow $\varnothing,\{a\}$. This is the already proved odd two-helper downset. Its old stars have size $t$, its helper stars are $2\cdot4^j$ and $4^j$, and its maximum face size is $v+1$.

For proper nonempty old ranks set

$$
y_i=\begin{cases}i,&i\le j,\\(v-i)/\kappa_0,&i>j,\end{cases}
\qquad z_i=y_i-i/2,
$$

and set $y_0=z_0=y_v=z_v=0$. The two matrices are

$$
X_{FH}=\frac v\eta|F\cap H|+|F|z_{|H|}+z_{|F|}|H|
+\eta z_{|F|}z_{|H|},
\quad
Y_{FH}=y_{|F|}y_{|H|}+\eta z_{|F|}z_{|H|}.
$$

Rows are repeated over the allowed helper choices. Use the **fixed explicit choice**

$$
\eta=\frac1{1024v^2}=\frac1{(32v)^2}.
$$

Positive semidefiniteness follows from the inherited Gram decomposition. In the range used here, $u\le1/20$, hence every proper $y_i\ge99/101$, while $|z_i|\le v/2$ and $|y_i-i|\le v$. Consequently

$$
Y_{FH}\ge(99/101)^2-1/4096>0
$$

between proper active rows. For overlapping proper old parts,

$$
(X-Y)_{FH}=\frac v\eta|F\cap H|
-(y_{|F|}-|F|)(y_{|H|}-|H|)>0.
$$

On disjoint old parts one proper rank is at most $j$, so this difference is zero. The full-old row has $Y=0$ and pairs positively in $X$ with any proper active row because

$$
v(i/\eta+z_i)\ge v(i+z_i)=v(y_i+i/2)>0.
$$

Old-empty rows vanish. Thus the explicit parameter preserves all entrywise theta-prime conditions, not just the strict-score calculation.

### Closed moments

Only $v+1$ rank counts are needed:

$$
w_i=\begin{cases}3\binom vi,&i\le j,\\2\binom vi,&i>j.\end{cases}
$$

Write $Z=\sum_iw_i z_i$, $Z_2=\sum_iw_i z_i^2$, $Y_2=\sum_iw_i y_i^2$, and $I_Z=\sum_i i w_i z_i$. Then

$$
\begin{aligned}
A&=\operatorname{tr}X=v^2t/\eta+2I_Z+\eta Z_2,\\
B&=\operatorname{tr}Y=Y_2+\eta Z_2,\\
J&=\mathbf1^TX\mathbf1=v^2t^2/\eta+2vtZ+\eta Z^2,\\
\Delta&=J-tA-(m-t)B=\Delta_0-\eta V,\\
V&=mZ_2-Z^2\ge0.
\end{aligned}
$$

The inherited leading-slack expression, also rederived from these counts by the verifier, is

$$
\frac{\Delta_0}{m^2}
=\frac{pv}{10(25-u^2)}
\left[vu^2(49+u)-25(1+u)\right]. \tag{1}
$$

No old faces are enumerated.

## 2. A finite reciprocal-moment estimate for the active tag

Take all subsets of a fresh $K$-element set of size at most $b=\lfloor pK\rfloor$. Write $M$ for their number, $P=M-1$, and

$$
\kappa_E=\frac1P\sum_{1\le |T|\le b}\frac{K-|T|}{|T|}.
$$

Let $H$ be the rank of a uniformly selected nonempty tag face, $D=b-H$, and $a=b/(K-b+1)<1$. Consecutive binomial weights give

$$
\Pr(D\ge\ell)\le a^\ell,\qquad
\mathbb E D\le\frac a{1-a}.
$$

On $H\ge b/2$,

$$
K/H-K/b\le 2KD/b^2.
$$

On the remaining tail use $K/H-K/b\le K$. For $\ell=\lfloor b/2\rfloor\ge1$, this proves

$$
\kappa_E-\kappa_0
\le \frac Kb-\frac1p+
\frac{2K}{b^2}\frac a{1-a}+Ka^\ell
\le \frac Kb-\frac1p+
\frac{2K}{b^2}\frac a{1-a}
+\frac{6K}{[(1-a)\ell]^3}
=:\mathcal E. \tag{2}
$$

The last inequality follows from $a^\ell\le e^{-(1-a)\ell}$ and $e^x\ge x^3/6$. Its right side is rational. This avoids evaluating a huge cutoff sum or a huge integer power.

Uniform markers

$$
q_T=\frac{\sqrt K}{|T|}\mathbf1_T-\frac1{\sqrt K}\mathbf1
$$

have zero sum over these nonempty tags, inner products at least $-1$, and inner product $-1$ on disjoint tags. The inherited active product is therefore a feasible nonnegative Gram certificate, with normalized score

$$
s_* =\frac{JP}{A+B\kappa_E}.
$$

The tag-star fraction is at most $b/K\le p$, so the actual largest product star is $t_*=tM=t(P+1)$. If

$$
L=\Delta-tB\mathcal E>0,\qquad D_+=A+B(\kappa_0+\mathcal E),
$$

then

$$
s_*-t_*\ge \binom K3\frac L{D_+}-t \tag{3}
$$

whenever $b\ge3$. Thus a polynomial-size binomial coefficient supplies a sufficient finite tag-count bound.

The rank is **exactly**

$$
q=v+2(K-1). \tag{4}
$$

Indeed $X$ has rank $v$: its contrast part has rank $v-1$, and the old singleton rows supply a nonzero radial direction. The two columns $y,z$ are independent, as seen at ranks 1 and $j+1$, so $Y$ has rank 2. Singleton tag markers span dimension $K-1$, and their affine hull contains zero. Averaging over tags isolates the $X$ span; subtracting isolates the tensor span. Their direct-sum ranks therefore add as in (4).

## 3. The numerical 49% choice

Choose

$$
j=128,\quad v=257,\quad \eta=1/8224^2,
\quad K=10\,000\,000.
$$

Exact rational arithmetic gives

$$
\begin{aligned}
p&=0.495018089006386\ldots,\\
b&=4\,950\,180,\\
\mathcal E&<0.000041427,\\
\Delta/(tB)&>0.00035264.
\end{aligned}
$$

These decimals are explanatory only. The verifier uses the full fractions in (1)–(3); in particular it checks $L>0$ and $s_*-t_*>1$. Its lower bound on the seed gap divided by the old base star $t$ exceeds 344,755,377. No enormous cutoff count is computed.

The explicit finite seed has:

| Parameter | Value |
|---|---:|
| Used ground elements $d=K+v+2$ | 10,000,259 |
| Maximum face size $h=v+1+b$ | 4,950,438 |
| Certificate rank $q=v+2(K-1)$ | 20,000,255 |
| Actual star fraction | $p$ above |
| Certified strict score gap | $s_*-t_*>1$ |

Now apply the previously proved uniform shifted-cutoff completion theorem with

$$
\beta=197/400=0.4925,
\qquad c=24d=240\,006\,216.
$$

The small exact inequality

$$
400\cdot197^{24}<203^{25}
$$

implies

$$
\left(\frac\beta{1-\beta}\right)^c
(1-\beta)^{-(d-1)}<1<s_*-t_*.
$$

Thus no power with exponent proportional to the ten-million-point seed needs evaluation. The additive face bound is

$$
C=h+c-1=244\,956\,653.
$$

The inherited growing-r condition is

$$
(\beta-\alpha)n\ge\beta d+c-1,
\qquad \lfloor\alpha n\rfloor\ge2.
$$

For $\alpha=49/100$, the first condition is satisfied exactly at

$$
n_0=(197+9600)d-400
=97\,972\,537\,023.
$$

It continues to hold for every larger integer $n$. Passive products and zero extension preserve the exact rank and entrywise nonnegativity, proving the stated 49% theorem.

## 4. A uniform polynomial bound near one half

Let $0<\epsilon\le1/100$, and make these choices **before the eventual ground size varies**:

$$
\begin{gathered}
j=\left\lceil\frac1{75\epsilon^2}\right\rceil,
\quad v=2j+1,\quad u=\binom{2j}{j}/4^j,\quad
g=1-2p=u/5,\\
\eta=1/(1024v^2),\qquad
K=\left\lceil\frac{4096v}{g}\right\rceil,
\qquad b=\lfloor pK\rfloor.
\end{gathered} \tag{5}
$$

The elementary recurrence for $u_j$ gives

$$
\frac1{2\sqrt j}\le u_j\le\frac1{\sqrt{3j+1}}.
$$

Both bounds follow by induction from $u_1=1/2$; the two squared-ratio comparisons are $(2j+1)^2\ge4j(j+1)$ and $(2j+1)^2(3j+4)\le4(j+1)^2(3j+1)$. Hence $j\ge134$, $u<5\epsilon\le1/20$, $p>1/2-\epsilon/2$, and $vg\ge\sqrt j/5>1$.

### Uniform strict slack

The needed central-binomial lower bound can be checked without a numerical value of $\pi$. Put $W_j=(2j+1)u_j^2$. Its recurrence is

$$
W_j/W_{j-1}=1-1/(4j^2).
$$

For $j\ge32$, the product inequality $\prod(1-x_k)\ge1-\sum x_k$, together with $\sum_{k=33}^{\infty}k^{-2}<1/32$, gives

$$
vu^2=W_j>W_{32}(127/128)>7/11.
$$

The last inequality is a small exact check using $\binom{64}{32}$, included in the verifier. The bracket in (1) is therefore greater than

$$
343/11-105/4=217/44.
$$

Since $p\ge99/200$,

$$
\Delta_0/m^2>\frac{21483}{2200000}v.
$$

Also $V\le m^2v^2/4$, so $\eta V\le m^2/4096$. The exact inequality

$$
21483/2200000-1/4096>1/128
$$

therefore gives

$$
\Delta\ge m^2v/128. \tag{6}
$$

Further, $B\le mv^2/3$. On proper rows, $2iz_i=y_i^2-(y_i-i)^2\le y_i^2$, and the full-old row has $z_v=0$. Thus $2I_Z\le Y_2$, which gives the convenient bound $A\le513mv^4$.

### Uniform cutoff estimate

For these parameters, $K\ge20$, $b\ge pK/2$, and $\lfloor b/2\rfloor\ge K/20$. Since $p\ge19/40$, the first two terms of (2) are at most $26/(gK)$. The tail is at most $48000/(g^3K^2)$. Using (5) and $vg\ge1$,

$$
\kappa_E-\kappa_0
\le\frac1v\left(\frac{26}{4096}+\frac{48000}{4096^2}\right)
<\frac1{64v}. \tag{7}
$$

Combining (6), (7), $t\le m/2$ and $B\le mv^2/3$ yields

$$
J-t(A+B\kappa_E)\ge m^2v/192.
$$

Here $\kappa_E<2$, so $A+B\kappa_E\le514mv^4$. Also $P\ge\binom K3\ge K^3/24$. Already $K\ge256v$ makes

$$
s_*-t_*\ge \frac{Pm}{98688v^3}-t>1,
$$

using $256^3>24\cdot2\cdot98688$. Thus (5) produces a finite actual seed, with no asymptotic limit left in the seed choice.

### Completion and all ceiling errors

Set

$$
d=K+v+2,\quad h=v+1+b,\quad q=v+2(K-1),
\quad\beta=1/2-3\epsilon/4,
\quad c=\left\lceil\frac d{4\epsilon}\right\rceil.
$$

Then $\alpha<\beta<p$. Moreover

$$
\log\frac\beta{1-\beta}\le-3\epsilon,
$$

while $e^{3/4}>1+3/4+(3/4)^2/2>2$. Therefore

$$
\left(\frac\beta{1-\beta}\right)^c
(1-\beta)^{-(d-1)}
\le e^{-3d/4}2^{d-1}<1/2< s_*-t_*.
$$

The completion theorem applies uniformly in $r$.

For explicit cost bounds, the ceiling in (5) and $\epsilon\le1/100$ imply

$$
\sqrt j<\frac3{25\epsilon},\qquad
v<\frac{27}{1000\epsilon^2},\qquad
K\le40960v\sqrt j+1<133\epsilon^{-3}.
$$

Consequently

$$
d<134\epsilon^{-3},\quad h<67\epsilon^{-3},
\quad q<267\epsilon^{-3},\quad c<34\epsilon^{-4},
$$

and $C=h+c-1<35\epsilon^{-4}$. Finally, since $\beta-\alpha=\epsilon/4$ and $c-1<d/(4\epsilon)$, the sufficient final-ground expression is bounded by

$$
\frac{\beta d+c-1}{\beta-\alpha}
<\frac{2d}{\epsilon}+\frac d{\epsilon^2}
<134\epsilon^{-5}+268\epsilon^{-4}
\le136.68\epsilon^{-5}<137\epsilon^{-5}.
$$

The stated threshold also gives $\lfloor\alpha n\rfloor\ge2$. This proves the uniform quantitative result, with the seed and rank fixed before $n$ varies.

## 5. Reproduction and scope

From the repository root, run `python3 followup/near_half_constants/verify_constants.py` using Python 3.10 or later with assertions enabled. The standard-library verifier reconstructs the old rank counts, checks the concrete Gram/slack bounds, evaluates the rational finite-cutoff estimate, checks every displayed concrete integer, and corroborates the rational constants in the uniform proof. It writes `exact_constants.json`.

It does not enumerate faces, form a giant Gram matrix, evaluate the enormous active cutoff sum, or assert a new Lean theorem. The continuous-parameter argument is the written proof above; the code checks its exact arithmetic constants, not every real epsilon by enumeration.

The [source record](SOURCE_PROVENANCE.json) identifies the preserved audit snapshots, the public background sources, and the editorial adaptations in this reader edition. The two replay programs need only Python's standard library and write their result JSON beside their own source files. They are run locally; the repository's existing CI workflow does not run these follow-up replays. See the [reproduction commands and recorded local result](README.md).

Research prose in this follow-up is licensed under [CC BY 4.0](LICENSES.md); original verification code is licensed under MIT.
