# Dense lower layers in spectral Chvátal counterexamples

Copyright (c) 2026 Hatsuwr and contributors. The original research notes and combined exposition are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). Original verification code is MIT-licensed. Component notices and full license terms appear in LICENSES.md.

This follow-up is separate from the original manuscript and the two Lean certificate statements. It includes the full shifted-cutoff proof, the independent proof and arithmetic audit, and the universal half-size bound with its precise implication for a fixed passive witness. A short background makes the conventions and earlier odd-base step explicit.

## Main conclusions

For every $r\ge2$ and
$$
n\ge89+\left\lceil\frac{803(r+22)}{328}\right\rceil,
$$
there is a hereditary counterexample on exactly $n$ used ground elements containing every subset through size $r$, with maximum face size at most $r+66$ and a strict entrywise-nonnegative certificate of rank exactly 157. The guarantee is finite and uniform in $r$; it is not an extrapolation from fixed-$r$ computations.

For every fixed density $0<\alpha<1/2$, a separate seed choice gives such examples containing the full $\lfloor\alpha n\rfloor$-skeleton for every sufficiently large $n$, with rank and additive maximum-face allowance fixed as $n$ varies. Those constants may depend on $\alpha$.

Every hereditary family with $m\ge2$ faces satisfies the prior universal bound $\vartheta'\le\vartheta\le\lfloor m/2\rfloor$. For a fixed seed with score fraction below $1/2$, the passive product witness cannot reach cutoffs tending to half density. This restriction is compatible with using different seeds for different target densities; it is not a global impossibility theorem at density $1/2$.

## Contents

- [Background and conventions](#background-and-conventions)
- [Part I: Complete dense-layer proof](#part-i-complete-dense-layer-proof)
- [Part II: Independent audit](#part-ii-independent-audit)
- [Part III: Half-size bound and passive-route boundary](#part-iii-half-size-bound-and-passive-route-boundary)
- [Reproduction and source record](#reproduction-and-source-record)

The component notes below retain the full mathematical arguments. The public edition adapts headings, file paths, reference-edition wording, and math delimiters. AI contributions and partial human review are disclosed in [PROVENANCE.md](PROVENANCE.md).

## Background and conventions

This short background supplies the definitions and prior construction used by the complete proofs below. It adapts the relevant arguments from the original manuscript and makes this follow-up self-contained.

### Families, stars, and certificates

A downset, or hereditary family, $D$ contains every subset of each of its members. Its faces are sets; its used ground elements are the individual elements occurring in those faces. Write $m=|D|$, counting the empty face, $t=\max_i|\{F\in D:i\in F\}|$, and $h=\max_{F\in D}|F|$. Thus $t$ is the largest star and $h$ is the maximum face size.

The graph $G_+(D)$ has the nonempty faces as vertices and joins two disjoint faces. A feasible theta matrix $W$ is positive semidefinite, has trace one, and has $W_{FG}=0$ on disjoint pairs. Theta-prime adds entrywise nonnegativity. Its score is $s=\sum_{F,G}W_{FG}$; its matrix rank is denoted $q$. A strict certificate means $s>t$. The number of ground elements, the number of graph vertices, the maximum face size, and the matrix rank are distinct quantities.

The proofs can pad $W$ with a zero row for the empty face. Completing a family means adjoining all missing faces through a specified size and assigning zero rows and columns to the new faces. A full $r$-skeleton is the family of every subset of size at most $r$ of the entire ground set.

### Why these certificates also obstruct the weighted Hoffman bound

Under the convention in spectral Conjecture H, an admissible weighted adjacency matrix $H$ is symmetric, satisfies $H\mathbf1=\mathbf1$, and is supported on disjoint pairs of the full family, with the empty-face loop allowed. Put $\lambda=-\lambda_{\min}(H)\ge0$. The nonempty diagonal entries are zero, so the least eigenvalue cannot be positive. Splitting the constant direction from its orthogonal complement gives
$$
H+\lambda I-\frac{1+\lambda}{m}\mathbf1\mathbf1^\top\succeq0.
$$
Pair this matrix with the zero-padded feasible $W$. The $H$ term is zero, including a possible empty-face loop, and the identity term is one. Hence
$$
s\le\frac{m\lambda}{1+\lambda}.
$$
If $s>t$, every admissible weighted Hoffman bound exceeds $t$, and so does its infimum. This is a written argument; none of the new dense-layer statements is asserted to be part of an existing Lean theorem. The original conjecture is in [Ellis, Filmus and Friedgut, Section 5](https://arxiv.org/html/2609.28404v3#S5).

### The odd two-helper family used near density one half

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


---

## Part I: Complete dense-layer proof

**Source note:** Fixed-rank counterexamples containing dense lower layers. **Component path:** primary/RESULTS.md.

Copyright (c) 2026 Hatsuwr and contributors. These research notes are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). Attribution may identify this title and “Hatsuwr and contributors.” The companion verification code is licensed under MIT; see LICENSES.md.

### Status and principal result

This is a follow-up result outside the reviewed manuscript and outside the two existing Lean formalizations. The construction and proof are mathematical; the attached standard-library replay checks the new exact seed and power inequalities.

**Theorem (explicit rank-157 completion).** For every integer $r\ge2$ and every integer
$$
n\ge89+\left\lceil\frac{803(r+22)}{328}\right\rceil,
$$
there is a hereditary family on exactly n ground elements containing every subset of size at most r, with maximum face size at most $r+66$, and with a strict entrywise-nonnegative trace-one PSD certificate of rank exactly 157.

The certificate vanishes on disjoint pairs and has total sum strictly greater than the largest star. Thus it is a strict feasible theta-prime certificate, and also a theta certificate. This is not an exact optimum or a minimum-ground-size assertion.

At the smallest guaranteed ground size, the limiting skeleton density is
$$
\lim_{r\to\infty}\frac r n=\frac{328}{803}=0.408468244084682\ldots.
$$
The earlier reviewed bound $n\ge3r+85$ has maximum-face bound $r+43$, also at rank 157. The new bound has a smaller asymptotic ground coefficient and a maximum-face constant larger by 23. It first gives a strictly smaller sufficient ground bound at $r=107$, and continues to do so thereafter. Neither construction dominates the other in every parameter.

### 1. A general shifted-cutoff completion theorem

Let D be a downset on d used ground elements, with m faces including the empty face, largest star t, and maximum face size h. Suppose W is a feasible trace-one certificate of score $s>t$ and rank q. Extend W by a zero empty row when necessary.

Choose
$$
0<\beta<\min\{1/2,s/m\},
\qquad
\rho=s-\max\{t,m\beta\}>0.
$$
Let c be a nonnegative integer such that
$$
\left(\frac{\beta}{1-\beta}\right)^c
 (1-\beta)^{-(d-1)}<\rho.                 \tag{1}
$$
Such a c exists because $\beta/(1-\beta)<1$. A certified positive lower bound for rho can replace rho in (1).

**General theorem.** For every $r\ge2$ and every integer
$$
N\ge\left\lceil\frac{r-1+c}{\beta}\right\rceil,       \tag{2}
$$
there is a downset on $d+N$ ground elements containing the full r-skeleton, with maximum face size at most $h+r-1+c$, and with a strict certificate of rank exactly q. Entrywise nonnegativity is preserved.

#### Proof

Set $k=r-1+c$ and use the passive tag family
$$
E=\{T\subseteq[N]:|T|\le k\},\qquad
M=M_k(N),\qquad M_j(N)=\sum_{i=0}^{j}\binom Ni,
$$
where $M_j(N)=0$ for $j<0$.

On the product family $D\times E$, use
$$
W\otimes\frac{\mathbf1_M\mathbf1_M^\top}{M}.
$$
Its trace is one, its score is sM, and its rank is q. Disjoint product faces have disjoint base faces, so the zero constraints are preserved. PSD and entrywise nonnegativity are preserved as well.

An old coordinate star has size at most tM. A fresh coordinate star has size $mU$, where
$$
NU=\sum_{j=0}^{k}j\binom Nj\le kM.
$$
By (2), $k/N\le\beta$. Hence every product star is at most
$$
\max\{t,m\beta\}M.                                  \tag{3}
$$

Adjoin every global face of size at most r and zero-extend the product matrix. The result remains hereditary; the score, trace, rank, and matrix inequalities are unchanged. Each coordinate star gains at most
$$
L=M_{r-1}(N+d-1).                                   \tag{4}
$$
This upper bound deliberately counts some faces already present.

Put
$$
a=\frac{k}{N-k+1}.
$$
For every nonnegative integer ell,
$$
M_{k-\ell}(N)\le a^\ell M_k(N).                      \tag{5}
$$
Indeed, for $1\le i\le k$,
$$
\binom N{i-1}\le a\binom Ni.
$$
Summing and iterating proves (5), with the negative-cutoff convention covering longer shifts.

Vandermonde's identity, together with $r-1=k-c$, now gives
$$
\begin{aligned}
\frac LM
&=\sum_{j=0}^{d-1}\binom{d-1}j
       \frac{M_{k-c-j}(N)}{M_k(N)}\\
&\le a^c(1+a)^{d-1}\\
&\le\left(\frac{\beta}{1-\beta}\right)^c
       (1-\beta)^{-(d-1)}
<\rho.                                               \tag{6}
\end{aligned}
$$
Combining (3) and (6), every completed star is strictly below
$$
[\max\{t,m\beta\}+\rho]M=sM.
$$
The largest product face has size $h+k$, and $h+k\ge r$, so completion leaves maximum face size at most $h+r-1+c$. The zero extension preserves rank exactly. This proves the theorem.

The result is uniform in r: it is not a fixed-r limit being applied to a growing r.

### 2. The exact offset-23 cycle seed

Use the already audited changed-tag 89-point product seed **before** adjoining its full 17-skeleton. This distinction matters: completion would change its face count and star fraction.

Its base has eleven old points and four distinct helpers a,b,c,d. Above an old set of size at most four, the allowed helper traces are all subsets of $\{b,c,d\}$, together with the singleton $\{a\}$: nine choices. Above an old set of size at least five, only $\varnothing,\{a\}$ are allowed.

Label the 74 tag coordinates cyclically. A circular run is a maximal cyclic block of ones in the indicator word of a set. The tag contains every set of size at most 31, every 32-set with at most 21 circular runs, and the first $10^{16}$ full 74-element rotation orbits of 32-sets with exactly 22 circular runs. Order these full orbits by their lexicographically least indicator word, with $0<1$. This specifies the choice of additional orbits. The available number of such orbits is
$$
542565955877329956>10^{16}.
$$
All lower ranks are present, so the tag is hereditary, and cyclic invariance gives centered uniform markers.

Write
$$
M_*=2728475499580241228837.
$$
The product seed has
$$
d=89,\quad h=44,\quad q=157,\quad
m=8030M_*,\quad t=3280M_*.
$$
Its tag star is $1114486703161960135424$, and
$$
3280M_*-8030\cdot1114486703161960135424
 =71412232651343130640>0.
$$
The base helper stars are smaller than the old stars. Thus the displayed t is the actual largest star and
$$
t/m=328/803.
$$

The rational certificate uses the already audited parameters
$\gamma=24/35$, $\varepsilon=1/7396$. For an old set F of size j, put
$$
Y_j=\begin{cases}70j,&j\le5,\\48(11-j),&j>5,\end{cases}
\qquad Z_j=Y_j-35j\ (j<11),\qquad Z_{11}=0,\qquad K=517720.
$$
Duplicate the vectors
$$
x_F=\bigl(K(\mathbf1_{i\in F}-\mathbf1_{\ell\in F})\bigr)_{i<\ell}
       \oplus(Kj+Z_j),\qquad u_F=(86Y_j,Z_j)
$$
over the allowed helper traces. For each nonempty tag T, use
$$
q_T=\frac{\sqrt{74}}{|T|}\mathbf1_T-\frac1{\sqrt{74}}\mathbf1,\qquad
v_{D,T}=x_{D_{\rm old}}\oplus(u_{D_{\rm old}}\otimes q_T);
$$
rows with empty tag are zero. Normalize the Gram matrix of these vectors by its trace. The prior exact verifier checks all old-rank entry cases and the concrete tag arithmetic:
[verification/followup/verify.py at the verified source commit](https://github.com/Hatsuwr/spectral-chvatal-counterexample/blob/8ff22870ebff39da7787a9af6e256759cb7b9a5a/verification/followup/verify.py).
The corresponding integer-scaled pair has
$$
A=106379706024062218,\quad
B=3751177208746,\quad
J=348943381298449902756.
$$
If P is the number of nonempty tag faces and
$$
R=\sum_{T\ne\varnothing}\frac{74-|T|}{|T|},
$$
its score is $s=JP^2/(AP+BR)$. Direct exact arithmetic gives
$$
s-t>25705207451307348=:D_* .                         \tag{7}
$$
This lower bound also equals the sum of the audited full17 old-star increment and the audited remaining score excess:
$$
D_*=18784413346719760+6920794104587588.
$$
The replay reconstructs the pre-completion score directly, so the argument does not depend on inferring a pre-completion family from approximate output.

Take
$$
\beta=\frac{328}{803},\qquad
a_\beta=\frac{328}{475},\qquad c=23.
$$
The new exact comparison is
$$
100\cdot328^{23}\cdot803^{88}
<
91\cdot25705207451307348\cdot475^{111}.               \tag{8}
$$
Consequently
$$
a_\beta^{23}(1+a_\beta)^{88}
<\frac{91}{100}D_*<s-t.
$$
The ratio of the left-hand power expression to $D_*$ is approximately 0.9058465; the proof uses (8), not that decimal.

The general theorem gives
$$
N\ge\left\lceil\frac{803(r+22)}{328}\right\rceil,
\quad n=89+N,\quad
h+r-1+c=r+66.
$$
The completed score excess is in fact greater than
$$
\frac9{100}D_*\,M_{r+22}(N)>0.
$$

#### A separate corroboration with the original cycle seed

The original 89-point seed, without the changed boundary tag, has
$$
M_0=2727735499580241228837
$$
and an already certified excess greater than
$$
D_0=\frac{2163190965}{10^{15}}M_0
=\frac{1180122557520347823748139171541}{200000000000000}.
$$
The same argument works with c=27, because
$$
(328/475)^{27}(803/475)^{88}<\frac9{10}D_0.
$$
It gives $n\ge89+\lceil803(r+26)/328\rceil$, maximum face size $r+70$, and rank 157. Offset 23 is the stronger stated construction; no optimality of either offset is asserted.

### 3. Exact asymptotic limits behind the offset

Let $k_N/N\to\beta\in(0,1/2)$, and put $a_\beta=\beta/(1-\beta)$. For each fixed nonnegative ell,
$$
\frac{M_{k_N-\ell}(N)}{M_{k_N}(N)}\longrightarrow a_\beta^\ell. \tag{9}
$$
To see this, the ratio of a layer a fixed number of ranks below the top to the top layer tends to $a_\beta^\ell$. All deficits are bounded by a common geometric tail with ratio below one. Therefore
$$
\frac{M_{k_N}(N)}{\binom N{k_N}}\longrightarrow\frac1{1-a_\beta},
$$
and (9) follows.

For $r_N-1=k_N-c$, Vandermonde therefore gives the exact limit
$$
\frac{M_{r_N-1}(N+d-1)}{M_{k_N}(N)}
\longrightarrow a_\beta^c(1+a_\beta)^{d-1}.           \tag{10}
$$
Also the tag-star density tends to beta. These limits explain the constant-offset tradeoff. The added-star bound and the number of tag copies have the same exponential growth rate, but moving the tag cutoff c ranks ahead multiplies their limiting ratio by $a_\beta^c$.

The explicit theorem above is stronger than a sufficiently-large-N conclusion: inequality (6) supplies a finite bound for every r and every N satisfying (2).

### 4. Lower layers of every density below one half

**Corollary.** For every $0<\alpha<1/2$, there are finite constants $q_\alpha,C_\alpha$ such that, for every sufficiently large n, a downset on n ground elements contains every set of size at most $\lfloor\alpha n\rfloor$, has maximum face size at most
$$
\lfloor\alpha n\rfloor+C_\alpha,
$$
and has a strict theta-prime certificate of rank exactly $q_\alpha$.

The constants depend on alpha and on the selected finite seed. This does not give a uniform rank bound as alpha approaches one half.

#### Obtaining seeds with star fraction approaching one half

Use the already proved odd two-helper bases with $2j+1$ old points. Let
$$
u_j=\binom{2j}j/4^j,\qquad
m_j=5\cdot4^j,\qquad t_j=(5-u_j)4^j/2.
$$
Thus
$$
p_j=t_j/m_j=(5-u_j)/10\longrightarrow1/2.
$$
The convergence $u_j\to0$ also follows directly from its product recurrence; no uniform quantitative seed estimate is needed here. These bases have a strict matched pair for each $j\ge2$.

For completeness, the theta-prime entrywise conditions can be imposed at the same time as strictness. For proper nonempty old ranks s and v,
$$
X_{FH}-Y_{FH}
=\frac{(2j+1)|F\cap H|}{\varepsilon}
 -(y_s-s)(y_v-v).                                   \tag{11}
$$
If the old parts are disjoint, one rank is at most j and its y equals its rank, so (11) is zero. If they overlap, its positive $1/\varepsilon$ term dominates the fixed finite remainder for all sufficiently small positive epsilon. All active proper y-values are positive; hence
$$
Y_{FH}=y_sy_v+\varepsilon z_sz_v\ge0
$$
for sufficiently small positive epsilon.

The full-old row has $y=z=0$. Its pairing with a proper old rank v is
$$
X_{[2j+1],H}=(2j+1)(v/\varepsilon+z_v)\ge0
$$
for sufficiently small epsilon, while its Y entry is zero. Its self-entry is positive; old-empty rows are zero. Finitely many rank/intersection cases permit one common positive rational epsilon.

Finally, the matched-pair slack has the form
$$
\Delta(\varepsilon)=\Delta(0)
+\varepsilon\left[(\sum z)^2-m_j\sum z^2\right],
$$
with $\Delta(0)>0$. Therefore the same sufficiently small positive rational epsilon can ensure strict slack together with all entrywise inequalities.

The matched-pair cutoff theorem now supplies a finite actual theta-prime counterexample seed. Use cutoff density $p_j$: every tag star has density at most $p_j$, so the product's actual star fraction remains exactly $p_j$.

#### The growing-r quantifiers

Given alpha, choose j with $p_j>\alpha$, fix one resulting finite seed D, and choose
$$
\alpha<\beta<p_j<1/2.
$$
Let its parameters be d,h,m,t,s,q, and choose c by (1). Put
$$
q_\alpha=q,\qquad C_\alpha=h+c-1.
$$
For total ground size n, take $r=\lfloor\alpha n\rfloor$, $N=n-d$. A sufficient finite threshold, once that seed and c have been selected, is
$$
(\beta-\alpha)n\ge\beta d+c-1,\qquad
\lfloor\alpha n\rfloor\ge2.
$$
Indeed it ensures $r-1+c\le\beta(n-d)$, so the uniform shifted-cutoff theorem applies.

The selection of the initial finite seed is existential through the previously proved sufficiently-large cutoff theorem. The displayed 89-point offset-23 theorem, in contrast, uses fully specified numerical constants. The corollary does not settle the boundary alpha=1/2 or any density above it.

### 5. The active-marker entropy route

There is also a direct result from any fixed matched pair on a base of d points. Suppose X,Y are PSD, have zero empty rows, agree on disjoint pairs, and have
$$
A=\operatorname{tr}X>0,\quad B=\operatorname{tr}Y\ge0,\quad
J=\langle\mathbf1\mathbf1^\top,X\rangle,
\quad \Delta=J-tA-(m-t)B>0.
$$
If theta-prime feasibility is desired, also assume Y and X−Y are entrywise nonnegative.

Put $p=t/m\le1/2$. The critical density
$$
\beta_{\rm crit}=\frac{tB}{J-tA+tB}
$$
is well defined and satisfies $\beta_{\rm crit}<p$; when B=0 it equals zero.

Choose
$$
0\le\alpha<\beta<p,\qquad \beta>\beta_{\rm crit}.
$$
Use all tag sets of size at most $b_N=\lfloor\beta N\rfloor$ with centered uniform markers. Let M be the number of tags, $P=M-1$, and
$$
R=\sum_{T\ne\varnothing}\frac{N-|T|}{|T|}.
$$
The rank-deficit geometric tail gives
$$
P/M\to1,\qquad R/P\to(1-\beta)/\beta.
$$
For the reciprocal moment, split at half the cutoff rank: the lower tail contributes at most N times a geometrically small probability, while above it reciprocal ranks are uniformly bounded.

The normalized score per tag face has the exact limit
$$
\frac{\mathrm{score}}M\longrightarrow
\frac{J}{A+B(1-\beta)/\beta}>t.                       \tag{12}
$$
The largest product star is tM because the tag-star density is at most beta<p.

For integers $r_N\ge2$ with $r_N/N\to\alpha<\beta$, the crude completion-star bound is
$$
S_N=\sum_{\ell=0}^{r_N-1}\binom{N+d-1}{\ell}.
$$
With $H(x)=-x\log x-(1-x)\log(1-x)$, the binomial cutoff estimates give
$$
\frac{\log M}{N}\to H(\beta),\qquad
\frac{\log S_N}{N}\to H(\alpha).
$$
At alpha=0 the second limit is zero. Since H is strictly increasing below one half,
$$
S_N/M=\exp\{N[H(\alpha)-H(\beta)+o(1)]\}\to0.
$$
Together with (12), this proves completion for every sufficiently large N. It gives an existential threshold, not the explicit offset-23 finite bound.

For the 15-point cycle base, the already audited pair $\gamma=7/10$, $\varepsilon=1/4096$ has scaled data
$$
A_0=2663526504917432,\quad B_0=170795198904,\quad
J_0=8737183938838892944.
$$
Here
$$
\Delta_0=5725514921984>0,\qquad
\beta_{\rm crit}=\frac{3183001434120}{7825062284779}
 =0.4067701084\ldots,
$$
while $p=328/803$. At beta=p the limiting per-tag excess is
$$
\frac{21340555618304}{9928611606049967}>0.
$$
Thus every alpha<p is attainable by choosing beta between
$\max(\alpha,\beta_{\rm crit})$ and p.

For these active tags, the rank is exactly $11+2(N-1)=2N+9$, and the maximum face size is at most $12+\lfloor\beta N\rfloor$. This gives a direct construction from the small base. The passive offset construction instead retains rank 157 and an additive maximum-face bound.

### 6. Optional positive-diagonal version

The matched-pair seeds used above have zero singleton rows. Passive products and zero-extension preserve that property. The already audited incidence-Gram perturbation therefore applies: add a sufficiently small positive rational multiple of
$$
G_{ST}=|S\cap T|
$$
and renormalize the trace.

Every nonempty diagonal becomes positive, and PSD, disjoint-pair zeros, entrywise nonnegativity, and the strict gap persist. The resulting rank is exactly $n+q$: the incidence matrix has rank n because its singleton rows form an identity matrix, while every vector in the old certificate's range is zero at singleton rows, making the two ranges disjoint.

For the explicit offset-23 family this gives rank $n+157$. The fixed-rank-157 statement itself uses the unperturbed certificate. Neither version is an additional Lean claim.

### Files and scope

The primary exact replay is verify_offset_completion.py; it writes exact_constants.json. It reconstructs the changed tag counts and its pre-completion score, checks the offset-23 integer inequality, corroborates offset 27 for the original seed, and verifies the active-limit constants.

The prior seed and finite orbit counts are also recorded in the public verification/followup/verify.py at commit 8ff22870ebff39da7787a9af6e256759cb7b9a5a. The generic passive-product and odd-base arguments are established in the reviewed source; the new shifted-cutoff application and dense-layer corollaries are kept here separately.

These follow-up results are separate from the original manuscript and the two Lean certificate statements.



---

## Part II: Independent audit

**Source note:** Independent audit of shifted-cutoff and near-half-density completion. **Component path:** independent/AUDIT.md.

Copyright (c) 2026 Hatsuwr and contributors. This note is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). The accompanying original verification code is licensed under MIT.

### Verdict and scope

**PASS.** The general shifted-cutoff theorem, its explicit offset-23 application, and its corollary for every fixed density below one half are valid as stated in `primary/RESULTS.md`. The proofs give entrywise-nonnegative feasible certificates, preserve the asserted exact rank, and handle a growing skeleton rank uniformly. No correction to those three results is required.

The new numeric conclusion is: for every integer $r\ge2$ and every integer
$$
n\ge89+\left\lceil\frac{803(r+22)}{328}\right\rceil,
$$
there is a downset on exactly $n$ used points containing every set of size at most $r$, having maximum face size at most $r+66$, and admitting a strict theta-prime certificate of rank exactly 157.

The qualitative conclusion is: for every fixed $0<\alpha<1/2$, there are finite constants $q_\alpha,C_\alpha$ such that **every sufficiently large integer** $n$ admits such a counterexample containing the full $\lfloor\alpha n\rfloor$-skeleton, with maximum face size at most $\lfloor\alpha n\rfloor+C_\alpha$ and certificate rank exactly $q_\alpha$.

These are sufficient constructions. They do not assert optimal offsets, minimum ground sizes, an exact theta optimum, a uniform rank as $\alpha\uparrow1/2$, or a result at $\alpha=1/2$. They are outside the existing Lean formalizations and the reviewed manuscript.

#### Supporting material and independence

The proof is in the package's primary/RESULTS.md. Its replay is primary/verify_offset_completion.py. BACKGROUND.md supplies the odd two-helper construction and passive-product conventions, while the explicit changed-tag seed is defined in the primary proof. SOURCE_PROVENANCE.json records the source fingerprints and editorial adaptations.

The independent arithmetic below imports no other verifier. Its cycle count uses a binary-word dynamic program rather than the primary replay's closed run formula. “Independent” describes the separate reconstruction and implementation; it does not claim an independent human peer review.

### 1. The finite completion inequality is uniform in both parameters

Let the fixed seed have $d$ used points, $m$ faces including the empty face, largest star $t$, largest face $h$, and a trace-one certificate $W$ with score $s>t$ and rank $q$. Its empty row is zero. Choose
$$
0<\beta<\min(1/2,s/m),\qquad
\rho=s-\max(t,m\beta)>0.
$$
Because $a_\beta=\beta/(1-\beta)<1$, a fixed nonnegative integer $c$ can be chosen so that
$$
a_\beta^c(1+a_\beta)^{d-1}<\rho.
$$
For arbitrary integers $r\ge2$ and $N\ge\lceil(r-1+c)/\beta\rceil$, put $k=r-1+c$. In particular, $1\le k<N$. Use every fresh tag of size at most $k$, including the empty tag, and write
$$
M=M_k(N),\qquad M_j(N)=\sum_{i=0}^j\binom Ni,
$$
with $M_j(N)=0$ when $j<0$.

The tensor $W\otimes J_M/M$ has trace one, score $sM$, and rank exactly $q$. Its disjoint-pair zeros are preserved because disjoint product faces have disjoint base parts. Positive semidefiniteness and entrywise nonnegativity are preserved as well. The product family has old stars at most $tM$. Each fresh star is $mU$, where
$$
NU=\sum_{i=0}^k i\binom Ni\le kM\le\beta NM.
$$
Thus every product star is at most $\max(t,m\beta)M$.

Completing all global faces of size at most $r$, with zero vectors on the new faces, can increase any star by at most
$$
L=M_{r-1}(N+d-1).
$$
It is harmless that this bound also counts faces already present. Set $a=k/(N-k+1)$. The elementary layer ratio gives
$$
\binom N{i-1}\le a\binom Ni\quad(1\le i\le k),
\qquad M_{k-\ell}(N)\le a^\ell M_k(N)\quad(\ell\ge0).
$$
Consequently, Vandermonde's identity gives the **finite** inequality
$$
\frac LM
=\sum_{j=0}^{d-1}\binom{d-1}j
  \frac{M_{k-c-j}(N)}{M_k(N)}
\le a^c(1+a)^{d-1}
\le a_\beta^c(1+a_\beta)^{d-1}<\rho.
$$
Every completed star is therefore strictly smaller than $sM$. There is no limit argument in this deduction. It applies simultaneously to every admissible $r,N$, including sequences in which $r$ grows linearly with $N$.

The completed family is the union of two downsets. Its largest face has size at most $h+k=h+r-1+c$, which is at least $r$ since a strict seed necessarily has $h\ge1$. The tensor and zero extension preserve rank exactly, rather than only bounding it from above. Every fresh singleton is present because $k\ge1$, so the claimed ground size is the number of used points.

### 2. Independent verification of the offset-23 seed

The seed used here is the modified 89-point product **before** full17 completion. This qualification is essential: its face count and largest star remain the product quantities below.

The independent replay enumerates all 8,030 actual 15-bit base faces, checks heredity, and obtains the stars
$$
\underbrace{3280,\ldots,3280}_{11\text{ old points}},2048,2248,2248,2248.
$$
The largest base face has size 12. It constructs the integer Gram vectors directly and checks all 364 realizable old-rank/intersection cases. Each satisfies $Y\ge0$, $X-Y\ge0$, and equality $X=Y$ for disjoint old parts. The resulting exact aggregate quantities are
$$
A=106379706024062218,\quad B=3751177208746,\quad
J=348943381298449902756.
$$

The 74-tag family contains all sets of size at most 31, all 32-sets with at least 11 adjacent selected pairs around the cycle, and $10^{16}$ complete rotation orbits from the class with exactly 10 adjacent selected pairs. The dynamic program independently gives

| Quantity | Exact value |
|---|---:|
| Original cyclic rank-32 layer | 832383458978805839589 |
| Next boundary class | 40149880736788637100 |
| Boundary words of period 37 | 1866220356 |
| Available full 74-orbits | 542565955877329956 |
| Modified tag face count $M_*$ | 2728475499580241228837 |
| Each tag-coordinate star | 1114486703161960135424 |

The only possible non-full period is 37, since a repetition factor must divide $\gcd(74,32)=2$. Thus subtracting those words and dividing by 74 counts the full orbits exactly. There are more than enough available orbits. Selecting any fixed $10^{16}$ of them preserves cyclic invariance. All lower layers are present, so heredity is automatic; cyclic invariance gives the centering needed by the uniform-marker construction.

The product quantities are exactly
$$
m=8030M_*,\quad t=3280M_*,\quad \frac tm=\frac{328}{803}.
$$
The old-star lead over a tag star is
$$
3280M_*-8030\cdot1114486703161960135424
=71412232651343130640>0,
$$
and the helper stars are smaller. Thus $t$ really is the largest star.

For $P=M_*-1$ and the exact harmonic moment
$$
R=\sum_{T\ne\varnothing}\frac{74-|T|}{|T|},
$$
the replay obtains
$$
s=\frac{JP^2}{AP+BR},\qquad
25705207451307348<s-t<25705207451307349.
$$
The new strict integer comparison is independently verified:
$$
100\cdot328^{23}\cdot803^{88}
<91\cdot25705207451307348\cdot475^{111}.
$$
Thus $\beta=328/803$ and $c=23$ satisfy the general theorem. Substituting $d=89,h=44$ gives exactly the stated ground and maximum-face bounds. The remaining score excess is greater than
$$
\frac9{100}\,25705207451307348\,M_{r+22}(N)>0.
$$

The seed rank is exactly $11+2(74-1)=157$. The old singleton differences and their nonzero average give rank 11 in the X block; the rank-1 and rank-6 Y vectors are independent. The singleton tag vectors span the 73-dimensional zero-sum space and have zero average. Averaging over them isolates the X block, and subtraction isolates the Y tensor block. This verifies the direct-sum rank count, not merely an ambient dimension estimate. Adding more rank-32 orbits does not change these span facts.

For the comparison with the older sufficient bound, the new ground bound is strictly smaller precisely when
$$
89+\left\lceil\frac{803(r+22)}{328}\right\rceil<3r+85
\iff19306\le181r
\iff r\ge107.
$$
The newer maximum-face constant is larger by 23. No dominance in all parameters or optimality of the offset follows.

### 3. The odd bases admit one common rational epsilon

The near-half corollary uses the odd two-helper bases, not the fixed 89-point numerical seed alone. Let the old size be $n_0=2j+1$, $j\ge2$, and let
$$
u=\binom{2j}j/4^j,\qquad m_j=5\cdot4^j,\qquad
t_j=(5-u)4^j/2,\qquad p_j=(5-u)/10.
$$
The helper stars are $2\cdot4^j$ and $4^j$, both below the old stars. The exact recurrence
$$
u_{j+1}/u_j=(2j+1)/(2j+2)
$$
implies $u_j\to0$, for example by taking logarithms and comparing with the divergent harmonic series. Hence $p_j\uparrow1/2$.

Put $\kappa=(m_j-t_j)/t_j=(5+u)/(5-u)$. On proper nonempty old ranks, use
$$
y_i=i\ (i\le j),\qquad y_i=(n_0-i)/\kappa\ (i>j),
\qquad z_i=y_i-i/2.
$$
Set the old-empty and full-old $y,z$ values to zero. The explicit pair is PSD by its Gram representation, independently of the entrywise tests below.

For proper ranks $s,v$, direct algebra gives
$$
X_{FH}-Y_{FH}
=\frac{n_0|F\cap H|}{\epsilon}-(y_s-s)(y_v-v).
$$
If the old parts are disjoint, one rank is at most $j$, so its second factor is zero. If they overlap, the first term is at least $n_0/\epsilon$. All proper $y_i$ are positive, and
$$
Y_{FH}=y_sy_v+\epsilon z_sz_v.
$$
There is therefore no incompatibility between small epsilon and entrywise theta-prime feasibility.

For clarity, the phrase “sufficiently small” can be made effective. Define, for this one fixed base,
$$
p=\min_{1\le i<n_0}y_i>0,\quad
Z=\max_{1\le i<n_0}|z_i|,\quad
U=\max_{1\le i<n_0}|y_i-i|.
$$
Write the slack as
$$
\Delta(\epsilon)=\Delta_0-\epsilon V,
\quad V=m_j\sum_F z_F^2-(\sum_F z_F)^2\ge0,
$$
where rows are counted with their actual helper multiplicities. Any rational
$$
0<\epsilon\le\min\left\{
1,\frac{p^2}{2(Z^2+1)},\frac{n_0}{2(U^2+1)},
\frac{\Delta_0}{2(V+1)}\right\}
$$
simultaneously gives $Y>0$ between proper active rows, $X-Y>0$ on old-overlapping proper rows, and $\Delta(\epsilon)>\Delta_0/2>0$. Inverse-integer-square epsilon values may be selected if rational Gram coordinates are wanted.

The full-old row has $Y=0$. Against a proper rank $v$, its X entry is
$$
n_0(v/\epsilon+z_v)\ge n_0(v+z_v)
=n_0(y_v+v/2)>0
$$
when $\epsilon\le1$. Its self-entry is positive, while old-empty rows are zero. This covers the exceptional rows not covered by the proper-rank identity.

The previously proved positive leading slack can also be tracked exactly:
$$
\frac{\Delta_0}{t_j}
=\frac{n_0\,4^j}{2(25-u^2)}
   \bigl[n_0u^2(49+u)-25(1+u)\bigr].
$$
The replay checks the cases $j=2,3,4$ exactly. For $j\ge5$, the established Wallis estimate gives $n_0u^2>2/\pi$, while $u\le63/256$. Hence
$$
n_0u^2(49+u)>98/\pi>343/11
>25(1+63/256)\ge25(1+u),
$$
with the last strict rational margin equal to $83/2816$. This supplies $\Delta_0>0$ for every required odd base. A uniform choice of epsilon across all bases is unnecessary and is not claimed.

### 4. The seed must be fixed before allowing the skeleton rank to grow

The raw odd base is not itself being asserted to be a strict counterexample. After choosing $j$ and epsilon, the matched-pair cutoff theorem supplies a finite actual counterexample by using a sufficiently large active tag with cutoff $\lfloor p_jK\rfloor$. Its tag-star density is at most $p_j$. The product's old stars therefore remain maximal, and its actual largest-star fraction is **exactly** $p_j$, independently of how large the chosen finite $K$ is.

Because $Y\ge0$, $X-Y\ge0$, and every uniform marker inner product is at least $-1$, its active Gram entries are nonnegative. The cutoff theorem supplies strictness. This yields one finite theta-prime seed with fixed parameters $d,h,m,t,s,q$.

The valid order of choices is
$$
\alpha\ \longrightarrow\ j\text{ with }p_j>\alpha
\ \longrightarrow\ \epsilon
\ \longrightarrow\ \text{one finite active tag and actual seed}
\ \longrightarrow\ \beta,c.
$$
Choose $\alpha<\beta<p_j<1/2$, and then fix $c$ by the shifted-cutoff inequality. Since $t/m=p_j$, here $\rho=s-t>0$. Define
$$
q_\alpha=q,\qquad C_\alpha=h+c-1.
$$
These constants are fixed before $n$ varies. With $r=\lfloor\alpha n\rfloor$ and $N=n-d$, the finite threshold
$$
(\beta-\alpha)n\ge\beta d+c-1,
\qquad\lfloor\alpha n\rfloor\ge2
$$
ensures
$$
r-1+c\le\alpha n-1+c\le\beta(n-d)=\beta N.
$$
The uniform theorem therefore applies for every integer $n$ above that threshold. There is no parity restriction, subsequence restriction, or hidden dependence of the chosen seed on the eventual $n$.

### 5. Other claims in the note

The fixed-offset limits are valid: when $k_N/N\to\beta<1/2$, successive deficits below the top binomial layer have a geometric majorant with ratio less than one. Dominated summation gives
$M_{k_N-\ell}(N)/M_{k_N}(N)\to[\beta/(1-\beta)]^\ell$ for every fixed $\ell$. Vandermonde then gives the stated offset limit. These limits explain the construction but are not needed for its finite guarantee.

The distinct active-marker entropy route is also correct. Its critical density is
$$
\beta_{\rm crit}=\frac{tB}{\Delta+mB}<t/m,
$$
and the reciprocal rank moment converges to $(1-\beta)/\beta$. A geometric tail controls the low ranks, where the reciprocal is large. Completion has an exponentially smaller star bound when its limiting density $\alpha$ is below $\beta<1/2$. The source now expressly assumes integers $r_N\ge2$, so its logarithm of the completion-star count is defined even at the endpoint $\alpha=0$. The independent replay verifies the displayed critical density and limiting score excess for the separate $\gamma=7/10,\epsilon=1/4096$ pair. Its rank grows as $2N+9$, unlike the passive construction's fixed rank.

Finally, the positive-diagonal refinement is valid with its separate rank statement. Active matched-pair seeds have zero singleton rows; passive products and zero extension preserve that property. The incidence Gram matrix $G_{ST}=|S\cap T|$ has rank $n$, positive nonempty diagonal, and the required zero and nonnegativity conditions. Its range intersects the original range trivially: restriction to singleton rows is injective on the incidence range and zero on the old range. A sufficiently small positive rational mixture preserves the strict gap by continuity and has rank exactly $n+q$. It does not preserve rank $q$, and the source correctly keeps these conclusions separate.

### Reproduction

From this directory, run:

```sh
python verify.py
```

Only the Python standard library is required. The script writes `exact_results.json` beside itself and prints five PASS lines. It reconstructs the base and seed arithmetic independently and checks the new power inequality. The all-parameter and growing-r conclusions are supported by the written proofs above, not by an extrapolation from sampled computations.


---

## Part III: Half-size bound and passive-route boundary

**Source note:** A universal half-size theta bound and the passive-route boundary. **Component path:** HALF_SIZE_BOUND.md.

Copyright (c) 2026 Hatsuwr and contributors. This research note is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

### Conclusion and prior result

Let D be a finite hereditary family with $m=|D|\ge2$, and let $G_+(D)$ have the nonempty faces as vertices, adjacent when disjoint. Then
$$
\vartheta'(G_+(D))\le\vartheta(G_+(D))
\le\lfloor m/2\rfloor\le m/2.                       \tag{1}
$$

The proposed Harris–Hall matrix argument correctly proves the m/2 bound. The integer strengthening follows directly from Berge's standard disjoint-pair partition theorem, stated as Theorem 4 and proved as Theorem 13 in the arXiv v1 version of Frankl–Kupavskii [1]. Their Theorem 5 also supplies the bipartite disjoint matching used below. This note makes no novelty claim for (1).

### 1. Audit of the Harris–Hall proof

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

### 2. The stronger integer bound from Berge's theorem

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

### 3. Consequence for one fixed passive seed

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

### 4. The explicit cycle seed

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

### Primary references

[1] Peter Frankl and Andrey Kupavskii, “Perfect matchings in down-sets,” arXiv:2201.03865 (2022); published in Discrete Mathematics (2023), DOI 10.1016/j.disc.2023.113323. The theorem numbering here refers to arXiv v1: Theorems 2, 4, 5 and the proof of Theorem 13.
https://arxiv.org/html/2201.03865v1
https://doi.org/10.1016/j.disc.2023.113323

The paper credits the one-family disjoint-pair theorem to C. Berge, unpublished manuscript (1980). The original unpublished manuscript was not independently retrieved; attribution here is through the stated and proved result in [1].

[2] T. E. Harris, “A lower bound for the critical probability in a certain percolation process,” Proceedings of the Cambridge Philosophical Society 56 (1960), 13–20.
https://doi.org/10.1017/S0305004100034241

[3] P. Hall, “On Representatives of Subsets,” Journal of the London Mathematical Society s1-10 (1935), 26–30.
https://doi.org/10.1112/jlms/s1-10.37.26

This explanatory note supplies a prior upper bound and a limitation of the specified fixed passive witness. It does not settle the general density-one-half boundary.



---

## Reproduction and source record

From the repository root, run:

~~~sh
python3 followup/dense_layers/run_all.py
~~~

The runner checks this package's manifest, executes the two independent arithmetic implementations, compares their exact scores, gaps, stars, offset powers, and active-tag constants, and verifies the short rational comparisons in the half-size note. The uniform and asymptotic theorems are supported by the complete written proofs above.

The earlier seed/orbit verifier is [pinned at the original source commit](https://github.com/Hatsuwr/spectral-chvatal-counterexample/blob/8ff22870ebff39da7787a9af6e256759cb7b9a5a/verification/followup/verify.py). It is referenced rather than duplicated.

SOURCE_PROVENANCE.json identifies the source fingerprints and editorial adaptations. SHA256SUMS covers the supplied package files. The new replays are separate from the existing CI workflow and do not add a Lean theorem. See PROVENANCE.md for the AI contribution and partial human review declaration, and LICENSES.md for the prose and code licenses.
