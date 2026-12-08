# Fixed-rank counterexamples containing dense lower layers

Copyright (c) 2026 Hatsuwr and contributors. These research notes are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). Attribution may identify this title and “Hatsuwr and contributors.” The companion verification code is licensed under MIT; see LICENSES.md.

## Status and principal result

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

## 1. A general shifted-cutoff completion theorem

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

### Proof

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

## 2. The exact offset-23 cycle seed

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

### A separate corroboration with the original cycle seed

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

## 3. Exact asymptotic limits behind the offset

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

## 4. Lower layers of every density below one half

**Corollary.** For every $0<\alpha<1/2$, there are finite constants $q_\alpha,C_\alpha$ such that, for every sufficiently large n, a downset on n ground elements contains every set of size at most $\lfloor\alpha n\rfloor$, has maximum face size at most
$$
\lfloor\alpha n\rfloor+C_\alpha,
$$
and has a strict theta-prime certificate of rank exactly $q_\alpha$.

The constants depend on alpha and on the selected finite seed. This does not give a uniform rank bound as alpha approaches one half.

### Obtaining seeds with star fraction approaching one half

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

### The growing-r quantifiers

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

## 5. The active-marker entropy route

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

## 6. Optional positive-diagonal version

The matched-pair seeds used above have zero singleton rows. Passive products and zero-extension preserve that property. The already audited incidence-Gram perturbation therefore applies: add a sufficiently small positive rational multiple of
$$
G_{ST}=|S\cap T|
$$
and renormalize the trace.

Every nonempty diagonal becomes positive, and PSD, disjoint-pair zeros, entrywise nonnegativity, and the strict gap persist. The resulting rank is exactly $n+q$: the incidence matrix has rank n because its singleton rows form an identity matrix, while every vector in the old certificate's range is zero at singleton rows, making the two ranges disjoint.

For the explicit offset-23 family this gives rank $n+157$. The fixed-rank-157 statement itself uses the unperturbed certificate. Neither version is an additional Lean claim.

## Files and scope

The primary exact replay is verify_offset_completion.py; it writes exact_constants.json. It reconstructs the changed tag counts and its pre-completion score, checks the offset-23 integer inequality, corroborates offset 27 for the original seed, and verifies the active-limit constants.

The prior seed and finite orbit counts are also recorded in the public verification/followup/verify.py at commit 8ff22870ebff39da7787a9af6e256759cb7b9a5a. The generic passive-product and odd-base arguments are established in the reviewed source; the new shifted-cutoff application and dense-layer corollaries are kept here separately.

These follow-up results are separate from the original manuscript and the two Lean certificate statements.

