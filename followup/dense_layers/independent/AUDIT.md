# Independent audit of shifted-cutoff and near-half-density completion

Copyright (c) 2026 Hatsuwr and contributors. This note is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). The accompanying original verification code is licensed under MIT.

## Verdict and scope

**PASS.** The general shifted-cutoff theorem, its explicit offset-23 application, and its corollary for every fixed density below one half are valid as stated in `primary/RESULTS.md`. The proofs give entrywise-nonnegative feasible certificates, preserve the asserted exact rank, and handle a growing skeleton rank uniformly. No correction to those three results is required.

The new numeric conclusion is: for every integer $r\ge2$ and every integer
$$
n\ge89+\left\lceil\frac{803(r+22)}{328}\right\rceil,
$$
there is a downset on exactly $n$ used points containing every set of size at most $r$, having maximum face size at most $r+66$, and admitting a strict theta-prime certificate of rank exactly 157.

The qualitative conclusion is: for every fixed $0<\alpha<1/2$, there are finite constants $q_\alpha,C_\alpha$ such that **every sufficiently large integer** $n$ admits such a counterexample containing the full $\lfloor\alpha n\rfloor$-skeleton, with maximum face size at most $\lfloor\alpha n\rfloor+C_\alpha$ and certificate rank exactly $q_\alpha$.

These are sufficient constructions. They do not assert optimal offsets, minimum ground sizes, an exact theta optimum, a uniform rank as $\alpha\uparrow1/2$, or a result at $\alpha=1/2$. They are outside the existing Lean formalizations and the reviewed manuscript.

### Supporting material and independence

The proof is in the package's primary/RESULTS.md. Its replay is primary/verify_offset_completion.py. BACKGROUND.md supplies the odd two-helper construction and passive-product conventions, while the explicit changed-tag seed is defined in the primary proof. SOURCE_PROVENANCE.json records the source fingerprints and editorial adaptations.

The independent arithmetic below imports no other verifier. Its cycle count uses a binary-word dynamic program rather than the primary replay's closed run formula. “Independent” describes the separate reconstruction and implementation; it does not claim an independent human peer review.

## 1. The finite completion inequality is uniform in both parameters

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

## 2. Independent verification of the offset-23 seed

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

## 3. The odd bases admit one common rational epsilon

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

## 4. The seed must be fixed before allowing the skeleton rank to grow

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

## 5. Other claims in the note

The fixed-offset limits are valid: when $k_N/N\to\beta<1/2$, successive deficits below the top binomial layer have a geometric majorant with ratio less than one. Dominated summation gives
$M_{k_N-\ell}(N)/M_{k_N}(N)\to[\beta/(1-\beta)]^\ell$ for every fixed $\ell$. Vandermonde then gives the stated offset limit. These limits explain the construction but are not needed for its finite guarantee.

The distinct active-marker entropy route is also correct. Its critical density is
$$
\beta_{\rm crit}=\frac{tB}{\Delta+mB}<t/m,
$$
and the reciprocal rank moment converges to $(1-\beta)/\beta$. A geometric tail controls the low ranks, where the reciprocal is large. Completion has an exponentially smaller star bound when its limiting density $\alpha$ is below $\beta<1/2$. The source now expressly assumes integers $r_N\ge2$, so its logarithm of the completion-star count is defined even at the endpoint $\alpha=0$. The independent replay verifies the displayed critical density and limiting score excess for the separate $\gamma=7/10,\epsilon=1/4096$ pair. Its rank grows as $2N+9$, unlike the passive construction's fixed rank.

Finally, the positive-diagonal refinement is valid with its separate rank statement. Active matched-pair seeds have zero singleton rows; passive products and zero extension preserve that property. The incidence Gram matrix $G_{ST}=|S\cap T|$ has rank $n$, positive nonempty diagonal, and the required zero and nonnegativity conditions. Its range intersects the original range trivially: restriction to singleton rows is injective on the incidence range and zero on the old range. A sufficiently small positive rational mixture preserves the strict gap by continuity and has rank exactly $n+q$. It does not preserve rank $q$, and the source correctly keeps these conclusions separate.

## Reproduction

From this directory, run:

```sh
python verify.py
```

Only the Python standard library is required. The script writes `exact_results.json` beside itself and prints five PASS lines. It reconstructs the base and seed arithmetic independently and checks the new power inequality. The all-parameter and growing-r conclusions are supported by the written proofs above, not by an extrapolation from sampled computations.
