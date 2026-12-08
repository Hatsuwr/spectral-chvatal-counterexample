# Independent audit: explicit 49% and uniform near-half constants

## Verdict

**PASS.** The stated explicit construction and the uniform polynomial bounds follow from the written finite inequalities. I found no correction required to the mathematical statement, the hereditary construction, the exact rank, or the quantifier order.

The explicit result is: for every integer `n >= 97,972,537,023`, with `r = floor(49n/100)`, a hereditary family on exactly n used points contains the full r-skeleton, has maximum face size at most `r + 244,956,653`, and admits an entrywise-nonnegative trace-one PSD disjoint-zero certificate of **rank exactly 20,000,255** and score strictly above its largest star.

For every real `0 < epsilon <= 1/100`, `alpha = 1/2 - epsilon`, the uniform recipe fixes a rank independently of n and gives the sufficient bounds

- `q_alpha <= ceil(267 epsilon^(-3))`;
- maximum face size `<= floor(alpha n) + ceil(35 epsilon^(-4))`;
- applicability to **every integer** `n >= ceil(137 epsilon^(-5))`.

These are constructive upper bounds for one family of witnesses. They do not establish minimal rank or ground size, an exact theta optimum, the density-one-half endpoint, or a new Lean theorem.

### Audited inputs

The independent read used the preserved [primary source snapshot](../RESULTS.md) and its accompanying verifier/output. The final proof adopts the finite-product replacement in §5, already independently verified during this audit; the construction constants are unchanged. Final SHA-256 values are:

| Input | SHA-256 |
|---|---|
| `RESULTS.md` | `49a9a1d05044c160e0fbfcee98549dcdfb5beb4e46018f5c71470e97c71d8eb8` |
| `verify_constants.py` | `17ff54d2832ecd3c27ca2a80ea72f64685c83f6de3adc36bf963742d7dc1aa1a` |
| `exact_constants.json` | `6eaae3dd79188ba3e31aa8507015818984decf2f63eaef68ecffdeb836fd3f44` |

The inherited ingredients are the [odd two-helper Gram construction](../../dense_layers/BACKGROUND.md) and the [uniform shifted-cutoff completion theorem](../../dense_layers/primary/RESULTS.md), §1 ([immutable combined exposition](https://github.com/Hatsuwr/spectral-chvatal-counterexample/blob/f034a006b1ab30cef19d1e56197fce444ab5fc64/followup/dense_layers/RESEARCH_NOTE.md)). The present audit reconstructs the new numerical and uniform estimates, rather than treating the supplied verifier's PASS message as evidence.

## 1. Independent reconstruction of the base moments

Let `v=2j+1`, `H=4^j`, `u=binom(2j,j)/H`, `m=5H`, `t=(5H-binom(2j,j))/2`, and `kappa=(m-t)/t`.

The low half of the old Boolean cube has H faces and receives three helper choices; the high half has H faces and receives two. The nested helper families are downward closed. Hence the base is hereditary, has exactly m faces, and uses v+2 ground points. The helper stars are 2H and H; the common old star t exceeds both in the used parameter range. Its maximum face size is v+1, attained by the full old set together with the persistent helper.

For an independent calculation, I used **two closed incomplete-binomial moments**, not the supplied loop over v+1 old ranks:

$$
L_0=H-1,\qquad
L_1=\frac{vH(1-u)}2,\qquad
L_2=\frac{vH(v+1-2vu)}4.
$$

Here `L_a = sum_(i=1)^j binom(v,i) i^a` for a=0,1,2. Pair a low rank i with high rank v-i, with multiplicities 3 and 2. With

$$
y_i=i,\quad z_i=i/2\quad(i\le j),
\qquad
y_{v-i}=i/\kappa,\quad
z_{v-i}=(1/\kappa+1/2)i-v/2,
$$

the exceptional full-old row has z_v=0 and must be excluded from L_0. Writing `a=1/kappa+1/2`, the weighted moments become

$$
\begin{aligned}
Z&=(5/2+2/\kappa)L_1-vL_0,\\
Z_2&=3L_2/4+2[a^2L_2-vaL_1+v^2L_0/4],\\
Y_2&=(3+2/\kappa^2)L_2,\\
I_Z&=(1/2-2/\kappa)L_2+2v(1+1/\kappa)L_1-v^2L_0.
\end{aligned}
$$

Substituting these into the Gram formulas gives

$$
A=v^2t/\eta+2I_Z+\eta Z_2,\quad
B=Y_2+\eta Z_2,\quad
J=v^2t^2/\eta+2vtZ+\eta Z^2.
$$

At j=128, the independently computed A, B, J and Delta agree **exactly as rational numbers** with all four supplied fractions.

The leading slack also simplifies independently to

$$
\frac{\Delta_0}{m^2}
=\frac{pv}{10(25-u^2)}
 [vu^2(49+u)-25(1+u)],\qquad p=t/m.
$$

One direct algebra check is `2/kappa - 3kappa = -(25+50u+u^2)/(25-u^2)`. Substitution into the paired-rank formula cancels the linear terms in vu and gives precisely the displayed numerator. The finite-eta change is `-eta(m Z_2-Z^2)`, with nonnegative variance factor; its sign is handled correctly.

## 2. PSD, entrywise conditions and exact rank

The X vectors can be represented by old-coordinate contrasts together with a radial coordinate; Y uses the two coordinates `(y, sqrt(eta) z)`. For proper ranks, `y>=99/101`, `|z|<=v/2`, and `|y-i|<=v`. With `eta=1/(1024v^2)`, these give

$$
Y_{FH}\ge(99/101)^2-1/4096>0,
$$

and on overlaps

$$
(X-Y)_{FH}\ge v/\eta-v^2>0.
$$

For disjoint proper old parts, one rank is at most j and its `y-i` is zero, giving X=Y. Full-old rows have Y=0 and positive X pairings with every proper active row; their self-entry is positive. Old-empty rows vanish. Thus every entry case is covered, including the exceptional full-old z value. No face-pair enumeration is needed.

For the complete cutoff tags, the centered markers have Gram coefficient

$$
1+\langle q_T,q_U\rangle
=K|T\cap U|/(|T||U|)\ge0.
$$

Consequently the active Gram entries are `(X-Y)+(1+<q_T,q_U>)Y`, so they are nonnegative. A disjoint pair of full product faces has both disjoint old parts and disjoint tags, making this entry zero. Rows with empty tag are zero while their faces remain in the family.

The rank is exactly `v+2(K-1)`. The old singleton X vectors span the v-dimensional contrast-plus-radial space. The low and upper proper rank Y vectors have distinct coordinate ratios, so their span has dimension 2. Singleton tag markers span the K-1 dimensional zero-sum space, and their mean is zero. Averaging over nonempty tags isolates each X vector, while tag differences isolate the Y tensor space. These occupy separate coordinates, so the dimensions add; there is no hidden X/Y correlation reducing the rank. Both trace normalization and later passive repetition/zero-extension preserve it.

## 3. Finite cutoff estimate and the explicit 49% constants

For a uniformly selected nonempty tag face of rank H_tag, set `D=b-H_tag`, `a=b/(K-b+1)`. Shifting binomial coefficients proves

$$
\Pr(D\ge\ell)\le a^\ell,\qquad ED\le a/(1-a).
$$

Excluding the empty tag does not invalidate this inequality: the shifted sum still ranges only over positive ranks and is bounded by a subsum of the full positive-rank denominator.

On ranks at least b/2, the reciprocal increase is at most `2KD/b^2`; on the remaining tail it is at most K. For `ell=floor(b/2)`, this yields the stated rational bound

$$
\kappa_E-\kappa_0\le
K/b-1/p+\frac{2K}{b^2}\frac a{1-a}
+\frac{6K}{[(1-a)\ell]^3}.
$$

The exponential-to-polynomial step is an upper bound with the correct direction. The floor in ell only enlarges the tail bound. The floor error `K/b-1/p` is retained.

For j=128 and K=10,000,000, my replay verifies b=4,950,180 and the simpler exact certificates

$$
\mathcal E<1/20000,\qquad
\Delta/(tB)>7/20000.
$$

Even replacing the supplied tighter error by the coarser value 1/20000, and using only `P>=binom(K,3)`, the resulting seed score gap is **more than 300,000,000 times the old base star t**. Its display value is about 335,257,866.93 t. Therefore the required gap greater than one is far from a rounding boundary.

The subtraction of t after multiplying by P is essential and is present: the actual product star is `t(P+1)`, not tP. The tag-star fraction is at most b/K<=p, so old-coordinate stars really are largest.

The exact seed and completion arithmetic is:

$$
\begin{gathered}
d=10,000,259,\quad h=4,950,438,\quad q=20,000,255,\\
\beta=197/400,\quad c=24d=240,006,216,\\
C=h+c-1=244,956,653,\quad n_0=9797d-400=97,972,537,023.
\end{gathered}
$$

I independently checked `400*197^24 < 203^25`. The completion expression is exactly

$$
(197/203)^{24d}(400/203)^{d-1}
=(203/400)[400\,197^{24}/203^{25}]^d<1.
$$

Since beta<p and the active seed has gap>1, this satisfies the required strict margin. Also `(beta-alpha)n0=beta*d+c-1` exactly. The inherited completion estimate is uniform in r, so setting r=floor(alpha*n) is legitimate for every integer n>=n0, rather than importing a fixed-r limit into a growing-r assertion.

## 4. Uniform epsilon bounds

The proposed range is essential: `0<epsilon<=1/100`, so j>=134. The elementary central-binomial estimates

$$
1/(2\sqrt j)\le u_j\le1/\sqrt{3j+1}
$$

have the correct induction comparisons. They imply `u<5epsilon`, `p>1/2-epsilon/2`, and `vg>sqrt(j)/5>1`.

Using the finite-product `vu^2>7/11` bound verified in §5, the leading slack coefficient is

$$
\frac{99}{200}\frac{49(7/11)-25(21/20)}{250}
=\frac{21483}{2200000}.
$$

The bound `eta V<=m^2/4096`, followed by v>=1, yields `Delta>=m^2 v/128`. For trace bounds, the identity `2iz_i=y_i^2-(y_i-i)^2` on proper rows, with the full-old row treated separately, gives `2I_Z<=Y_2`. Thus `B<=mv^2/3` and `A<=513mv^4` are justified.

The uniform reciprocal bound does not hide a near-half divergence. From `b>=pK/2` and `a/(1-a)<=p/g`, the two bulk terms are at most

$$
\frac{2g/p^2+8/p}{gK}
\le\frac{9280/361}{gK}<\frac{26}{gK}
$$

using p>=19/40 and g<=1. Also `1-a>=g` and `floor(b/2)>=K/20` for the stated large K, proving the tail bound `48000/(g^3 K^2)`.

For `K=ceil(4096v/g)` and vg>=1, the combined coefficient is

$$
26/4096+48000/4096^2=1207/131072<1/64.
$$

Hence the residual score numerator is at least `m^2 v/192`, while its denominator is at most `514mv^4`. The positive tag-count bound `P>=binom(K,3)>=K^3/24` and `K>=256v` give seed gap>1 without evaluating a large cutoff sum.

All the ceiling costs check:

$$
\sqrt j<3/(25\epsilon),\quad
v<27/(1000\epsilon^2),\quad K<133\epsilon^{-3},
$$

and therefore

$$
d<134\epsilon^{-3},\quad h<67\epsilon^{-3},\quad
q<267\epsilon^{-3},\quad c<34\epsilon^{-4},\quad
C<35\epsilon^{-4}.
$$

For `beta=1/2-3epsilon/4` and `c=ceil(d/(4epsilon))`, the log-ratio estimate and `exp(3/4)>2` put the passive completion expression below 1/2. The important final ceiling step is to use **`c-1<d/(4epsilon)`**, not the weaker bound c<34epsilon^-4. It gives

$$
\frac{\beta d+c-1}{\beta-\alpha}
<134\epsilon^{-5}+268\epsilon^{-4}
\le136.68\epsilon^{-5}<137\epsilon^{-5}.
$$

The seed parameters, beta and c are fixed first from epsilon. The final n then varies independently. All real epsilon in the stated interval are covered by these written inequalities; neither verifier claims to enumerate continuous parameter values.

## 5. Adopted finite-product replacement for the Wallis input

The inherited Wallis bound is sound. During review, the author adopted this independently checked finite-product replacement, making the quantitative argument self-contained in its used parameter range.

Put `w_j=(2j+1)u_j^2`. The recurrence gives

$$
w_j/w_{j-1}=1-1/(4j^2).
$$

For j>=32, use `product(1-a_k)>=1-sum a_k` and `sum_(k=33)^infinity 1/k^2<1/32` to obtain

$$
w_j>w_{32}(1-1/128)>7/11.
$$

The last comparison is a single exact check with `binom(64,32)`; it is included in the independent replay. This proof-only substitution is present in the final audited source. It changes no construction parameter or conclusion.

## 6. Replay, scope and limits

`independent_check.py` uses only the Python standard library. It evaluates the closed moments above, verifies the concrete seed with a deliberately coarser cutoff estimate, checks the completion integers, and checks the scalar arithmetic constants used by the all-epsilon proof. It writes `independent_results.json`. It does not import or execute the supplied verifier.

No old faces or tag faces are enumerated, and no huge Gram matrix or active cutoff sum is formed. Rational arithmetic is used for every certificate comparison; floating values appear only as display summaries.

The scope remains one explicit family of nonnegative feasible certificates. The order bounds are sufficient construction costs, not lower bounds, and the rank stays fixed only after a density is selected. The true theta/theta-prime optimum is not computed. The endpoint alpha=1/2 and densities above it are not claimed. These results are outside the existing Lean formalizations.

This reader edition changes math delimiters and source links only, apart from removing an assembly-status sentence. The [original audited text](AUDIT.md) is preserved byte for byte. Independent reconstruction refers to a separate AI-assisted mathematical and arithmetic check, not to completed external peer review. Research prose is licensed under [CC BY 4.0](../LICENSES.md).
